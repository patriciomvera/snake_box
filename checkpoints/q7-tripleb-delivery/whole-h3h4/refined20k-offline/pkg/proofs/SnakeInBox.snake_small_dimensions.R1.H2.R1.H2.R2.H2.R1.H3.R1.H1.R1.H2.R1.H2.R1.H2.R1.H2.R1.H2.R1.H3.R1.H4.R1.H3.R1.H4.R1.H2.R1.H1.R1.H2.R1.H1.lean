import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14ce92522)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14f8ee)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15e6b5294)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15687c)) (leaf 0x1161bf)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x6a054))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762b45582b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3298)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c23817) (leaf 0x7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x161ebc296)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b435865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18ff1862e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15a6ad292)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10815d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e879) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1468dc)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x150870)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14b866)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1181ed)) (.fork (leaf 0x14227448821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15787e)) (leaf 0x2023045e8b9)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1538f6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14d8ea)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14c868)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21742d84d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b9)) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a8e4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1558fa)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d693524)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b847) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63857)) (.fork (leaf 0x18624c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16fed829e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c428831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15eeb6294)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1887092ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x101163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x156ea6290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x79072))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f1ab) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1518f2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1626bd296)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11018f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b5)) (leaf 0x1c631461883)) (.fork (leaf 0x1ca19431825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15b6af292)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2984b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239452865)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e86c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c23817) (leaf 0x5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x172ede2a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1616bb296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18bf102ae)) (leaf 0x2023045c8a1)) (.fork (leaf 0xea19431845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1498e2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21e42c857) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1161e9)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e6f52a6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca29a)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10315d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1546a128e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x5d03a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746689d)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15deb4294)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16ced229c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762dc59833) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d69328a)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x14624c41803) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16f6d729e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15e6b5568)) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1568fc)) (leaf 0x118a2f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b819) (leaf 0x72064))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3584)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x87))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x151872)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x161ebc576)) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10d18f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b3)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431845) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15aeae292)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1816fb2a8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x10915d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69728c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x20238460881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x15224444809) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1508f0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x160eba296)) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1578fe)) (leaf 0x2023045e8a1)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x149862)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1101e9)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17def42a6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39471865)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1686c929a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10215d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153ea028e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x5b036))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e821) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2bb)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c456831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15d6b3294)) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2581b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2781f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1171a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438841) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14685c)) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c23817) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d929e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1151df)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15eeb656a)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b616c2981b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x1c22844e891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x188f0a2ac)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10a163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 54 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1576a7290)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b849) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x13a2444688b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x153876)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c71863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161ab) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152e9e28e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e859) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1626bd578)) (leaf 0x10e1b9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11518f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b7)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x104151) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b454831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14a864)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15587a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14e8ec)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1736df2a0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1616bb574)) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x14e29451883) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x159eac292)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346584d)) (.fork (leaf 0xde1b43584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x154878)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10d197) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45588d) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x168eca592)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10615d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x148860)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x164ec2582)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xba16c2681d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x15deb4566)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14f86e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437869) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30921cbc2450bc10e4660a8a550dae1be21c7cc19030a15b4132438984761fcc3b3875e86eb2e7c5c14371983605e414c436b86d623420fbc1f718310dae425836990920d821b3c98119da26121b2cc25171233ec5c2436395462a9410b4361931e2624117435f8c6e263c4a6435d8dfa30521adca11142a08ba1acc70118290d5e09e813f044d0d56647880c86a323a45858ac0869f117c60a43419306307a19fc3bf078a089a19ed0d121c10a061408f2686730a04792433785023c8a19ac2811e4109261248e3a8663092471c432f849238da193c2491c690c961248e3284a7094c716432384a638aa190c2531c510c7e1298e26863b094c712425784ae383a18dc2571c190c6612b8e0a862f095c704431584ae381a183c00b1bfd0c161348da885f709a46d342f784d2369217ac2691b450bce12c8d8684bf097c6bb42f184be35d2131c2631ad109ae1318d6684ab356413582551a950ba61358d4685cb304c32842e39826193a16fcc0f0c810b566088350859f303419b42c1981a0cd215ecb9f0d26203215dc0a9091a04ba15cc9b91386120422542b387ba0852157cc1f0ad60d341d942ab8e721cec61842a991ce2c2c48a42879e723cec141c8ff069e307a140cf1b00023c7213fca3508ca1142132c1f3183100ae097802b026909766bf8d8104b71a5461042579c0608ec70242539c42388c0c3cc19030e1e1460d424f9c2231c4709424b9c7a38fc0dcc1b918310926717823f1c61039e36c80e7183904966f78ded1b8631a46e24121824a3762005c00b1bd23764093800b04ce09a46f481211b3236a46dd800b04d209646f481211bd637446e98dc31b8a36dc6d3827f1b2d049e6d68c671b5d04866ec8d8f18ae3642005c281024209a46d582671b3a09946c6825f1afa049c125824f04a6095c124800b21be4374686400b8016346a124c2491a51095e12d8d3284a7095c6a0424f84a63542125c24b1ac1049e12e8d6e824309a4133825904be098c6df8dc11b5a36bc6d48d991b36363c6c48d771ad2049c12a824f1a92352c6a28d39024234da093cd59024e354a140c26904ce09646ea8dd71b86371413e8dbb1b52366c13fcd871afe31446c0427d9b8a370c6d68c611b5d09ae1358d35046634da135c24f1a7109a66cf823d1b41099e12c82651b150966133826904b209541278d5b1aba35546a48d4b1a8a34e408f8d3684d3098c6b5426784be35e2132c26504c609746b6426584be35ea131cd630006359212fcd71046a35ca12ec24b04b2357a125c2530496353a129c25704a634fa12bc25b04ae34c212dc25b04ba437486d8d0a84bb002c68c425b8492349a12cc24b04aa3532125c253049634f2129c25704a634ba12bc25704b2436c86c8d0884b3002c68b42578492349212ac24b049e34ea125c253049634b2129c25304aa436486b8d0684ab002c68a42538492348a127c24b1a56093c12990d521a6340a129c00b1a21093e1248d1e8497092c12790d721aa3412127c00b1a25092e690824998223472005cc0d1a1d00260048cb90015091e0048cb7001509160048cb50015090e0048cb3001509060048cab0015001e0048c95001500160028c41000d08fe0028c3f000d08f60028c3d000d000e0028c3b000d00060008c39000508ee0008c37000508d60008c35000508ce0008c33000508be6098c0f1859089e6088c0d1855085e6078c13185108566068c11184d082e0058c03001107d60058c01001107c60058bff001107be0058bfd001107b65e6800a83bf2d7400541dd9226001a0ecc911000d07264878006838f235c00141c591a6000a0e1c8c7001506ce3cc800683371e4c00341998f1e001a0cbc78d000d06563c4800683271e1c00341918eb6000a0c7c757000506363a8800283171d3c00141898d86001a0bbc6c1000d05d635f800682cf1af4003415f8d72001a0aec6b3000d056e33e800282b319ec00141578cd6001a0aac669000d054e333800682a3198c003414f8cc2001a0a5c65f000d051e32e8006825b196c003412b8c3e000a094c61d0005048630b8002823f1854001411d800e184c002411b800e18440024119800e183c0024117800e18340024111800e182c002410d800e1824002410b8006181c00041098006181400040fd8006180c00040fb8006180400040f9800617fc00040f1800617f400040ed801217d400540d9801217cc00540d3801217c400540cf801217bc00540c5893a0022060c49b001102fe1b48004817b0d8400240bb86be001205cc35b000902de1ac8004816b0d5c00240b3864e0002058c323000102be18f8000815b0c7400040998636000204bc1950009023e0c98004811b06440024089831e0012043c15f000102160ae80008107056c000408182b2000203fc157000101f6060800480f702fc0024079817a001203bc0bb000901d605c800480e702dc0024071816a0012037c0b3000901b6058800480d702bc002405580f20012029c0770009014603a8004808701cc002402d80de0012015c06d000900a60358004804f00b4000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16865c28c248b3f2e24612459d970230922cdc88d183915ee5c58c248a372e1c61245179706309218cc2cb18390b361668c1c85ef08d43404263911e3072026c885183900a600485ec8047008c014804c824f145c28d8c2e8093012431f8c16819b0c640668df71bde37b409380cd1bee04946f68def1bf21ccc6ec8ddd1b92098c6d680e71b5d049e0a28c14819b15ec17b8dd9024e166c2bd80cd04c6372c6d882f50a46092c178826b0aa60ba46a18c471a89166e2bd8c151b8a37240668262824f370c6e4812704c503366d680cd1b5d1666110859786020b422cacc1d113e11c20e6c1cd182d164e1bf8387042916466128bbf0ff613ba2c7c0e301be08522c6cc1511361a4c1ae43eb87d6305a2c5c465149e113a2c4cc19036a05fc1324587982a18e41f541fd983205e410081fc8b0b2f842254583861601840974581895a08522bfc0090bd90ed65108a291861014e60f83b3076a0d1402982268aa7154c6ab42f785ee3782292c525214915f629290a28af70bdc6f1424b8496360a291c5231b2515de0d481af056515d660d80a906160a3a1e3cf8d078e3e3a2b7cec3106e3b122b2c54f04d2128429f455f9fbe285c7f0455b9d8620f4762455992a2253c59c863d182e012460a450d9e02094c77f43cf9da23b4c7618ec51d6e324475743b79f1a26447c74313944630c2183c82118350bce2258c5f08a909f644c888684d315d45a78c1e84cf0d84286822e83f707ec60c425d88a2327c22542598ae606942a142578c5e2522129c3131831093e60b813905ce0732124c3b7183d05ce1198624827305cc3ba8c16824726ec4db8216824304cc62a813881df3e341e78f8e8017093c2ac824904a6097c70f825705e60974005825904ce09a46ff8ded1c0236b413e81211b5e36b46f78ded1afe360407786e9182904866c38d9b024236b46f681231b1d04866d48d971b4e36f46e881211bc9097612e8db7060e04946e642f3860e04941798dd11bce002c700455983623922127ce5d1cb61564725824f1c99156612f8e1b06460cc418dc1b11c8d097e18d855905ee379c12f82f31ba515666fe82f71bc237646fd8def18d637b217bc25f1b9e373413e826384aa36ca12fc25504ba36e212ac2f70ab2156c12f82630aa609522adc24b1b0915662918d948aa7354c0348d548aa33c340038f0e8a6b3d1c0028f488a573d542958f55070a3d5a295cc1f123a3d5a294d0150922404a293d077167641d2292d0a109c2427a182d0c1048e430a17dd0c90012432a179c25d1b7a0c1429182671b31097617d825d04960bca12ec5231b2d092e6bf825d182a02546c041b19c7a06c471e824b183a1e8471f41b1982e06c471f428f851e306a15bcec3056e3b12291cd8f01563642290cded1bde1d243a1822e8a3f3e1c7cd8f9d1f1a3e3c7c08ca51eed013660a863d181a013228ac62b0df1144e117823d044d14466128b9b0fd22e22287cc2513721342286c8e512a1142652f8a5918611186419883106c1010e60a846100860d7227ecc210d2228b427e45078d9218ac312450593821a2434044ff8e0e0d7227ecc2109f233dc4fc44fb89ee212c1d444f993e2308227bc84d10a20d8227acc1b011a13ce050822689e33f7c7f08a2b184113be6128b8119ee2e22159c3d905650a6614c8c1a8173105405c841a89db1f2460b44e7983e123403183b2837306e43d08c1c89c32e7461244dd8e5a08ba26bc223044a0852268cb99152a2e2a266c0e5089d132e37f8c148993305c0d284c1982e05ac10081d2897f0894045406980d2306225ec5490aaa30ba25dc9a1135608ba25acc2111d6293c4dc8b99096727cc61044b1853e0a5a046c28f052a0234257c2a1044d12a63a287471861128e5868b09160e2c2c117873f0e8230c224fd059161e416a24eca27145a08ba24dc271189e09d224cc53f194614e224bc3470852105a24acaa10a711226550853689071d2c3a68c3088f71a2437c41f38fba1f6461840899832307c1fa857307ae0ecc0f980b70112089a238cc1d0f3a2014443446f923e085a236c3ed160911ae85385d72151119e60e88b30ff6222a1f4c89f110d0e9e63a81f880871a3c6104037876a307a01ace791d1d00ce76182a51d8900960198c17004a2ce2018c72f004f1cc41f6402598321204021802700460fd40128031182a00dc013803509020e9c1f4443d94f2292a1f4c3d507d110e634e882688271e0c209443593f63082219c56d0a6d071e0e281c712910b1e1638c1c88272efc1b1841195fe33b4581440f8f3a10363b4875e881714dc656853a84874224121908a88131da410b4401861604e21ffcb8519c62e2a1fecfb11f8d0fe680f824120410fc685583f087ef20ac60d43f5983e15cc1da43cb879642d21f8c3cb21650fbe5848b0718610fb65dc8bb118610b2660e82c9190e0b121f5cc15113e1b2c37d43e991d630821f3cc190a0a13fc0fc43e597ba2ee445c8bfa8333305c3e481990f8d0f8e57e8d0116010f86363868087b70f5460f43d7983215cc0fb43d5929233c44a343cba15e091485843b9900e201410b43b186c62e021d7c88919c6223a1d6cca7089907f60fe8c188753262c4c68c30874f29a452a844e874b307c4bf8cf112f90e4660a889f07210e8e5308c20873f23ac5cc8abe858b0b1460e43998ff6)) (q (ReplayFast.packedGroup 6 0x1cac02146bf81a2035410a46bd852631d414a46bb8f02177235ccc170b5631bc0ea4433834a10ca35bc1bf03820aca27fcc150d1213fc1f0404d809a336c2df46b58c5a05ca359cc1b053e05e41d346b183520852357cc1508f619ac31982ca8d5b0bfc16846ab8f3e1e7410b46a98f6a1ee455f45d582ee06242ea44a78c5e05ca252c4a7094a0852352c1810b5912c61ee80d109611a860b2819f0b591a6e60d82a101420a4a34bcbad11d62b0234ac79d08191a1660a868f0e560d72340c6e3182a2944347872b113e0d7233fc22f06c223cc2d7467d958e2b144738771045d19ee54b8a99042d19e647085c88cef06dc0d28c17113206e413146758a9a198a339c69d10660fde1fb8cd90bb1179e54b85e68c9f035c32746718bae1672337c2d901ae0884168466d842a135c0b0466b96162c341174669836e069460b81b907d1096e12d8c148ccf305c1028045808a073a1d3cc1b052e316414c41f798320e9c0fb466586ee035401d45e791c6179a331c539190215022c0c4ab0b0119865df8c1a85f30be41868c2e8cbf22c444a83ae8cbb00e406a81a3005d196e1a583288cb305b40e946579162224c2df455d982e15740b88655839631e40e6465184020814113464f85fe0b740d082d08963029c04884b08c9b305c02282050b51190660b82e702ca073201dc03b037600ba31fc6db05ed18ee5318c208c630e2c1c682148c4b2a7454f82168c472a74310c8f70b91187e7f7861d9fa63ed47df461b9f763f5230ccfbb1f9d185e7c98fa88c2b3d9c7be431f9ece3e0a178c2f1063d184e7648ede8bc73b24772456387a63aca2a9ce9d1d6514ae74e8eb8864b0c9474741b1836239aa293ce511cd514960d88e648a47394473245138a1a14ac765450d87a6149c75a43d387a6148c74f43d3864a14347484325863a0c9473d431d83620c7473341b1862a06c4729427d836e30740d281bd04fa305a1e8c3d3132e266c1e88512882703f407c8412881f08ec54f8805081d124e5f4865488e72f9442b433d892611ca19dc5e30ac50ce62f1833a809f178c027425584aa154a135c2551bba09ac19e8df4862b095418a83391bbd090e12185248a5314a42924611a0ae419a307d05520cd183682b90648c1741548324609a06a411a303d0352089181680183348c073f747f946019fb63fca2ffcfdb1fe117f67d88fc88bf73ecc7e345f99f123e7a2fbcf8b1f3d17d67c58fa08be70a1c7b942819dd60a022f8ceed050117be7608ed48bdb3afc76a45eb9d823b5a2f4ce971d51002e0058e868afb002c74245539bba0c5212ac55304aa36d22a9cdb11b950bee85c82fa866342dc17d4323a17242f218dd0b7217903360668e6e85d30334736400b819a002c738425f85d23952066c55306360cc419180cd04be38722a9c2e91cb115461748e5685f742ec17d43cba15a0f2a292d09b0a4914d684b857c848741cc1214529a0e2090a19bd06d066d0cd68088334865f403c19743f9a01a0fe4294901887f30fe481242879e6e0a1a193cf35064d0c867998320863f3cbc18f42819dfa0a0218bcefb062d0bd677c82f485e33bd4178452b9d62149e74d85239d1a143673b83259cc60c760d88e4e862b37cc13541b1867a06c4192831d1c2a37c418a41b18362390219ecddb067336c46e3424b9a8a092a182cd4304950bee19c82fb060a431a17dc2fb219d0ce619e8339060a431219cc2fb2199090e12190870a4e41f2121c24321210cde19b90850a4e41ea19bc243211d0cd619a852920390cd61fc9028865f0cbc294901a865f0fe48134287865e0cd41438f44866b14d47a9432f8a563d82193c327065e0a1c7a1432f8a6a3d42193c52b1ebd0c861908327050e3d02193c5351e9d0c862958f5c863f0c7c19082871e7d0c8629a8f4c863f14ac7ad428185020c7c2868f0a863f154478c431786720c5c2868f08862f154478b42f5866e0bd42868f0685eb154478a42f1866a0bc42868f0485e3154478942e985d20cbc0668e1906410ba60d88e4484d709ac193831f062e385a135c1b11c85092e17a852304960bc413582e90aa512fe31d804918290dae83f82692101001e003889306d502360468c1a87d708d405184be807f00ec01e803f07d5058611d81b502fe0582189cfdf1fc213c418945e78002248c47c88da8a0f0f7c240825c8a0b08d428244d18466141a206c23b081912c611a84be8953134461244a3983605e4258447b960e2c2425484a2848309045108a9287cb3054367847a87c308d41f0400980120f92154c005055117966128b9b153a2e0a2f0c41b193a10722efc41f18aa1062165cc150df633141ac41d1983a0b1c63f82ca839f305c0e78c6d03a10ebe1d78c1c818708f406145dd9052306a2edc825183517664138c1a8bab001c46845cb8f9e305a2e4c00111b509161228bd28b8f001448a4247848e17aa2e2c6f91829170e37b8c148b831bec60a45bf911630722dcc887183916de4fa8c208653000419445b5800619ba1b3c367183d16be4c38c1e8b5b08ec0b0408b846a022a017c233005d07e60fc8c18833b08fc0ce41d583aa305a2d5c1cf182d072e0e58c168b53074460b41d383a6305a2d3c23b0ebd0a4e1498c1a852b0a5460d42918522306a14bc297183516963e38c168b47091c5fa43bb8776307a1d9c3b3183d) (q (ReplayFast.packedGroup 6 0x305c31c87988f2703a4318474d982a37143a646ff8faa1bfa28fc51f0f25075e020820503ad1c761ab871c895f0a7c257455b8ede2afa0a0cec31d8a156c4238c30824f05040a1812706ad0f3e76983cf1d5a3ada124cc1f0492326401b4837977a12a214acc1b06020a8c2de80a90529196e25b865a905b18ac0b9482b88c21c8c11747cf81ba20a22d5cec30f9e3b1210ecc1705ba16aa10dc21b043a30ba414c0a50115209e7f690611ffe414419788258faa4102411c57304c9208637386e5042d207e0978c5b02611a960da86a49037106c64c841887d3307435583e881e303ec078881b1839202603383f487af30644048055983e306402f8573006e01541eb481d97322a5440c425b91361a4c2e24095812a096a40dc8990d5616e240ccac119aa2b1a40bc7fb177e2e3240aca2d0cd620460018429044d0a5e47d85c885272e6c5c641fb98360a5c629829283f330640fc8c4b03f5203e173826e9013019c0444803923e19e2330c1b90a79013660e825306161efc026407f80fe05843304391982a18e41c847f180a200b42d447e7815204c2099c13300da04ba3eec7dd005602e411341c9983e0edc7cb415392a2054c0e4822e8fc32efc2ce47dd827a027c09a421f94c2308210cce731cea086410f82268fb712343d0c0a90829137639584dc811f073404785aa8ec305040a18c2e835706ac0e643b1984a2efc1d8474d8eda0c52380c6df0f3e192c25346f9847e08ba31dcc210ec216da1b5c36b20a618443d086f8860b0dac31d874d1f3a3ebc7cb870084bf0c147308c19182e393439e825f1cd239f23ecc36b0df1181631d860487f318ec1fc4551860a1542178c71b05e10c8638d8320864f1c6c19345f38e3617ca174c30505d1092e182825e8363092c18281b0819b0c140664563860a092c2b1450d860a092c286452584960c14292451384960c142898ede863b0c14125831c862b0c141258314824b0c14125812487a70c1412583d31d7117a600585e88a530dac294424386d6090a19bc36b066d18263a686088c0f1d34303432f8c760cba19ac63b200a0cd23ebc74d20611f563a690328b9f1b3c36982168ad3299c2d1448791da3082187c5cf0ad2121c18780288307060c2d647d39842085c3e388df096507060df81c104291f460198ed08f9f214c427822e8f9b11f422547cb845e19ac4798b008f93305c16e81ad039908e647c82388f8f26fc4e082168f8b15b40c082648f872efc3a9cb990ea51f0660b85cb19aa13b22aecc17008e0b9c2ae43d19f1a0f447c7442b8ae606ec29b4423884610ac617437386e60de410a47bf8ff6306a0e8cc1d05b207423ddcdef0e6637b23dccc1b0ba6061414847b58cd62a5420847b1983a1fec60e84671166336c44247ab952a19ac562457d8c4a15f410b47a7983a06dc17f82cc8f43127c830479b91d208ba3ccc8a70b491dd682c877520b50c6660e830101920c62192c24b060a398419243c38a7232c429d43c187820f0c617479794e6292a3cac557034a14f213bc093054209da3c9cf79183e3e6c7ce83c71f021e467b18f6a8f0f0f2c29a83f10f0d1e3e48b891b042d1e361bb878588be0eb61d6844e8afb2e644718abe80170c142be878d1cbe1e2c3c2800a8f1b0ba4005478b8e7a392a3a6d02b153640b2182ce110272384a125c24b0e9a305431e83048e371c6c610478994d230523c3d0bf05f51e1612f80cc8eff305c01c854f0ef705c40e6477998421a443bbca2d09f1016e02d8025005d1dd65938b25045d196610086588edb37bc0a28dec8ec7018c398c039005d1b7660a872d0c6a1b7466185c08bb3306c34e85d88e5f1cbc3988c308dbb1b7460a4761998a10d202cc02500b200ba3afc94f12a218f459d81cc87c31a8c1f04737983a06dc2dac30305910aae54182ab14e207ce0f985b48e6b1cdc39a8c308ebb06b42a785388eb70e043acc47d05e51d5e1818c188e033eb47e28fd70e011d561b0822f11ce25423a8c75118351d4e54a85a08ea32efc35d47178e2e25423a7c3c9044d1c2e60e82ff0e15084673982111ce9118676188411d8910e6730852284d73efc7e98fe884ab306c1b084610871049612a812504d51d36182804904951d2e7b58f808e9339cc3eb8e748e7b39cc1048e748e773f7c2178fe08e73305c113865100821ae2394c0a9025d1c9e74c8ea08e473b0c4228ec484830ea4120449d9fbe12747f04167886a059c259423991be172211bc23704720852390c22b045a085238ec09d018518ee803863b20111c6e79488ed1e551c664758ac88e03180c30f86051ffe181c19787008e2f32fc4a746bb983620c435d47158d16085a389c5a7042d1c367eb8fec8d870e04361470b836e0b12384c0650cb91c1e0ce82268d4f1a9c18347018c1640cc37c86ffa0821bf682890608df7121417946f98a520cdc1e5853506360fc419846f780920f52377c833045d1b867508eb68c53252c672894c8bb320cc2ec45dd8c5205ca0cbc1b3032e17720a9c94902a6254236ec6350e5a132a36cc54f09311b5661088eb175a12ca368c63916722522363cc1514c218e4362cc150d26229c2e246c3836e15cc29b46c19836174c0c285748cfb0394180812e8ce724dc49e8ac682af055c0a985c0869f19ac33e42898ce6306a142c28505120992021c34f08be) (ReplayFast.packedGroup 6 0x23cc0448cc1068113ee47e8b0486d313ec1b483a880af015c017498d8d9613743814987890a112a226c44d18ca1152418c48501ca112a377c8310ddd027604e8130930b036c07285be930700f446b49818b1e112a4bfc6d711211e1e23582430f0d193e11b864e92fb00cc756497b9d9e3a642a948858dea2522322c76b11090ab61568c2e8bbb19142ee45e38bc60bd24bbcc25173621a2245c48b005125ce60d8185074d240e475890290eb30944dc88748f7f174c3df8c2492df3ddc4218f7888d711ac8538bc9215111ae2358c1a92db3af41e7480986c212ec60f856b07020d3423e83ba86b3202460f42b586ba32f41ac42b1856a0ac411349699d1208a474547fd8aae198a118cc1b1d5e3aec3e84229846230743fe82291835259e0a6813092032984480495f865a163a4aec45f123925662c085389277209482849239246249410b493996162b1a358c1af0d6124de30982f0809712fc0258c16926b2c2c40c493388fa107620e8c59083d24b674c803312573a8441c427782e20b9c13b48c38452338c461492782722b0248ec48508a7032c2294915921637643b6831c92272cec29d491182d20582487cc1f0ae60e041d9490d895a163a3a6cc1d01ca1c2a18ac90b062a1d32485cdad01b636ba45fcea31d6e22fa206c0a9081924261778f84920f3084530869309f1241606584508f7708540538414862b0c5409287bb1bb1240e6108a4f08692406316894e91ff155c29d48fb836e1ab2476c09f11d906ae60b803903551be62148a270df11e862e987a08fb70d342e987da91ef0bd47668ee291db10bc2f048ad810a0a3a446c071044d0c5e610869311d90bd645682f4850322b42f58ebd05023b442f98ee70bf20c5c1fe82ef0bfe3e141398f9b0c163ebc44687d885e322b417848f1915a0c5a2f8c8ad0be123be456828091db30845cf84b2907b1b3441e46f98df2089a46ec3430651236e20d841909220a0c2d748d9a0920c9c82886110fb2127c83048d781c60184017438581520e1246ac54f0a79234e0c2850a80e3107c038841491a30b5c35648cf8c72305a466cc1514c218e42e248cb87021bfe2b9840a8bf73dac7c3851f0bea3ebc2fd8fc30bfe3f5c1398fed0c160cbc37f87d88a3f3e1c28f4375984a26e41ba48c9984a2f844e3859c918f3fb430f855f1f951c9e76883cf0ade1c9a462c557035a14e2461cc1d0f4e317438547df9ce61f7c73a48c19f1a266c7c748bf80663b3245ecafb19fa2bf23a7cf8d1f1e03bc3a7481782722a541cf47f5800a08ba00ec09300391036180828e85472a7c206429d97c2205a0fdc2a3053a30ba0becc1b053e05f40fd47f38fe61fd410b48bb9f1a12ec7c74579983e15e445cc0670765169e3c185a6899730542658cbb0d0922de0548481082922b677882eb1ddd03360668e611cd122a67d283df1f45228e36986b48e271894389489d8ee623ac55e8cfd157d166616b80e5035a16620c1c2230972060a44acc8504d91d8e0d78762840f2b046738ac481871b6c36f821680ef307c0338485076501ce1038203185d01ae039807700d6030a447c1b705a100ae240802a911b3f0c8308fd720a23fb419788248247237c09185c88d5b0884356488b9fd23fac2af8fcb0c310b1e60e82d901ae0b1a265c4cb18291eae06b878c89971a3c39584ca8f372e6433587ab103a1dbc3cd45ef937217ba444cc1d01ca1cda443cec305623b12166cc1d058e318c16645ef973218222f5c5ef0bd63b0c7628ebb1d5e3244756488597362afa3eaca4f1372292a0afc5c102be171238dc011002a0acc1a4847d08291826612851719c215ea303cf8d13523e3a155c649055518163028608866b0cd43044321866a181a17ac2f506410ba61748e80819b033474146098faa1822193c7d520850a1e193871b050e3dd233fc3271ee10bbe1938f6e81d703a407542eb85d6305c17788ad1829022633f8c1e80ab0154044484d822221323f0cc2504621f82041c2d901ae06dc356404d8606013203fc08300fd196632c8c168ec7031c3b14239922e08e23f6c47d06da114a3e2c1b50f891d4e3a98c248d171f0c61246578cae3072311c9cb0c4518fe3f6868b0c7d197e32f8c1c86f730945cc8a95170500ee1bd803a8ceb0ddc33a406f80c201ba352c4b90d491fae3f587670f3a169a43ec7ed0d321a0c31f45e7936e179a160c48705810cce2438c0d0665149e2a8852690f7027409a4879977a15ea43acb9f0a3521c625b84b9042921a63f7851690cf0544117486586c2217631a894e90b72e6461248578c4a1682429cc2513622ef43a9432f9ffe0cba428cbad069d03ae0758214909f26c4612484d8cd61dc4560484b8ed6169a22bca5b07dd039e242845681bb0374070821481b7036c0738c148faf23ac36846bd826a312c09b42738c0a181a037c0c703461cc2035c06b00de09ca167c487059d0fe67f482138fae3fec1fc407d9ce6084c73a40798d7a306a03bc07700fa09ca039c07300f209ca3fccc1506ba32ec265471d8ff21fdc10b401d803e007400b84af0e3921266f781491bd9211e5d385a2908b0edc60f48439f1a32947c743cd93220f3460f446f924211ba41fcc19036e208a41eca7914a2292a1c2c301026909d61c2891d183d01d6137807504e920ee60d8ead0ade20e675b8ecc8f33)))) (q (q (ReplayFast.packedGroup 6 0x29b660a8a610c5a096a535c2dd03421a8a4cec1250a4523067c286159f36266a01ac9f9006a23ba2d5ca21133a230430a85ab126d27de51b8fd692fb2a5414e491f946e27da477ce991d4214ac51846c98902144a2f8c8210f2d144e05486bc8a1b163c2c1431f863e28844ce83b71ef2185215bce990a1a24dc4be8512855b3b0c76282b70559048e48f810b024514d648d86c90a690a1e2f882868bfb23bc14345f38be217ca1e5c8ef0be50c8e1e5832286370f2c18d42e185c217f251bc2e11f89266e1708fc285d30ba44cd40cd819a266a478cee911e1266673f899893cf2f242eb8c1a936730845278166930f1b5c51b48db81b6261a40dc81b11b526be4d98c208c6718cc60a49a7952e269a310c9af0c41080e1018c16932b265460a484d8aae2cec47583d49097046442645ef8bde3092041c2210105130e54d84c28fef2a6442546d58daa308215ac2b518291c0648d870080ff021403f47c58f8a306234ac7f715321e0c34a42e380d20b8a45fc9e71841184e45f897a85e3184c1784a139f7e3f647f6861b14251e5e527879694cf305423d866b0d1e0ad24c1c0a3025d068e1bc81a2833f305c0cf8640908f299442348d183422342289c51305e1068e0d189828293229444b83ee813b052404e45e39d9a178a47ac35b0cd623d411747e5800a12ba12dc25b1829176e60d87830fca176a502cfbf065e3f4c19a8a0494bb17fc7eb82731fda296619786fda09240dc24f86fc94af00d429546138ac600cc3094a53828a0482503c32f140d23d647a88e90b8d29360e98c430b51097e12f8998933b3e644ce49a386da1d6224bc4971345177e1a385de948b37bc0a68dec8d470c0c168463f8d4618fa520c8e51312253a51fc2890d7608ba50fca1f05e128f635c81d5147704e455f44538902114a40fc30b025d1f2e054830b103d1e1e08e811702361f2a135c26b042518468288611093e1e1a482c481120928e61939050946f036c240825c85cb01a41724a1f9406184a425c7e5109505460a885c490cf1714433835c9087393460b8c191cc21cf450f41c9933a210c0e44a359f022882519c72105a128c64bd80331d9910562408414885b23bc2f982f4884b3f7c7f08425085a30ba4fdcc1f1eee0edc4fd4a2f847e089a10dcee711e1011660b821b008a2712515cea305e91be611a84f6885f10bc37c4a299cfa26623ddc2b30f7528867cb899c84db089c049826c85770c2c15d478586da1e1250fc5230069086e7ef8fe1138a10b4212821a882b029420a496994c225a24fec17713f9287631a866a943732141484a199836088c0bf857486e70f741b982b2942f12042c7825c94270cbc502cfe9140924ae2c788288fb33a6449543d19f960f444088f9b0bfe0b841398fc30c163f5c3ec4a11806a3a8a507c651039d0b5605c841505060b52505c079141302e42574a07866a281610988d8940700d42a949a580620b2a303cf8d1f1e181c4d28c3094033f7c7f0873b0df328b437c49ff8aa624da13dcf97133a3efa13cc27904f610521e4cf8d07923e3a4d9cb99136520ae158800510550bd67e58ebb0e4e3b9c47882ef1d6e3b342fb8f851dc63e6c17a82e11ed617f44fdcf81060925ee751897a8fb3209c3ec497b9d5a20ec75b897a89e73f4c1fc441f883e106c1a284f293f33b8c17a49f79fae180c30f8273065e182c41290510f0f418419b878693eb02a42c149f386920ca22fdcc15113617ea4f8c0eb05a127be06f80a5025d1bf630588250dfa1f621b9c373130516d660e80e50b6925a61b0896893db18d44a549eba0b22c3c82d49e981961e324f3cfc11fa63ed4445484b8f06212a063c09f0d7900ee03080c7007513de06182170c9605ca1b4c4f706d11016202832890d302a440f424788c6091a30bc6150c2d1f866128b9f10d11cb635984f48b5b08843f08c1a82d305a42d642c586020394162440d881a306a319c6330e5a0b2a4f2c4dd0595278647584f8937b33644de415182a20d724edc47708b2113a4eac9cd062d023605c808c93a3045408981cc930f1b5c4c349cd94d22944227462191c6188236ac6930da9272e53088eb129127265418a7107dd03ce07a80f28f4f307411087a6938b1cec11389c39fbe10a47f049bd822e046c3c040f381e607324ddc4c9102126de11e865090233f7c7f0873b102212724dac11102321e021f0c68907c126ce47584b2935323a449c49a791c623e42e447778d1e1dda4d1c42f044d26862eb84a8830705940c142b19d860ac476247818cd62c1420888f30f0208ba4cfc1650b59264e3c0841092d318a431a826692170acc22547cd87be26e43e647d394c21f4a02bc993045d0096012805691530a0c19445358c961ad21f8c53507e117ee34986c7132a0732266c481099911ae454846b0bf5236623588d8850322a4235828086d711ac1b54305915211ac182432592d2242c19247d988d61f6230bc8a90c2d17f645485fc87fb22a41fe41b1921606c22b1c90b12d2158a286c90b12d21432292c90b0a49144e48589690a250c76485831c824b242c092403592d200d21e9c96912160f4a2f4c9690bd1002e4b4800b1d2e3aaa1e5c46b07950fc623583f0933b22a47d6499b92d23a524ccc9691d250b864548fae84070b8410181d2932b298431e85c48dab298436a4993983e) (q (ReplayFast.packedGroup 6 0x14da3dbc57308562a2429b47b38f6e1ecc55f4b17894613d405ec0bd083d0f1602f83c504912c5660a86d7113e1a04319866a962702a4580c71b0b1d260e0dd81b5042a163c4c14981890a2602544c1b5042905be0b7849a8ccb01943324a8180ce121403b8991077929b604c821503760152515c7ef1132166a503c9b907be1d624dacaa3047125fe28d8d010a2d21ee09e887a9183032c18580a909021f722cdc5b919a2166a454cc25152a1642442cecd11e120a653088848f030bbc460477d80d20e92260cf8509811ce63be87650e251c8e088877113791bf609c880c8a5b0c0c4f744c19f96281a1fbcc150da629b21e8c14d044d0bd61fb8c1a8433104c3e341d386c224020d0cc1b04d206846128c17183215b42b98c1f177e2c041ef89b9152a16440e9852d1676155c29788eb09020bcc2c28c15159a1f1c11d87830b1e22a445e41d3834230640e9903716020bd46128269183630642b681d3152a2efc2b98c1f136a2c044d889b907be32048498c171d5a0b9c260881107a2035c10c85330571086660b82e7190214e41c5838d0e422a3c10c43d19db20f44299848105e50f462b98c1f076e305c2b6849f206e41a47e58ff51eee41242b8856719021cf4726824b019a002c54485391ec6241423183d10196116c156819f0bda2c441e585271452210c7538a2a87a32414231838b182e0b9c81b8ff51c9a092c066800b0c621afc048845b10523ed415685ed079617e41fe85ff04e61bf41978fed1fae266c7cd8f8505de086c7688ebb1d4e3a945148e990a4e094458881cc85eb305c39e8e4d1b860c542938a2918363ab412580cd1d4e3aec393800b0bd615b46128a9504d215cc60f8c150b22127c83489b11f9626e47fa83df1eee41246409093076e23ac53082f5182a32043fd888110c621dc1e8853312fd0f4616b853907160e3418180e514650bd676c821b050e17e417a85330e460edc60b873d1c9a149c514824b019a3a9c75d8727001617ac10d82870bf22a545df8269136a127c7fa9049089a0eac0e78fb504020ff442183d10c262a02391cf6305de3e1450389f91086184a17acc170e7a39342938a2918363ab412580cd1d4e3aec393800b0bd6086c14383b7184a127c834904921262a245538f630f021c8c17a88431d45074e6128c191602305c2a78c81155e074c29984ad159d074e4758c190ae6307c1db8c1b0ada309454a82690f0e06845808c170a9e32044dc8aaf20d226c47e58ff507be3ddc849873d1d5a393412580cd001619d429c8aa71ec6074c76c8739182a370c53083150f02149c08687230d1e28a42f68ea707963aec2fc872704360bbc7c28f9b05c22c5467b889b137a2ae43b58b12962b3a647508eb71d9a27e47b589f7126e210c2a94b13959a1f1a39ccc1702e23fd439e8e4d0496033400582e70e7219640e689c51cc239a45148ea71d7617ac39383cb043617e41778f851f360b842ff8b111086184c4fc8f6b1f02288451b8fd71fda0cbc19a88d904263fa47e98fb51f7d2c4618a8dc502262412580cc1b184a2efc0d087fb0ea5074e1c68c170a9e32040e982d70e420794547879305a12bf6390888e95f730945f08874922b30546e289148d4740dc7e58fd70c061a8a2afc49f206e412418286fd1f960cbc2af8fec8e73006439c4af199e6241a39cc01700361ce20d0cc17183230740d085b495db3e6c17046199f6a1862575cf63063e185c51b88bf1fae084c301861f207a09cc197882506d52b9e15b85630ade24da503cc1f1ec60edc7b58f9b05c227ea4fbcfcb1ec6281c18f89f70c012b9660b854f03a5281e7b1831f0c2e28dc45f8fd70c3e281a0e9cc1705ae074a571cb3b0aae2b7e475894892a723ac4a94ad5955225221bec37d13e5185e60f8f77076e185a0e9c17103a511de22f844c88b7116c23b845095a302444954acf8b1e0ae2566ca610c5a0f5248fc2e1123d2b2e1598828958b307c7bc83c714692af63fd85a095631a245cc88eb14c212ca3bdc2e70ef5256624080cb08a1247e510891e81a31e341bb80d101aa2562557c38b095614e2555cc1d05ae1c84166497f89020394225858512fd231631286088b6702942f0431794c20c5a191c3771189091e2d9824685f70c8c17d4aa784ea14e2432c12d129d1e0654a8bbf136a21943c04a8f982e2a3c3504aa1922e246c52c4a9d850623f445b4a9382ce054c21a492b871624ac318443d8dc610f2548cc1f06c202243248366951f05940f081d2951b03245354a8b965e2c1c5634a8986ee1ff2543c16502c12a16128824d0bf5039e06580e6950327e453ec67f1f0929ee02081ce933f0fbc6188b2f1585200e0d4899e8cf719ec401821694ef305c4fc85991db129d659d85570a9e2b1c55f819b02a525f65cc897c829330540a48a66890737bc2418dec830706a40c144bb8976251a539cf79183e3db418f8f811ec60f1c5104a5d87fa266c52e4a59842e19ec3b58abe942722fc50349bd8fc61bbc406429d97320a7201aced9006913ee197833514250cc65de84fa86370c6c1984787937a1e1a351c2730c3e2962075c0eb11a1023618580a90902023210cc0dd0d4500d6726824b019a3a647528ea11d7a0f3c10d82ef1f0a002c2f585f30bf20ff460b830505023e0439d89c31ed6086401a4a6f8d1212ca41dc83b13f1) (ReplayFast.packedGroup 6 0x2e640f58c2519c6121c40e8be103b60154503875313ce2b7412480cb0f09092605783330672131450c84c283d7305444f86cb08f62c9435782cb14d2296c66286a908aa0fbc1ef88b10baa16da0efc5d10915076e4598c250ff6015454d84870ae616445eb8bdd03b2305436581db0372232c0db8b4483b7305444f8c250ff6207434a868b08f615843e341d9984a281c3454163872a0e4c29d8b5708a9058660a81d90c720b2a0a6c47d0d7e1d643c283ad07ba0acc2328a8900ca00bc59c82af097e0f5205ec8a906f626841148078816b30943f78b9f12fd01ae58a881c80b712bc035822680ab2d6423e805514da019c15d830b13de02a40988c15113e036c61289910cfa165402d80b5111a257a05acb5908fa0154536806705760c2c4f780a90262305444f80db184a264433e859500b6038c2b98b1d173222a454a80b50cc216e411486b301320b2c31583b90f8e00044d080ad9432163a04cc09d07a1016e071857300ce2c7460a830b090e233453086390d121704540809d029a026411381630b1d01562b98b1900b619d46128487103a2c3458581db16b2121c612881d161e2a544c8855b1732016c02a822916ba11f42b984b10cca02f44d081df00be02b409c8abf167614f40da81eb05662c5a056c1610159077e5ac8c2500b619942588a95173211f42b980b50a81076e60a889f0d96137431c82ca817b281c61240bb8ba61f4205ac4870ae62cec1ca8abf077a04e404c866c80b726445ac8b5d184a01543f7822908fa15cc05d805b184a015440289bf0f8e030c31780b5140e309205acc15113e0b2c36187111689016e41b80b516b2309402a87ef111a08a44c88b5d08fa15cc258805b00be019410a832b095e077c05e405b911a15cc58e83b301321afc54482150a7a016c27184df03b502d660a889f0d96297c53086390596132c46a824900be02d431c8b3b09c6137c0cc827904e102d629e81e9074e02d425742498c7229842438249165a09b213cc7e509b909b60cc84ba83bf138c26f849a83b712bc24d40bd8a7a07ac0f483a68177309402a8805045226445ac8b5d090e20745cc855b152a2ce4587839f027202ec6128487137e1f1c061862f017a281c61240bd982a227c5a540bb895220dc4d08bb90176058423e8573096202b41d980990f6d02ee60a889f0d9629842b48b24815b11f402f80650566085458b8a0b0176026463a827903c6028438340558ae62c645ac8991184a121c2b980bd00aa25fc5ca8b8f015a06dc2a1808309122cec64b854f182a13bc44f8a610c722ee4276858703be251a056cb59017a2644446859b113e305425880ad065a181a056cb59132201542cd889f182a0bac05e8573057e1504612897f173e12c4270847d09b2138c1368a4f184a02b40ed8670857f26442cd889f182a2d6425882be83bf077c3974671977a13ba136c4e309b2293c258847d0ce2076e2b984890df61edc02f81db03d20cac257819d04d922361118910815b1bec3db88cb00be076c0f48099015a0cac257819d11191f461a688d2857f2c7c3ac40e983760aca02ac6c31322309402a89bf168e281c60a4075842a135c4884055817a2d644c885730476015464b832d0a86166c44f87b3182901564c88c2516b22a9427789e707be26c44dc80bd16ba11f42b987d1036e0bfc2a184551656281c3e684e309be298c60a80db01d20afc16186390d8e01d458b805f00a91f4661289910b36227c5038c148f6712c4303c665042902f64c88b5916ba3abc8498c25090e20745cc855b06f62a542cf8fcb137226fc1ef8adb05461f1c361881d15b60a8c0618add20923fd45dc8b09093e2a545cc90371db2166c32f8a2b168e22843d98e99182a37147308e75006617a418a82e90bda15447528e691d7602f43e8892d043627e4143867f12ba3d8c38086071ed63de42fb851f1f0241a448f4b5d984a16445528aa30d86030c3d846db8db61ec25adca610c720f52462cc25173223125accc1b132222a25abc3dd15112d1e44f8b4695032a0403b4b5580ce11f42b9834d055e2a06540878f0e2d2d4e59c8769153e0e7a4c8cc25090e15cc5f0842b0a6e150423e81b516760acc3ac8455182a0e74534863907aa26425a8c30b18352d3e491883c84e3126c138809511992c86590872e969707641654543836e150a5a4c6cb0cd2150a5a3c5cf0b710836106822694bf094c17f8b449243297c4904055890e0f5402a48378e0226d41dc455b984a26c441b41d98c7229845cc8b391032156c4a381d909b924865eb8b950b45095e4908256968b227c36583ae96870a0c2e44b41844e0cfc02f83bc871f0c2c1c748d5834a235259ec245186106e60dc840a965b2cec2a04a8983762a22595cb3b0a791bee24385730a821edc59d80990df502f605e8b1b8f1628a2536c06706162c6a02aca6d036a01520b1c1630cd92ca68348336964f1abc40c4b258d5e11ec34787f8932315cc24280770896026406f87b68df70ecc1de891913222542368c3810df5162e23786d08ac318ac16543cd889e162c23183d5128e15841e6803680d7024c03548ff834a23fa52ccbad14b120e6750883913f12c7e05687b68873155c12c40bd8a4e10e44cc40bb804202f205ac0b501760eea58ec0b501760ef20b7c29f02dd29b653683b2963712344344b198372))) (q (ReplayFast.packedGroup 6 0x189428b409d84ae12c45444071815a2d7460d406b94d21132021c3630b4d00de01b80b7076500c609180bd013a00c454d80bd015a227c1998c251732048c2b980430a2e15ec3048229100e306c2eb806b00e2297c35980a1068a13d441b83c4814330945cc80ad00622a6c021860901410276033889f184a02b42b98485017622a460d82bb0152036c0728595017e019c60d830b015204c453689c1137e1f1c1be862b0d660b2c04e8099067e0cb205fc9a114322c0205dc0ad0ab501c65d88bb90d96227c3cf827916621ebc4d2406b984a2e6405680311536010c3048c1b061630945cc80ad00622a6c0218609183615ec2eb85170452048c2b986b300d60d141a484f50f66017c2c4406b806230945cc80ad1536010c30480a0808702f444f86cb024630941ef89b9134618cc23e8b39008500c605e86cb015a227c1998c250ae6058c319806b152a12a41bd8bb91762201c03880bb0c560b2c395803116621e6a05dc6cb113e0ee436188e30cbe207422b8b2480e31e7c3308b3b04f101ae05e889f0d96058c3198c25024602b42b983df138226fc355847d00e20a0c1a6806b16de2d2459d804280d7309454a889f0d9618cc5cc84ef077218ac165872b0f3619ac66a8aff0f2a0d442e5819500d501c661289b1015a22a44e089bf0d5602f460d8a5f0d960df43598a9508fa0f7c44f81630c66048c2b981e907be26c420e85d3017601c458780bf103a2d0447489df13b208fc1ba41e98726306c54a823d054201c43cd866b074e279c59d81870a7a10440f4890e87272d0419f800504da0ef4034839316de1b0c1f443938d561b2c44f8c2509de0ee431584d10f2a01ac3e0896b12e20e4a021c0430f350e4e0ca88bc86fb08a411083e886eb13743fc4163984a048c028866506ea306c2588162817b02f40568c1514da22a460d429987be26e448e41e38772145a05ec37d1536305409180ad08be0a6460d80bd0a1e279c0f1834914321eca0f1cc2506fa2a6c05680bd1372048c60a845f0532028205ec123182a032c3c640a1984a2e6405685170452306c23e81230ae623ac59c8837073e20741e2890f04da04e458784af017a02845a086b302f2078a14cc5ef05310df60918c15184a01443328375183612c40b1425787b20df20b1ca951672095c1cf83d902c5095e59c825686eb117c61280ad05321b8c36187b0853330943d582990f620f7c06d87ec84db0efc136433b937225f219cc3fd0bfd010e60a86cb113e1a04021845486672cdc423432d868a0ef2167c68f13190afe1a8822e824702b44758b390246305444f8a610c720f544a382bf00ce12341ac89ab184a22a43cd8c1b02be036c15d42bf967223ac0918c1514c218e44a3889f0d96057c0ab879b18490a6661287b10db61b7c462425793e6205c336414d8ec60852091cb39029a293c4758257015a30945038c2511d6143c1bd881d152a2b6409183b8829b2ce447580ad0ae61d6461283df07b20f745cc8a89057e2a6c304857b1836279c14c875907b212e40a642998a76286414c42bf8eb20f641ee87b685632284490426d868a0eea077ca2114e60f2407782b1126d07fe1858588815b15cc1c08c2519c607fc1ef826d057e02cc1ee8a89081614ec59d87530d16279c0568c15113e1b2c319879b14c2132a056c0ad04910afe0ff83810ae610ac29b81b5056509e660a86cb1732227c3ce82790d5509b60ff826d184a2f8467182bf119612b40dd82b28493019c34582488583092c5148e611cd10afe0598a9b184a0f7c1c0857317321d4c3458b3911d6306c40c83dd13ce2b74544853b14320a6605983dd151211f41c085730d7e0acc3d984c300ca00bc32e84c5097e0cec1e6426d83fe0e042b9842b0a6e06d415941ff984a2f745eb8be1070207fc60a889f11b609b4242844d089629a406f80e30b022c94475881c84f315f4471876f0f5220640358b21059509b661283810ae614dc0da8be100a20df44c041ff984a2f841c0875883b729843eb4163827219b2074c3d504da0fd2057cbad03b501ae60a889f13c901461c0805080ab05e414f829080a315cc035848d00ce2c7402a80af00a215cc2468067163a01540578c2517c2338c07481ff02c60b041de8339069a131426181b50a760e7422a83df07f61a2c50c41ff890e309402a80af00d612340ff8bdd17ae2f8454d8cf707be281c3e684551302305406d8a69095a227c31c815f164d07fe671857300ce2c7454d8b53059e2e6419c85a1098a279c0ff8c2514da306c3e141ff982a227c530863907ca2d542618bbf14310146454848d00ce15cc60d80a906160aec09889830b1e0214043829903fe0144257427180ce2a6c256858f0b22092615d8c1a81d312b446580e9130107ae61287ef17c20dd20edcb391139058623e806701520c2c2c7813a80d7015426981eb08fa015454d8c25090e2e6440c806b03b6306c0f5805504922684057827114321eca035cc15113e1b2c3198161126a2c34583806b0cd6137434784cb00860b2c5328a5b0d5209e41ef845484f312a41f688b10baa16da138c1db03d601541248c2517322a6c24388190952306c56e89a1015e0ccc19c84c51432130a124ca071849078e0f1819c83d701540578c2517c207ac25688cb03760acc4c041eb984a2f745eb8be108fa015454d8487103a) (q (ReplayFast.packedGroup 6 0x299c3da80f3158226240c58901042d04f64c7885c825f09d44a740f391d6299c3da822f03262b02003c0072125028660a868f13fa0d72003cc171832097460c8be101e630540038c170a9e198c25681a50816134c0d0823f19c604bc55788cb1fea41a442984ad182e30640d2854f1b860c5442181710e7a398472680a1159e1a2a050c0eb1db2307c1db8f77049603347348a291d4e3a8c75e83cf001617ac7b185f30bf2086c1778f851f360b8460a8eaf0c2627e47b589f701421a4c2fd8a8504c2265446b858f1596091a097c0db0d9602a424085831215001e0798c15182e05c46e18c19034a153c11f8be111963fd48348ce317ba2f5c13a8377025e3b6409e8873000d04f660b8c19034a2f844658c1f076e3ddc726824b019a1cf47308e6914523a9c0798dc3062a210c7518ebd079e002c2f583771ec617cc2fc8ce302e204bc76c821b05de3e147cd82e1071a153c11f8ff517ba2f5c09e8995039e073410c8a8504c206ac25682b3125506ae1c681a50a7e078440182b31255001e3658dd90da6307c1db8f771c9a092c0668c1718321cf47308e6914523a9c18a88431d463af41e7800b0bd63d8c2f985f904360bbc7c28f9b05c229840b888eb10a606ac5598b0d16162c2423d83d512a2148431e83a907a616a4518820913f2001c7b582b713ed06ae4298c1f076e3ddc12580cd1cd228a47538ea31d7a0f3c00585eb1ec617cc2fc821b05de3e147cd82e10356306c757861313f23dac0f289f704ca1bac6f782f084cb298447583d5129e2ae41b482bc84333054530813d0b8a18b41ae847b1ec641a447789f91ed6079660f885313ee02840d5c2190d1504f67b18c15183e0edc7bb90690d2623bc4fc8f6b1f02288451b88531f9627dc7eb80a10c06187c345832f13ae0cd446c8fb51fc209aa097c38d182e06942a78aaf11060b5c57287210bf607344ca809504de133c29f81e5151e27c2079cc19182e06942a7823f17c2232c60f8aaf1732338c5ee8bd7025e03cc76c888311020b7406b813d156606ac1c6864f18360a8454a8bbf0822061c13a8c170a9e30640d284d50a6609e43e48219009209940b942a18a7e0684275810503ca1c8444741ab982e0b740d2854f155e198c20584d509a606ac32781a0827b035c60b854f034a034447588cb183e04f460b81a50a9e2abc1c68721151904f633183ad09aa298c37b87c881e7305c2a78c19034a03447b18aaf027a0bbc7e582a11832305c0d2854f155e1cf4726824b1cc239a451480e905da305c60c81a501d2153c557873d1c9a092c7308e6914520c6460b8c19034a153c091804901d21574173817111d6232c60f8aaf0e7a39341258e611cd228a453080f302260f5459783ad04ea1d7c4c4898f13160a6460d8ead177e22cc0a08a3f0fb10c666e2831510860a644bd42ed9bb20494421829912f50a8611f88cb183e0edc7bb8ff520d2393412580cd00161cf47308e6914523a9c2f589f90bfa3dac2fc851f1f020b845108a371fae180c30f832f066a236410982a1182e30641008205138a3fa47e98fb51f7d0a860b8810484cb01a4181826484e3057417a412f982e06942a7823f152a232c60f89b1177a23f413c82710a7e2a9c134812f06622acc335898f0c5204b41a04117822e18d44c6413d982e30640d28e4d0496033439e8e611cd228a475380e9027a3b6410d82310e4e3aec7568299896201d209ecc1718321c8454640c7827a031a12ec1a50a9e2abc33a890d17c212040d2867504ba12b41b9412f983e26c45de88fd142a0a844d880cb142a305c2a781a502e21204082829903ce079409742a194fe1a7c50640a38146207a14cc0cb0152100c0d0827f090e10d2082ca4d182d04060808105039909e654d85a084e30ddc24a85a084af3f2c4fd4247842a18c446b4243982a29841f240758b0201d211fc4a10ada14fa11ecf630c2d084612183f106350836232878883ef23e433c41e99ce639d460c821104190766055871f025d06e660d81790ae9066660b82eb02e207320cacbbf13ce306c05480b882df1fec2ce4163984a2ef44644155983a08b40e841238ef6305a074cc1705ce1dfa02fc20500be07da05ec9b909021142056cc1d05b2088418c40a19d32306c757803313fd00c61c0803080a72ce456f4051982a298431c85c2809b30945cc80a0806300c42b981b9017a014c07480ad184a014c05e804d090a019c4f7805114da306c2c88a9b04ae1eda074c0ad0062048c60a889f090a019c6128051119a18e4530868f059603a4026848500ce27bc2b98257151214fa091c4ab04e103a659d854d0a9e06642768155045e239407440bf8b620e5a05ec0ad017e2a6c2c88c1b017a305401884ad113e014c31c82cb0e6612ac0b040bf80a2095c0568b5d183602f4018888d00a6305444f863905961ccc0b040bd815a02f454d8591183600c425884ab151232b42b9853a817b02b45ae8c1b00a2095c25887b6817705bc02d40718a960bb41234053806202b403884ab04e202b40388a9b0062164460d84ad095630942b986cb182a019c242830b096205842c08a89027a235c07f8299017608a441b86b300a502ee056837a813b05c4407407181b601c403382bb184a02b460d8591154a2a8c2e78c150ff60762038c071119600c2038c6cb182a014404e80708143) (ReplayFast.packedGroup 6 0x1c8453540eb9f6a062a059ce9911de23c41778f851f360b840598c1b1d5a154c0758f6b1f022bac5108a371fae180c30f8273065e20941b5903d0426066c60b8c1901ae1c84535419b9db224dc2308887102218747f440eb982e306439e8e4d049639847348a2911de27e476c80d701d502ce1bb8f6307160e341c0864f03263b6482489f91ed602ca0c9c4b1030618c20c5d037183e0edc7bb8f6305de3e147cd8f6b1f02288451b82e11f963f5c30182730c3e0cbc412836b207a084c4758c17034a3efc5458fd31fd23f7c7f0873b13860c4c4eb89d3145a29d4328882f0dfa04120a0cb9919c616840a08ce3173216845df803500fe338c5cc85a1031630644f38a18831712c43184141977e306a075cc1718321c8453540b3a126127c429825681432b748244085982e08140208a3c806b2f8403f803514c6032c1d640359f6a001c60c80850cc62cec4758b99182e10cc54a8ac7157e066c24f87fd1ec641248498be119c640dc03f80a11f9603ac60f83b71eee3fd4834873d1c9a092c7308e6914522134059848105e60f7c11c84b315261bc448d8dc502820c542918033010600d20abc1a50ace152429d40b397c2338c60d868b07be1204179408597322f84671807f010a0f7c24082f2810b2a6c2d0868b02ae305c60c81a501660f740c58c1913ce021c04285748317085401c88d682af1204179414989020acc17941418ed61c52079c5670a7503ae60b8c19034a15cc3848a070eb614dc1598a9b010e1f0c04285a113ce15d2050cce310a501fe0038b9919c62f8460a8dc300fe036c44186cf0d961b4c76c862501e6393460b8c190e7a39846e18315108601fc0038c150d9e1b4c31286cb01b606945cc80a114c223ac671827507020ddc1c68c1f027a055c59d80eb0c62214c3358ac109020acc05281390d7a1fc40a088eb14c204f43358b6b0f8e1d940c58361045e10442ac88f3055207942f041418b42279c0a4841a81e70ae42d08bbd0572393412580cd182e306439e8e611cd228a4753831510863a8c75e83cf001617ac10d82871bb2424c53088eb206e3fd47e5848113aa3ed425988ef0dd227e46f7867f056e3db428f8f87133617d47eb83fd0c0609cc124903720d2307c7bb8aeb076e3e043fe88ff1962157a075c6d30476173c3e389a680ff393460c8e61182e1cf40d28b99000e370c18a88430142424c12580cd1cd228a47538ea31d7a0f3c60a8a6111d640dc5f08ff520d2338c5ee8bd7001617ac0798141183e3ddc1db821904ea0ddc1c6838b1ec604f42f987750bf22a54429868b03261d4c60d8eaf13ce184c478807f13ce15b429f84b90a060acc45b407fa09208244fc8ed9046e03ac03f840c81d70e2c075421981e6338c3a98bd717ba2f846718b99000e393460c8e61182e1cf40d28dc3062a210c05080f30282307c60a906916d2086460a8a6111d618d42e087450e8e2a2c1f6421984321dd460f83b71eee424c726824b019a305c60c873d1cc239a45148ea71b860c544218ea31d7a0f3c60a800b0bd609a42b6904910a61a2c0c9866b1d5e184c47882870bf223ac560813913ce2b1c60d8c1514c240dc60b81a51fea29dc10480a9143219cc3268373125e052440d4219832614ea0abcabf158e066c1334149885e10d20a0cc1514c223ac60b8c19034a15cc1c088ff0a6e14ec54d8b3b158e299c0ab8635128d03ce7268c191cc2305c39e8b99000e370c18a88430142424c5f08bdd17ae2dd45b589b11f9627041ef89bf182a2984475814904ea0e041bb8c1f027a03cc1c08f77183e0edc726824b019a305c60c873d1cc239a45148ea71b860c544218ea31d7a0f3c00585eb06ee3d8c2f985f911d630545308275027a0e2c1c689b109023f2c1ef9037034a3fd4834856d028218f431687c70476163c10a80a50bc23ed41fe81e509f2241c04a8e9911de24ac1f588f10e42306c75682ef1db2154c7c289f91f363dac5758193126e073c102882a82830e0460f83b706ee3d8c7bb838b071a09d460a8a6111d641a412d85c515c625244a78e9911de025429f8b2f131623c47da84b905de0ff42c7821512563e141f587211f36306c7568ed90282154c4fc89371ed62baa0a4c4811c9a092c0668c1718321cf47308e6914523a9c6e1831510863a8c75e83cf182a29844758ff5001617ac225844d01ca3b6410d8287043230540d2823b0b1e059c12e847b029109762e086350cd6052210cc2170c5a0fdc2e285c111de275c4fc8fb51fc219fc10c843302ce12e42c74219890223ac81b8c17034a41a4824849f08f611ac5638f63167623fc22e83a108b20e6c1d581cf04d215c40d0835900e62c142de8a9c84133ddc33f84c083cb305c0d288ed14ea10a45074167896e10ca0a4cac715822cec0c5853b04d22c0a050cc1514c223ac5ee8bd7021a1a3c0508c15023604642909093049603347348a291d4e3a8c75e83cf14c2370c475903717c23fd4834800b0bd6036c44186cb0da63b646ec821b07a60a1c0a489b107be0ae43e380bd1f96261c1c0823b08623d8c60f8f770c6228c417783b7014a27e47c285f71ed63e6c7c082e114422bac51b82b70d461de42f04149982a29840b340a181420d745ba8b6b02ea1cfc0bb87411516052459e41ab890218c421d80a50d79064e53088eb1676213450e8ac681e7))))) (q (q (q (ReplayFast.packedGroup 6 0x252a26fc18702fe085411a86ab042e0d8c1c444879f0228842438f8e89ab26e41bd42d7982e0b5c1de43db81ca0ae20edc221074d06261ef89b903b62ce454a8b9b0ee623ac56489b909aa08344df83df0eb6117c60f83db09f20f5431786370f8e1fcc33581891832203417588990f5a1e9c3fb8c1a83b7305436388a70d26036c28381da89ab26e41ef84d5114e241460a44d593720f7c26a8b39152a2e6c3b988eb15920f6c48281da87b723ac59c86910d2627743358c150c6e1d6c1ed41db8902076a26ac9b907be0ddc22644d38b0219d2028cc150d8e229c3498ccd00a1076e60a81db119a09d412444d18c5e014a267cc25152a25da1ebc3d7183d132e60f82890d76095402b4245975a20d45128b2304890b76563881916760b7460b44c5967609a429f44c187160f6412444bf8c4a25da25dc4bd0a7d126659d8498809b30944df804c89670e34012406f871a01ba247c48f0afd12be673894e894f0b5c51944a58a9e08fa0d6c2d7184a2a5406d8883035a0c0c16885ad094a0f7c06d822d045618c4240844a894b309444186e50dce1b5c1b18c15151a16b44dc8c20892b0f7c3458c208917307c246834d0af112265278ade82e7191c0b943e980620fa460b428f94360a3a243ca210b56265c7c6447f830e20fa1e4cc19079230740db85b4879324945f086e70792308223cc79f094d11be53086391672254a235ca61174e2cd445285a288d3174c3dd446591fe00c460b4461897214da0b4c4a502d100265a6800888b329e41304457938213fa22ac37711fd112623e841e888b1a1c15a400995060022220c0db09021142014c47f005105b660b816d0402041221ecc250f8e1f8217bc6830d320bda157c341055d10ee1598a168873246c35a44358d961a3c530872b086318e444f870288572b6456983a4882f1e3c237875b183d0ba61748e73019a092c7268e4b190639d20d3cc19182e069c3d1440d9842298c23442df982a012416f440393822ac2046c08d18350a9e06b82a681331ccc04c404381f2010a123ca89048d045e088811681df03bc60f43ff823a1c8a14ec9b905390da644f83688283153c0a04195977a06521c7c38f1831017e02f8c1883ef2a5c0fb4199913e066214bca97052d02f61ef80bc84db09b460f41ff83fe30621f5cb4518390fa61b78438878b0f1460f4317862e30821f2c90318410f4e612859f19f2145a1e8c3ff184908461088c1683b3094c0ec42b1967e0ac21e7c4ad11190e0e1c18708866722ac1994387937e26d214dc3870ec508de2e9841681173064224838b071a08dc612838d0716135c0454237983a08dc38540a7861600aa045c08b04ea1124222844118320e0460f8c2102fe08ec5f089b9149e10f4054830b0056029c4d08a090535029e47589b917c2188c2f8408b888a112431880a70116025425a43cd8ba216f403943c9935a1e5a015c0a900550efe29b8c7d0a810ef632a8c1687772a545cd834e873b12ac33a439b92fe30921cbca9510f1021e04388ac82df05bc6124395964a30521c9c68907d1078e0f18c2486eb25fc61242cf84ea0b3a1b9c373034a09d42b9853686e7246460f436985d61e9a1b2c1a5182d0d163f78b9b0b3d0d061c08c1e80ef307c1c08076867f08dc2cb40778ae601da198cc170ece1e62196c48500ce04ca18cc38110610a9e16c8afc83970d5c15387608247305c1738171024631e40e542f18fde2e6c2d04035973200d2176cc25177e2af2157cc1f08fa0aba16ec1a50a750b3e59d8538852f238414b42b7984a1fa45df836485530fcc7ef4143828611e409a42a19fd6084a03ccc1b015201e2149c7ef052507e653d822682f73064328822702f607e20a6c593029908460d28210810b2cec0424281983e123445c4265983206942b9805e847315cc11c426192321f5212ecc190ae6019c0ff406d80f601b420d42579d4208c475e87268493036c22542398062235460b4219982e153c0b88651034a0412108c54f0cb1079615987a0833703e439c419782720bac02487bd0399062e25c84b70d7d050659d839e821f0d2c3d040eb87be032c22f80bc81670cdc108407f834a153c5574035984a2f844dc8516800f2a545f080350702307c1bb827500fe001c4758b99182e30640d28ce3028226fc5b583df138202cc4218125062a2c446ec8dc5120a298408780eb11d6298413a8381183e0ddc09e86cb07160e3411d8631125612c43908c1b11660ebc0c6818f040e0c1c34e866a81d7085c31689010a6a21344c4886f049e067c10386310962065c167836081672f8401a83811eee307c1db83771ec6393412580cd0016305c60c873d1cc239a45148ea70bd63a8c75e83cf0be617e40a0909313623f2c1c5838d00fe001c81b8ff520d2338c0598c1718321cf4726824b1cc239a45148ea30282424c4d88fcb17c200d41c08c1f076e0ddc7b18f7707160e3403f800711d640dc5cc8ff520d20334753800b01d6193c76c8fb505ce00cc25884d7032618c48248a87093e212c29889bb050103ae5f0803507023ddc60f83b706ee3d8c726824b019a002c60b8c190e7a39847348a291d4e17ac7518ebd079e17cc2fc8141212626c41c5838d04ea01fc0038b991fea41a46718bdd17ae306c4bd88f101d6305c60c873d1c9a092c7308e69145225ec4fc8ed901ae) (ReplayFast.packedGroup 6 0x3b3c47845279d9e27e2174c2e91d4903360668ea48a3b0334753400b819a002a192c3250a5514061928ea2862b0c54293448f862a1542092c1250a4d033e59c8500817f033c05f44418dae11020cdc7ff033503c60788c1c860f15341834297852e30821b6c57f1831028e1b680a2872f0e5c6124127824e309201ac03518490a7e14f8c1a868b0d1461243098a3a3052084c309091d0136084804c89ab135461242f185e2309203cc9e700f102264e080888a73088c29c44b381c612ca0fbc91703ed14063b9866b11d62eb456440f18da603c2262ca9505d912f624087ca89771f1c17644518bd61142257c21b0bf911462c385fc86f30de446b4419824a154220acc1b1d5e00cc2b4440198363ab42b7856880871f8c07e879d0ece010a1f3cdd90eda06c21b2c2e91d32002c75285ea826300c41b2409f952a150a036c09f00da04c21f0cc1b0bb6202c2d3435f8af6307a1adc26903023062188c361095e1482183cb3b0a9e233c1ea42fd90c2001a171c05d08010aee1c38216853b019c15d4297975a2782144cc2513622f041e8423f95360a720ffc6e317c211620e4c49305c506062a781a50a7d05ee60e80c90e6d05a65cd8a95077608bc673884a82b3306c3f188b30511055656281c91441039e48c89cf03ed01de60f807700ce0aec1a4858e818b027c03686bc81732f843d340a5984a1fa40c4868a8147117c073409b80623062044c80107c101ee2628ac680a709d41c083771832307c03d84a10136004c61080b91842026c03d827507020ddc60f83610146169460c836701be014c610809b00f6128413a838106ee307c1b085a318320d9c67680a5025a18a426281a5182e2ce2029c0890b5e04b414188fd0c522cec1ee8481082a1efc61284ef17c208fc22881a5041a305c02940b9983a1e4c0db80b9098a25a40aa8c148173306460f836106ce01a454884810a59029611788e50b8e0d6c51383dd090216ca04dcc190c6206041c58a8900f60e3404d822902d1026e03d809b04ea0e041bb8c1907162a2460f8565182e12842628ced06c2028c2d285a3014a25441af822f0b8e30844e989e30b41029603d809b04ea0e041bb8c1907162a2460f84a106c20d9c26280a5128204b41338c20814b01ec2508381183e09d41bb8c1907162a2404d8361098a18a4610409b84ea0e041bb8c1f06c20d9c60c838b151201ec044812d01362cec11f409b8c52308203dc2750702307c1b085a50b4601ec04d8c2081472bcc57b85ae8137081c5cc8c2480f709d41c08c190ada307c1b085a50b460d9c034838b071a04e42d4807b050625d447c88fd15ee2be40448a910c8e12042db86310b1e0acc11a8415014a27bc35e85e10b6214042e685bb05fa031425e8c1680f716a409c8275070230642b68c1f06c216942d1836700d216bc57a8af30136191c03d80a3183208d42d88c17034a0e3c60d80df18320e2c1c681a50b5a0e0460f8275183a16ac61040a38c6208ec35281ff0f8a0a5c1148c1b04a61a9c10b407b8702307c324864700062bcc57a8c190ada01a42408159046a037c1ee80a513de14b405186bd0bc20bf41888c1d1836031403d80b90d2a106205ccc17034a05ec05c84270a0212ea0acc381183e191c09c8c190ada01a41c5838d0c6221c4544823b0d4a07fc3e284c50452094c3ab8ac7060e3074470821702b20f4204dc381183e09d41b085a9183215b42d285a306ce01a41c6822f000a239c49a85c71272305c59d81a50a7e12e4281850107ce21c43288c2111ea289c159809a897b12f40d2853e8b6f09d41c08c1f06c20d9c0448647183215b42d2806904761a940ff87c5042e08a41298757060e30740ac83d08b631da420c45ad8606129a14bc297038a188c61245ab8c421c7442944199032238410b409b813610622d4c27507020ddc60f83610b460d9c55d8ab7129a2544096822f11e6171c4f18c208b4b2bbc57485ae8b472b8456b85ae86d740dc81e836a8b37069437f459797322a2a0b9c62702e5164e2c086d88b1330940f58d0115f512163b58696826b120409a42a590820a9460d43f59fbe288c7f042a786060a9a1d9c48107b2112a05bcc1f00ee0e042428067016e0fd21bfcc1f06920dfc1d9458784ae086a047c08f039a2054493458390ee21ac6128b9f05720e6a2bfc1a5104514f636e853c88db2a6c4f383d087df0fbc2364293952a0a4a2bec5f50bee25bc7c2457b80ce15cc1d94523862a148a1ffc89b0d262eb41ff4579820e0482290c36113da1d52271c8e7161614d209ec13d131e18d427143bd8c620bca128c849148a28bc290424d84a209341de41639cd228a2093ca9502c5036609386bc812b025425a40bf81b207ec05f438589020e122b4cebb1da1159e60f8f77076e28d22b0cb991841157e35587128a7b14f460a43719ec60bbc1b8455d8d261c0a2adc8a517ae15a22a9c4dd0a390dc681b8c1f1eee0edc7c285f906e1078e49281e28a9715cc1b788fe8a87279c2cf453d87761cac28ec89b0a3913b62768c168a7305fc3504535958e335c561451f93ce2c121b8cf9b14b90a7e14f83708a3b1a3415a4519982e1aac59c87730f31141e02e896689ff096c6104331982e1e7419844ed8c7216921d3c355074d0cae19588dc824f049c28c851d0ec113ae31a863d045e26dc51e44e399ce)) (q (ReplayFast.packedGroup 6 0x307a124cc1b0fc620cc1388308848f295c2d841fd890207120aecc1b0dde08bc17a868d02ba10c208ec111023907b673485a483c3046c26141db84d215cc2d741d994aa305c28c833111c2162a0e3cc1b173e1fbc349889b042e1aac3b38389075e297c1aa818703b50716185872881ef3abc07b8c1a838714043c58a10836728440fa4005800a1fbc61241999d6e16c20bac38109d904ce1c08258825728842bd412191d62962035c47700d502667b5809880d701ac2e240f7942216ca078ca1114ad038e2b98464800b1c9400240d192ae0fba04cc551033101b62a680d0805b30943e380b4800b226c034800502560264071802d184a01b40038c20805b308403480050256026407880e3113609d407b80e50b72032c129802d02e903de2408253113601a40ec8c25184200b40038c250a0a0ae425f40e3834a038a078c099034a0014095827500d2094c24089ef0a9e038c10f807f0cc612b42c082470cba18f427f40e384ea120412980db0d9e21cc436872903b20cb460d8c250f1e2efc1b183e10b3d0266002812b068a01a413a8c1704a60264129848101b61b3c43982490e520f7c1d88c1a813300b46104005913600144398c2500da001c610406d84a601a40168c20809718c4205402d8c72298436384c70196294a002c02d113601a4025806d000a01a4025806d182e0694129848113de226c2a7809901ca038c06585b90b0204a40c080f11841001600280e5019616e40ba8c20800b309460b81a500d2094c240813307ae308403484810e52306c09981210d2629840a3800501ee02f44d74175825230945cd889b0d2629840a3858d05ca070c329849308e61e940d38191031a13bc24282bd06aa07b440981b302ea2152078cc2511361a4c2e58b9f132a15e41b181cf183607840548543051d026660b854f034a1204129806902421ca460d8c21184a305c2e581710af204041fb4005982e069444d86930b1a26541ff874304ce08bc59d80050ca2073a036c2530902036c36986cf0e52306c6128625177e1442025c25300d212044f7804b0c620e0404c806d1841026611d8c1f0b9e30941c38c20809701a4129802d00963084036cc250d8e02d407b80cb0179012e612863904a612044f780db0da61b3c39483a3183622bc45a836300862efc1d885cf0b3e00040e281c717222e5c5448717166630c44c5832c805b012c0168c21184a226c003402d80d2094c240804b182e30942ab81a51736133c54a816907be0f4c4f38bbf032a01b460d842703fa00b2025cc250132012c129889b00d203c42e385b906ba172c610435d8d560134610409986ee03942c18c2080970d141bb806910e6012c610834504a6226c0348693031202942408c1b015215f4213875313ce286414782b302f211340ca8a6901320d72025c377090200ec07181bb005e113c0258c2114d21b12059c60b0165172e4e080b48b8f120406d86cf0e52306c610857986c616420a6cc170ee605321a2cc210b11051e0a3812d098d03de07b857882d3309454a8344823b04740b444f581ca3b62251c9e7094613d2171c01b00320d5c06582e28b83305c10a86b101d1145607c80fb0a2916f660d8eaf0066287a2ddc033107102ce41380b28b673adc2d8c03311ed164e74c85a88afb120443440138026003c0d485928abb305c2a7816c897f12fc6124445913611122a9c4011d32095a276c573077d0f5e60f838107ad131e44d855c83af06940eb44c38aa6305203dc35b00f511b60188383182d04262e88108881b15b446941bd837a30621fdca61135d0f7660b81a50aae199a19ecfcb117d0b863a788448503307c1c0848a84472bb40b082e083bf1b2c3348c18833318542be816192de3e020abcc21138229ba0a6cc17167213b2060c89f182e153c0cc40b792e2258c4a8402d8ca2089c01681ce80f3182428b82290d8100966108c2507be2224012830b18361fec34540259842222461283df004a1fec3454025984222241ee83d915120e0461283df00ce12340a68025029a306c61088890062305c1ee83d9151215cc1c08c2507be2f84671853703be14ec0ab855517321d4c2368079143207ec2c7816101820eb2012c5b10b66038c0128807100a088c3c780b7121e0fec3964223984222242b98381184a0f7c1ee83d9100e338c2d8823307720d8c46f838716860a020a6c5b7183630844448031182e0f741ec8a890ae60e0461282290446135c2d9858f029a05840d18be1075a102c29b853b0182130c2aa84c7067a10322dbcc1b01521b0464287b88b6730841ef837a8b63306c10a8a1913410c5618a89991cc2148a196cc1f18320cb41eb45ad84ba01da2d5c93703d2280a2d4ca5711ee149c2d3c03304151696514878b0249168e1938610884f0c2c3f3442196721c62039c6510bbe1944210842700e50a4e7df82928a2b173c44f85148b432a5461242318a3a08c21f6c52314050a4e81b861b1fde222c197882504260daa105cead140507d660d8eaf00663adc44241f18fa630820f7cbdd03ea07c40f7820b07da0a4a092c125133239844ce4587984223ac5d68af10da915fe200821a88a317a422844af801614742f58231095d13ae2758c16836310640d8457d9f3a266a2bdcf9d146d0b867ce82e08ad33e6c51b45658cfe15f22a8c67f1f0d0bbe177857c8a57) (q (ReplayFast.packedGroup 6 0xedc76c8dc3091e393418a84af1ec608c410d82ef1eee2424576873d1fea3f2c0a88e611402148c2ff80f71ed63e04510815d065e0cd47da8fbf1fa63fa410988d9212504ce0d288ca80ef153c60f8077095a04ca0e4c1c9184107662c2890d0cc507266128c1511360fdc13381d9184a0fdc1338c15113600dc60f83870392173c021800683b302bc00341c9982a226c3638006837b305444d869314c20ffc43341b3984a1fbc2c48c20834f085c355882c831f30541c88b390d0e076208fc7490fbe047a08ccc150d9604640f0415d9f9605720b4c47d07061eea0aec61f02ba3f5a0b0cfcb0c023f5c7da809882bb15a40b0857a81673ddc7b58f811f960bbc484814707fa3f5c81b8fcb0c0209cc1829037003201b44f580b282ab02a4240850c829f1204054830b014e141c06d82b48167280405941479eee307c53e814682972c4c14e40b587be02d2097c187051d01e646083df00f10406399813a819f270431f40ab9eda3e040aa407b9d8a0a94761406d821a044445d4019802e00641704009984a01b400481a5182e0624610406d801201b40d281bd182e226408081bb036a30945cd8c1500d20acc3ad8c1f152a028c1788c1b097a192c0298c2080db30945cd87ef17c209f428b85e5153e2082004c009182e01b40188c2080db30540048c1700d201ec25e8c25183e1924325806d03123082036cc15097a308461287ef0ea6014e54a877317361fbc1c380cf084221f456d855e80133054004838100a6309454a81eb1841014e0128758801301a403d8c15097a307c324864b198202ac029812f1842305425e8c1f184a002454a8dc5091e002c7308e69025214742f5873d17361fbc0c487c710a623ac726876b0a4628444b6814b182a01b403f82988297212c560864506a212741178b0716122cd439a814b000e224c2848241133d052e39e8fcb20d23fd4849812d02d206cc56c828702963ed41b8414b88aa24f449781da825f01a41c7807a80a702ac034807b182a30945cd909300da133c0978069182a01b403d84bd183e33043258c2517361fbc09b8a9503ee0bc456e82070ee21dac10b80c3046a0bdc4388053086504be54a80a305e2308424f8c15029604bc057414b977a37142478e611cd204a4118904920d23fd4005851d0bd61cf460a8e4d0a4606cc143814b182a032c3c6414b9ec6001c17788631db203dc104903700fe0a620a3c3b70c2904be03f8298815730945f080ab13723082055cc2517361fbc1cd407b80f6306c6128b9b0fde305454a82b7092a1d6a03dc07b1841028e2628c2480f7028c03d8c1f0c96306c61280ab03121f1c003885f0fed02ae60d8c250fde1a2a051cc1b025901ee60d80ab025e30546128025014601ec368412f982e00c4610407b984208fc24c807a8157306c0558c17014a3082055cc250fde30844298c21182a306c60f812f11d641a47da8ff50e7a032c7bb8dc5091e0f9c094851d08021db46ec800b1d5a15bc2f68c2517361fbc8498fcb09021e347b183b70be617e41fe81470296051c7da8dc5091e002c7568c1b0ade17b460a83e7025214742008c1f025e3084065878d1ec617cc7bb83b70bf20ff42408fcb11d641a47fa873d0eda37646128b9b0fde424c09b9037152a0bb4052884b092a0ae4726827f04ea14040558e61000e3adc24e856310c622142ff85e31db209cc7b5809915ce121c7eb86170525052e54a82ed014a125415c8e4d04fe09d428080ab1cc2001c75b856310b2218c44285e30ea23b647b58099093a2b9c2438fd70bfe185c46384fa828f04b460d41378ada12840c0412f983630945f0812d984a2efc0b4412996360c5208fc7f503d102ae0a7886480f70dcc0d28573006202ac03d8a4f11d6047c16f89510c8625940e4411b867a084a071c36f01c504060a5812d0f8101ee4758a4f0201015e4258c1f0cd60d841a7807b059e015a080c14f025a04042a589468203152c0978912815700c460b813107d20dcc24c848880db0e3432e4005800a1b2c36786d301b630840348c25173e0d8c0fe8c1b05da01b46128069000a1b2c06d8c210d9e1b4c0fe8c1b0af20e1c2e7804305f901b61a082b8806f04c44654005806e306c610889b034e30941c38269000a192c044818f000e15e2002cc21184a120401b8c1b0fc600143a88b9f0cee29840a38693113601a4036811b049220cc0ae89bd01960bd460b81390156153c080813680db00dc60d8c250fc600143a88c21034e162433b8a61028e226c117812911ca2e7c53086c70c72010c0368259148104a60948007112109a660d8c25177e02bc003816884cf172c2bc425982ae1e3a0e3c66b01e9069e60f803718361f8c6108a61028e00146128589004a19dc2b983810da2232c4898249077500de01b8c21000a226c61287ef070e071c325818f182e001c0d385be838f308461287ef000a226c03481fd097a26143638006834f0394468418f8fde30845308693000a10c4382850506c6085c02181c6822b03dc10440f59532121201bcc1f18422984349889b00d200c40988573182e063c536847d0702232c0ba8913006e2a6c27188eb175a212c4c684eb01ea04541d681ea831f308460f8031182e15cc0988a61028e226c1c088cb04b205d4489868515362142094cbbf02520b9424987a5034e063c3da42598b5a) (ReplayFast.packedGroup 6 0xc2c09a8ff5152a2e6c0d2876d14da3f2c4ac80cf0b0a09fc081810701fe09d46e2850112da086c1b88fdf1fc213f453a808e812f001406584811842008c054830b026a30945cd8c17034a1fbc04f88a9016a1f744ac81790402040c07f8291012e0752097cc2517c21fbc61084d48253079c08240cf861602a40658143026a305c0d2855d12b22304231810301fe0f3435c402380463082053cf63183e3ddc1db87808047008c60d80a4806f11b4159875a8047008c6128c1b000a27a45f0812c804730846128c1b177e305c0d280230fde00145cf84a5152a22a419d88eb17ba2f5c4258597006e029c24a85d9019e1d6c4048c1f070e04a2053cc251836008c60b81a5094a22a454a88eb0b2e0cec7fa8bd717ba41a47b18e4d0496001476c8fcb1bb21db4092851d0802086c09783df21261d6c1408fb51eee0edc48486151fae001c81b8fcb183615bc756824b001617b47b183cb024a1474200821b05de0ff430082731126226c1898dc51fda1404197883b104a3dac1b5856704d500de42c80068047309460d8023006e308402ac043019e00c460f8701057500de6108037184a306c002833b13d100de6108c250fde306c01188b30ea22efc00280cf0676052c6128c1b0046305c0d28ed90e7a1fbc4598751000a153c0b68811006e053c8498c1b0ade3ab4726824b001617b47b183cb02b21fbc459875111763ddc2fc8c170a9e41a419d8ff51f96032c7da83fd0bfe029c05e81331b8a398412f85230a3a2844200883b043629f47b5856700a9029e60f8387182e153c60d80cf173e22cc5df87ef04f20bb41ad8aa7154a0d8c26580c3014e17720a7cc1b1151052e54a88a911d612545ee8bd70b2e1d6c60f838704aa04a609087f7042e105c061864b0bba0d9c1d78a3f14e2224c1228c308243217c00340a790be001a011cc251836001401189e917c204a2011c121004602bc61040239842376420c8e4d024a1474090849f206e3b6460d856f1d5a002c2f68f63079600143b69049184a1fbc454833b1fea41a424080cb092a3ed43ad890505e609fc60f8f7704ea0edc849842d0046029a097cc250fde1a2a090cc1b024230840524121984a1fbc60d84951f960014612812f17c23ed476c8c1b0ade3ab46ec8419001617b47b183cb184200dc60f83b71eee17e41fe8e4d024a1474200821b121218547eb8601182e06942a7873d20d23fd43b68905212604cc6e2850110763dac090823d1cc22b9a099cc1702e22742097cc21183622a2094cbbf0fde21d4610406580ca0a12090cfcb0ace057450940c59ed6159a053cdc50a0101560ae8a048047307c0028ed91f960ffc09e8107093a144c2bf8370800b008c6108051184a30845cf8c1514c200140ab88ea800b305c6128c21173e305434980230d9600143f7889b07ee26540f880070b7216fc2338191031a094c0a08355049a25ca016c5d3183e0abc1a6847d00ca1eea011cc25182a008c610869303120fea011cc25182a226c01180071841009e5a885b6804730946108027184a008c00287ef182a226c2df8253182a30843498b9b11361b541fb8a61052e100c3e381510c4a12143b581dd137a16da011c023000a06cc1408481184a305401684c100aa0a041c38c2080ab173c0218077184100b601186c71841008e0028137182d00166108005004630940d9814b173e00b40578132805b12041bb854d0cea0e7454d84ad03b210ec1ef815505da306a013c8a9183602a41858481016a1fbc54a84ef032a279c06d80a7018a015411340058046309460a8005005a1fbc3658657113616fc2338c1b004e3082027c48f1cd204a429281c30331009e3f78c1503be1b2c44d8693173e29841fb80b500a2009c12d858d132a115c60b854d127e24c438781cf06c60d9c10082050a8611f4097841e805b30840118c250fde305444d869314c20fdc01683f7184a099a016cc1b061602a4027802d182e069460a86931136053c05480b507ee2e7c24087ef0a9a172c1b184ef0a86065420d812f01b6110406283ab0ca2073a016ca9508d613bc5dc85cb005a013409080f5128a11ec2e1412f982a2984349889b04b605444a1842f120d008e612812f0046052c6104023982a04bc3658c2500461fbc32b80271841052e60a86cb11361b1c0034027982a1b2c54a87ef14c223ac23584ef0b1a165c013412f804604bc0578c20825f30940978133184104be76c81c90366008c6128ff51842306c5cd87ef013e370c2478e4d062a12bc7b1823104360bbc60b873d1bb2127c54a9037209230541fb88eb08d613bc2cb8bb91762120c849843d063a08ec07b814b025d04ce60a889b000d04be83482088047008c0978051184104be01181c9184a06cc6108481182a18e4530803704b6307c260807798360c2c60a86390fde226c3498b9f14c20fdc12d83870486036c10b89f50ece137c26b83a6809f305431c8c1b0fde226c5cf8243005a0d8c3f58543025d008e612802300ee013c610407798421fbc60a86cb113616fc34987110569013e60a889b000d008e61280231842305444d80068047308460a8c250392306c60b8133015212042a781a50fde2e7c1fb80b5155e01dc06d86cf03fa0d8c2778543032a0b5406283530ca2013c01181ce80ef30540d981c91836305c03b813311361a4c0a7906914c2)))) (q (q (ReplayFast.packedGroup 6 0x424c29440afa1260fc2052cbe11849025e3558120811f034c05f40098ba20022043c01102a902061628c1c80f3042c0cd40778a2a305202ec28f1835015e02b8324809b03ec0264057862a140202ac5cf034d014e0d88a2880a3083422f84d0809f3d8c0624043800a308461287ef10a500de54d8536805b3dac2b38fbe800b00140298051184200b40578c1701ae01cc03782a6805b30940288c21000a06dc02b802d00aa013c60d402d806e12b42558053000a014406b81b7005a120402b805d183e309401b8c21000a2a6c02185910466246c441858108f201a4296402d983605541c282b30059015e0028051006e12ac65680d7036e305c02b8c25000a00dc6108a9b0b22218c00340579836193c01c838d005e08740f3853a80a3308402880af00a200146128c17035a308460a869311360fdc53082b507f60a5c0a887c702ee071a028cc2100ae014460a8c21182e05c402b86cb006e32b4349889b000a265416b4043973e010c25d405d800a06dc4654057806e12ac6128c210902015c0188c1f182a1b1c03b83870086173a02bc005006e32b46108c150d26226c60b81ad02e2265416b4053984a30843f78588809f0b6406b86ac806f013c01b80af1841013e0028c170646013c6128c17000a06dc02e82ff02ea19bc60f8a95173600140d68037036e305408c811d00a60b3c271853d09ba24a42228aa080a700dc08c811d182a2a545cd8005036e087c60f813d0a42339c02b404f80a6001407280730902305c0d6805d13ea193c027407387160eca02ec053090200140728303184a1fbc60b81b718361254225838d0716129a029c005182e014c07288d080a7309460d8be1025900de01b8005036e014c17f866e80a7001402988631842306c61280070149014e0028053010600da029cc21183622a201bcc151136001401b81ad10fe053201bc005006e0394027cc210d8e234460b4037800a305444d8037035a21fc0a64037806e306c3f18495000a03940298037009e305c33a818e80a71204225404f8eba001201bcc1b182a09d41c08377183e30841ff86c70d262984475858d182e0a5c1ad817702a606f409b8aa90f0d00b6240844b12b20e2c081833e805326e441e40238ae20422004c30d005100160028773184a2a545cd804f184206242108add05e100166108053182e309402e8007000a30943f78023009e01cc2b68bd717c223ac0d28a951736224c44d885f0012020425c84b7005a00dc1c38079158214d407a82dd167609d431881970df102060d2856d0a7e05d459d8c1f0a6a01e65708ad713920e92039c1a5152a06142e9856d097a0c2c054830f01961204030887b00e6120425c850303c901ce29f807301520c2c065813509020c3c0d285d30ada14fc2aa854901b2072c1a3840c80e705042aa87b90272036424a88c100e6067202ecc17000a23ac02981a5184a2a545cd8023009e174c2b687ef09de2b7457b8af3158214d409c876b1676041410080790a7e12e425b8503087a00b40b482330c9611a424883a480a7305c09b804f9842013c0028c25010227a2027cc2100ba013c6128b9f00620ac460f87010ee62a5459c818911d610845ad8b07161200241788053085618dc4c782aa80bb308476c8f631c9a092c0058c2500ba23ac05980971b8a0c5428e85eb07963ed40478a950b2e41a45eb8bdd010e3fd460b873d1f963984003852311262844189896d04360dc484940b3810e0014012875a811f305c011800500fe023a04bc89b000d023e60b81a501d20a6202ecc21093e3b647b18e4d0496002c027825f0a3a17ac1e580871fea305c39e9049115208c410d82ef011e40dc059805d0d96424c6e290691cc2025a02ecc25016623ac54a808f0b2e40dc76c8f631c9a092c00587ef009e097c28e85eb079622a4118821b05de2e6c2778bb91762021c05a8023013e127c7fa8c170e7a412400286570a1241a4849820901ee39842918dc5061602a4240889b0d26045c02e841b085e0a5a059c087016a1d6c002408f800a021c0598c1f018e41a41db8ed91ec63934125800b04be14742f583cb115208c410d82ef1eee24245769093016a3fd460b81a50e7a41247e58e61011e03dc7b581610ace057419783350b46084c7f48fd31f6a3efa063c73b13860862059c00500460e04236823909560a62047cc170a9e393404740978a460452047c5231b8a04cc4ac4087984a30843f7858880bb02a409f805d0196120409d40818fde1622027c005010e27a46128087000a032c6108fb5004602a41858135028a12f403482e31fea02046ec8419001629b47bb8c1f0eda3b647e58f63076e0ac48349093012e169428e85eb079617e41fe81890daa02940f78dc51d5e08c4047821b0bfe029c7eb8fed065e0cd446c82131fd23f4c7df85671ed6398402740979bb210647308e68811f13c41fa8a010c6e263c0f94087984a1fbc61085888103001409789e9184a04bc8348005182e30844758fb500de008c25e8ff5093e2a546ec841900163934092851d0bd6069439e80a9061629b482487ef1db23d8c1e59093011e0f7c24a82b305e20c5c118817f13ce245410d8575010e03dc04080b30a9e04a40c0408f800a3094011812f012e424c76c8dd90832002c72681250a3a17ac7b183cb20d2305c0658481184223ac7da80c70152) (q (ReplayFast.packedGroup 6 0x5840ae812e80cb30642b98225051a0a2c38d8a8900ca135a027cc25005e3d8c6e1848f1d32054c0668c15184204cc726831504ae17cc7508c1702060edc8248ff5006a007c1148c191cc21cf40d2852314ae0494177804f182a30840998c17020600bc60c81a5152a03dc4758a61003e08a41c08573018222a45df8bdd000e0554489889702d22b3405b83a90d161f1c4a8878312d622f2060c02f183200d47b18dc3091e3a640a980cd182a30840998e4d062a095c2f98ea1182e1cf47308523024a0bbc0d2849f2092306c0b682470b7a3dac18f8551044605740b0812e809f3ddc4848aed009e22a408d800705fa3b642c9889705d622a4834885f17ba2a5407b813311d62984345811d1382030409d863d08260f543e3878f165e240421c898b12c20342027cf631eee242424f8c1b1d5e08840198a031db223dc49b90691ed6013c0b0823d02ba0622017c02f05023062017c103006a30940178c19004e168409a813d1c9a0edc6e1848f1d32054c7b181051db20f2c7bb85f9019a0c5412b821b12122bb4610859117ba04dc4758597182a3a8481b873d093e03dc7fa8fcb1cc2001c29188970b260c4c0a1804f02c21c34139832f01ea0fe47e98fb51f7d04f660a8133184104d660a8c1702663082017cc151842087c4758133005e305a082c01f02060b0c115822d0c62088460d8229092a1204225410391123062031c73d07d9017e612818f0b3900d600f822910a6308200fc18d00c6309400f833b1841007e00f8c1f00c6246460a8a5518320634612813d01ce2a5436b8be118361b0461084b5137200d447582610d1e26841dc866b0aea24040c3895b12aa0f8a00fc18d00c6309400f833b1841007e60c8573031a018c6128be11836007c0d2805f020606546104103804a02344f3850f1841007e0c6801f1841018e60a818d0322305c0818c21184a2e644758199020a050460f8c1920d23ed41db8f631b86123c72683150a3a02fc74c82570be63ddc2fc83fd0e7a3a8407b8fcb1fea39842918125014e242406780631f96029c0678c170e7a3a644758c25173203dc7fa8137206e09cc24f8a9511522a2c5ee80070236225c76c83130b521c34027832f1f7e13cc07a4063a092127c54a8bbf1152026c5ee800702360bac44b8ed900c616a41088f6b009e20440ae8fbf030104160028c1880c740dc545810506261c32017c34d0ad60e041df84b70972163c4c0817d0aee018c2738913026a00ba0a0cf631b86123c0c88e4d062a147405f8e9904ae17cc750847d070230844758c2517323ed460a818d01ee040c3fd81991f96305c60c8e61034a1cf4291812505de0ff40ba8c190ae6064460b81a5070200940a04175a092127c54a849511522f74003858502aa225c27a8a8b062616a42ff80990e1a04ba0a0c16708c22602097d0691fea232c097411b90c6001a07bcb93166a156a07ac0f720d204dc0599037207a03d2081c199031a040c0028c1882073d8c6e1848f0322393418a851d017e08c42f98eaf1836066460b8ff51d3200cc75081f51d6e0bbc2cc8ed911ee3dac2a8822302c205040278c1902ba1cf4360832f066a040c11e85bd1cc2148a081c49f2092046c8348102828330546128191182e06642408381043e050454a8c1b1832099412e81a50ae60c2c01280671842244c046898106da2e6447589e706920dfc0c3841d07aa10440ba8a1c8283306c3ed8183069a0f7c2bb82b3184212cc5cc88eb028106660c681951841065e6128b99051106566128bbd152a2e644d883d08323063460c8191183e00c46104191982a04cc610404b879e012a0c7ccff0a3506364448c1883033f4c19783f90301062608d832f03030cd4081ca39020505f623e890a823b40dc824849f023905de35582170f1e228a0bac777184105b676c84f511a105a64758ba316120b7204dcb0d1325007e60a8c170266026c60f4017802e007a09fc2eb113e0b3200fcc1b003e1a6c63a872c801315c40044101982a294409f8c15183a1b2c40384570b7d00fe080803e81bb307406e873682b3061c02e4151870e3054365889f0e0223341dc8392829f0b4c0a7407b80f623da077cf790a4e1d2c0774145804a20c200ccfd3003209ea08ccf791212307c293814b1ed6054408c41259d32051202bce99024a3a8418e80570b5223dc03e82ac828b295c0a241558702166a0a9c0cd017d05467c080ee81031adc040414f85b60f0203dc07b1841053674c873b138601ec2d5414b95da088c1e3879080f701ec4438810828b22142d3852a815702ac7df41439f6a051a0a0cc1b0ba602a4240817d046e125c31d413f93722d3a07fc62509dd00ae18080e5005503d618d80f501fd04ee60b830702e22acc0e681358c7a0f52099c8eb16722d6a097d037020904b629285bc81d3127c0744129955a2b52090cfb5014d04767bb8f631212013c08c40ab8156013a08ccf6b02c2057408240f38a8e03ca08bc3150f16058a036cfd300da09ea029c1250f16014a081c60f0205036681e80d8822b3ddc60f83b70bf100b67b1802c81ff418407f410584e60cbc305893b020702cc830831b01ff0cdc05740f7864e183207ac32720a503a6412860c81b3209482940d39fb23fba067cfd70c01031e7eb8fee8017002c2f640c58bd217b205fc00b0bd502d62f485ea8167) (ReplayFast.packedGroup 6 0x1561c681bb00b1002e00580bf0ade3a64066404f9ec617e402740439ec63ddc7e58fb5014e0344139860b01660c6c05780e112760cbc386807b006d001e0038043183900de3a58fcb006d013e3a58045983e0edc19c80a70e1a045201fc1331b89001e0038c18806f00ac08880199f963ed4610870d018e0064500402f893e0382015cfb501321d2c014cfb518421c34063806d0939008e4ce80f0800f06dc02185b4800b001460f801f184230640718005183e123400f836f18320d7c14180670ae60dfc2458c21184a305460e81b70606001c5df847f0052051439b803701ba00bc5288bdb17aa036c57f822b182e04fc1ca4007983230741818005183e123400f836f06b215cc6108c25183604240118221052a001c0a780b8805330945df8005183e143c25483df0631008e0028c1f183a08840154007800a307c2b9801f06de0f14287847d04da128a002c023183a30940028be1000e22a46104007984230640138c25004630740028be1182a1b5c0038595113e306c0808a511372143c26a85e70666003c4d08bb90452201c50c8575072a015449182b3030e292c54e897907c5001e610801f18320f7460d8c250046001460e8be11372135401489a104520392002c023183a3064003800518421a5460a889f090230943fd8495003e0ddc454868b006a2f745eb80b7089a261c119862b01be083403584d3072a277c40e40059842008c60e8c19000a007c60b8007184a1fec24a837708aa11341d081a0806b30943e3868a800b001c0118c1d183230943fd8495003e0ddc60a8005113e1a5401f8bdd17ae11344c38c21041a1a2c01a83950f8e20744ef8076807f001c0118c1d11523082002c481183200240038023183a001461287fb092a127c6e1848f1d32054c066801f06ee3fd476c8fcb182e39342ab81a503461cf418a8257043600fc05b854b089a03cc02787fd1f6a037c032845d209216040229037067209cc30580b3063602bc070893b065e1c340a180f11cc2148a01fc007004630744548c20800f008c60e8c19003e308400385730062115460b40079832009c824803f0046307460d8c21184a0184003803516a5018660d80a918320c2c0118c1d184a00fc4028c211732041404f8159081d00fe6108c190046307400f80e31832009c8248023183a306c6108c25182a00fc5ee8bd7000e227c01a8a61070e23ac2e78395103900fe7da80231db2306c0198eaf183a30640028e991b86398407786e111ee123c06684150436051c6108ff51f96305408b8dd9007e0cbc38680c71fbe3f8439d89c31fa6289c12881e9025a02aa01fcc191836008c60e8005020a045c0078c211f96370c2478e99019a10540a98ed904360a1c0198eaf1cc203bc37088f70aca3ed40a380d1004e412424f8ff50c0a182c05982fb015e038449d9037079e0acc046403581521204185801f06ee30541e7839d0102163c0dd800f00c20de44e6803e800f008c60e8c251f96370c2478c19000a3a64066841502a63b6410d8287183600cc7578e6101de1b8447b85651f6a051c0688c211fea007c60b8e4d07ba155c01a893701563f4c069832f066a001c08782eb07f213244e2408d8046307460a889f183602a460c802709020c2c6128a9514c20e1c31c82430b9e0df40af82cb0f1e1aac10b81770a0e11bc0b9896112ae0234335851e822f04140118c25022e3082082cc19004630740028c1b061602a46128c21173201747e58dc3091e3a64066841502a63b6410d828700663abc73080ef0dc223dc2b28fb5028e034401390491fea007c60b8e4d07ba00d44e289370e1a02ac1978fd3066a0fe4082411782a23072040c39d087500ae04083188047309401181170ff62efc0158c20822f222460c402b984a007c3a9837707b5008e60c81171842309460d8221052a008c5f089b90052268401580e5801e023450c82b28047008c0db801f06ee039426688fb13b6117416980f3185d045e60c8c1b04421d32014cc2517c22a5460a89b91732179c0f18028822b0cbc13d8114820b28e430780b3020a0bea08acfd307f20cd4087ca390c1e02cc18d8105815e038424f4101983a30543668be108e20402081c32f01fb24ec0704045982e0114212816b040503c607885b10416149a02ecc1b02f20a7c02e8229013d03d67578c1b0066002a055cf77015503061db80c081df123c08b8c1881db306420c81ec81c3418459440b3a0d202ca067caed019d03461fe80ce818328847e040b797c2112a047c0ed011d021e414801e801f003c043407981fa01e2032c2870229018e228811480ab248c02a405380a63062027c3770902155c1e181af035215dc087843a805f307416480e11555007e0178c15003e161a017c02f003e001460c403598323984031402f9112306200fcc25005e007c1148c21006a26e45f0837a806b308401789b9003e08a460e82210d16306a017cc251ec6370c2478e9902a6033460c8e61022e095c2f98ea1009e307c017849f2092040c7fa8035003e30840188c171c9a1cf42918a57024a0bbc05b88a900ca046c0aa8ead20d23b6481b8a03023102de7b1804f1ef2370c2478e99019a3064730811704ae3a840818c1f184200c460b873d1c9a148c092890902a617cc1778a57026200bc01a849f2092306c757816d048e280c7b5814b01de))) (q (ReplayFast.packedGroup 6 0x40401680051842216c1068c1711d604040898107034a0ddc13a8c1f01f203ec566862d167602ac32084ef0356025c27b402d80ee03fc085823b012a025c0d5807911661b2c0438263165e1bd4379889706220ed427c40199842001460e8c1b00060e64082875307be2412005ce61000a032c0054013800a000c3ad400b800a00a460b80131842002c2a780411831004e6108013001700146e280291c9a148c08180311db2092c18a851d0aa6086c60d8105183a0e6405780451eee29f460f90371d5a002c143856500063fd44298fcb014a3d8c05c83b70e9609cc0958019065e00bc033814d07f23f4c7da802c808b0e040708752802730740148c17000601141c0801300aa05f2022c0d101b2001460e8029182e30844758ed91c9a092c6e283150a3a154c10d845f1ec6148c08180311f6a3ddc3a58ead00160a1c2b2820d0a9e306c13a80450246306206ccc1d1842306c1cc81050ea6034c6104045800a216c60f80031fea01242ac8129131e0a247e58a01008a412409b8c1881a3308460e8c1b0732041405e8752815f308460e8c1b115100c674c80291c9a0c5460b8ed918321cf40784029983a00a460f8c2100623062028c005019602f406b891b00a100a60028c21183a032c60d8399020a01d43a9891b00a202f200bc0170009006600c81110051015614d8004800730640018c1700aa307c0188c2080ab01540024017802e0a62002cc1911120014610406980d2309202ec05d184901ee07b8c24807b230c612403980f603d200fc039007a007a017c0d901d200bc05740239cc203b460b8e4d0045021e47589cb010e1bb413140c79b8a03ba011cc191cc21cf401140c19cc2031a052c0a50f19027647586b112262b1a049c09301390076211801c8103216c040408d9c96092c60b80ed01de058c0468dd8813b05c41738895013900a67e58028811b023408f40679f96307c11e80c11fa6019a059d037065e0c848249037093e039201bcfcb1eee051c01b80d10165040e0038c1881fb306c75785ba81eb3ddc7b180b9006e02ce13980b281cb182c07240b38c1602ca072c0fd015d01ee095807b0e963edc0188f768167040c057c0af0165015e0038056813f027c612406187b20182005c00b01e9022660e88b301121aac0724117984210dc2238443019600142668c1c815f02bc18d4115983a0704163410f9cc2306400383648213398460c80071d320ba202cc059184902de05b8c2481ff03fc6124105977e309204bc097184904060ab8c248113022461240f3952a3092075c0eb184902f605e8c2481cf2d4c612407980f23092072c3eb1849038e1c38c2481c31f3461240df8e26309206ec2a31849036e40e8c2481af1f1c61240d593823092069c2b91849033e67b8c24817726fc61240ab952a309204acbdd1849022e6718c248103309440389c106e900ee1bb845f00760acc2294005800a065203ac6950069010660b8041024501ae59c863707a901a65cc8a9511d62ce4331838d071601d451d866c80ab309402a8003182e01ac60d8083183a022c4038805124602540658481038a01a423c8080810b003c2588581010902560358c1b184a020c60e81ff1841022e612806b1836020c60e8be118421352042c3cf001e01b4159832b053101b606583570d9101ae612806b111222a4610405580aa01b460d80850ff63092042c0db00aa08a40e88c1880db01b437180ac80db01b405686e700aa056c5218a470006305c61283b90c4a30845cc88e307a2206456c85c88103039c1dc406d815a1b9c02a8c19001e0a64000805b8772309202aca43149230941ba856080370f6419540038006222460c40039832000c612401781aa0152001cbe101ba306c61089b90006138406b89a103722f8406e8c1b0156033c61089b90006138406b89a1002e23ac54a80811182016c06e8c1b0156033c0408c2113722f844d088c10006138400d83e503fe10a42248c1e80b7089c02d803103fe307a02dc65105ce06940424003984226e405580dd1836034c06784b117c202044d088eb1732000c00380cf0962022c17381710a9e01d42c081d709aa0cac05d4003812a04e40b581651182085406b800306860f940ff84291266307a001cc2117322a545608b0d1372306c00382e700b6000c0364095819e001c17380df190a025413740df893608a426a40d784520dd205dc2290175021604280d681bb0cec61040d785ce069426481f881a701bc0674081819e0f7c21f8447184a30845f08a950102306c069838313ea307c371845881a70f7c6128be1152a020460d8c2107b20acc26b817f134215d2055c0ab0452049a055c0ab11fa309409389c707922014403867a815702ac0678c1f184a15cc1c0800705ce069454a8095013a09bc09c8913073e3082055c4e1184a2f840558c24819f001406781951841033e4448c1880a737643b68052818f03bc01f825e8173307c1db8f771ec63f2c4848121019d01664d8800501ae0ae44d88059000902de5a987010f8d01b64d982be80b301b402c40ab938e0e5a04cc193077d02464d483511676093a046c4351b8902066128bbf02dd01ee1db861480ef30945cc87c710ad01b606481bf04560b641688303183101ae5f0817a80cf186415040618716196a02cc38d07161c8431882b301221f3a027cf77009d) (q (ReplayFast.packedGroup 6 0x32c00b401d8052004c0068eaf0dc2010a00dc0cb0009005e610837b0022005c29880d2802f00c461080050096002c1bd83df0022065404f84b1033e005c002806f182d005e10a80b1116d001e00580050062012c6108011153612c408283d107be0e6400080070ada21c401682330069001e00580130062308400c800d000a00a40128011002e2a6c0cb80831db20424060806304ae086c05c8f631f960414000809b0166006c014800d003200c46108013032e0424060806304ae086c05c81050166026c7e588b3000e043424e870d1f6a029a00dcdd9001e008c0154017809600140188c211536041407583d0802b00140018c21001603ac020803b13422862008cc210016012c01880050006004406580eb0076029405189a1143100460058011182e14e401f401180323084018804b11d6000400780b7001202ac06d8add07a1003e002800b004a3084025802900620064009800d1ec6020c76c8037019a04cc6e2805304ae086c484800101ce01441db80bf079617e44759037032a02ac24f80db01460f4407e80a100710026002800b1842012c014802500620064009800d01c6127c0ca9049076e3d8c0418ed9006e033405f83cb0bf2000481b80b71cc20304051803301fa086c53e803880030064002800b184200c42588009000212ac2c082331832038c008805b01020152000c005001600646108031009600240008021096230641e786310156006c0428299002208cc04080e300b600542cf4009801600241e78c188013002c0028001096218c42e084ab0035000660c80310032002c002801700020024114803d0732016c0268701003900260058005000612c400b83d9079e18c417980050016308400b84b107b212ac1e78631009e005c1a590490552015c0048105001d013e19484e909ca01a4027401d800a002c025806d061602a402e40158062006405586ab003a1c0455a8014809f002c0818005182e024c10c401d80620064610804b0e021024210401595b6037a007c0311842002c014802f0032004c00680051d5e031404180451db2086c14381951f9612ac038867500fe00741db8fb5009d00260258003000a00640188c21001602ac1ec84ab000212c41e78631001201c41e880d5002a003c33183bd0d56151427284db08ea1c040fd832901ae01d41f9840701ba023c0c382f90521015e0058003000a005c1ec84ab09620f3c3188663077a1394202404d800a040c0058c1704ee086200bc011000a002c610803105320f3c25885c10102005c0188019184208cc071805a802f013402a4011801600140018031005200646108013001a0a6411983cf0d7e005c25885c10c62020c76c808b002202941d68109021e41247b180c114c63ed40ca8075076e23ac1e5825701fa01ac7e5821b1402013a02ac6ab0062308402580ab010208cc02680ff042e03743b48adb0841012e42d8c20809300a4017800b0dc223dc2cc8ed8806700a4610841504ae02240634011800a002c1e784b10c6215b425080330022150200ec0290062308400580051db203f40048e4b058239847398e7500fa083c00e808c808b042420a4041806204141cc805e807f002c0028003019601cc258821500de306201bc0190496123c01f8e4c806715b4544804b001500c600580ad000900be019800a8053040c74c402580263dda00ccc1f002730640018005004a1d6a003cc211832002c002801909620f7c00384810006001400582f3077a14cc297853900d2305a003c00b000a000c0098c1d005200641ef875b183e12c406a80cf07320414003800b00060014009801907be12c405d80d5005e001400584b1183a0e6408280310006002c00284b1047612041de403180ee173c11988710132305c355836904c500be017823b09020ef2017c005000602ac0098c1d07be1d6c60f8105013603541cc807709020bcc13a837712d2339c0e940079b8a001c824802d00ee08cc438809900a2305a003c00b0006001400c83df0962001c11d84810779001e00580050006001c0098c1d00320f7c3ad8c1f096203541cc810500ee08cc438809900a2305a016c00b00060014055875b096208ec34a8631077a305c24881a50866059c438818b013a1cc45708ad70ef9001e0058003000a00340038e99091e033405a8013183a00a445480ab093e40dc00c884f07be1d6c7bb8c1f001212c405d80d5019e0e6476c8105013622ec016800b000a000c258823b09020ef2016c07709020bcc1de827506ee06d47b18097079617e401680050156030c38085dd09ee08bc0248090805b3764029876d019602f422d805104ae3ed42318e4d0436015c01b40298016000c002801907be12c41e784810779004600581850ba6004200cc013183a0e640828752802b002c00283cf182e01fc2e040118696018426c850a801f002c001800f0021004e005800501063062006cff50007002c00280030159002e002800d00163064153817b002a000c00280c9090201cc1598011077a1c84568401182920012006cc21183600340088019002604143a94019800a08a41cc81148027002c02c8c208017306c0058c1d073204146108045022e004a005c00b183a306c00280f3020a032c610885b01a60f42005cc19000a307460d802900160ddc03d8275183e0e640828019041a041c610885b11d6) (ReplayFast.packedGroup 3 0x3064014802f0016001461080310032004c0ca84b1093e001c75780c501063b64022821b00ca004400080e30006016c11988710012002c0028003007a0052004c0191842412481b80c10039000e014802f001600140098019184200c40ca84b1093e001c75780c501063b64022821b00ca00440009037001a0024002800313d1002600c8031184223ac00080db001e002405b8add0ea5003660b800d008e007c438904901820072006c02f00320094002800b1842003400980290062305c1db8195093e001c75780c501063b64022821b00ca000481b801704be012453e801b014a3d8c3a5812b01ea009c8244017800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000002000000040000000000004040800089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000002000000040000000000004040800089000000020000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000002000000040000000000004040800089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 107, 114, 122, 174, 205, 229, 231, 234] 0x4a000002000000040000000000004040800089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
