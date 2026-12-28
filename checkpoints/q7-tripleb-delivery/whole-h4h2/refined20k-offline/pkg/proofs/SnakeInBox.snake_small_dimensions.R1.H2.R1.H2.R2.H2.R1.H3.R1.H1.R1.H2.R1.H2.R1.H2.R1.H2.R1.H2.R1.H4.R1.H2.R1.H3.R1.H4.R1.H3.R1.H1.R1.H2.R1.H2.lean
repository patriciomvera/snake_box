import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1161f7)) (.fork (leaf 0x114197) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x15a29416825)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0xee1bc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdf5b724c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2c45682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1141d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45282d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c2b847)) (.fork (leaf 0x1161a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12589a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10813f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63857)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x118a2f)) (.fork (leaf 0x1021842c851) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1422741081d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6d05a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1131c5)) (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11b806)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437831) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b432845) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdfdb824c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xce595242)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x17a2844e88d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb224a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6565234)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xce18c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1ed)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10b13f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4d82302)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc758e3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x122894)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x12681c)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc024e)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x117197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b736c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f85d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63b47586b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc658523e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x17a2744d895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2b44682d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x15629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122814)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1a433863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x72064)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102159) (leaf 0xdd5b3364)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0xde19c23827) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe35bf37c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436831) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19231c62889)) (.fork (leaf 0xea19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x85)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x138840))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de344678c7)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e43a869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2944682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb2362)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1c61cc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb6d66234)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc758723e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b44682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x121892)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19416825)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdedb624c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x120810)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35606a86b914b50b5616a82cf02f90b0e17082c2861f1384271873e860706343bd86ab0d450bfe073847c85f729743bd8a0313c90bd60c686ab0dda1a8a179c3c1077a060a178c3bf0a8e0ec2177c41d0a3d0b362a885128597155450e8a50858b23ec16242c986ce0da40be42c782ae233c162c8ff03090b0e16c817c85832ae43c642bf941e280c28d42bd8aa6144a15dc89f114605fa15cc513055b0d941b1817c8547222452a415794ae232c0ab88ce85430a3c182429f86aa0d440be429986520cbc0c1428d9e1a3c720fbc1f71a810a2e0fb8d3e850b07dc69e428383ee34ea140c1f71a7106ee0dd8c5084ff06ec627427d8376313213dc1bb189509e60dd8c48838b07146214275838a3102139c1c5187d09c60e28c3c84df071461d41c983923092136c1c9184509ae0e48c2084d3072460f426783923072132c00b182909860f68bc484bb07b45e1425783da2f02126c1ed177d09260e38ba283af075c5c9424383ae2e420f1c1e3170907c60f18b8283872dd40f881c316cd08d60f88b628463292c420422d9496187a115c3f514b1089e14f883514b50896501860b0f1908863a48aef0e8d087e1af817c843b295426f8217856a0c7210ac74d0d621ca2109c68d0d1e29a20fbcd35000234da0fac93d127e05fa013ca53060a009c18641e58e522ba439341d597362e7402dc60d00b6295a035c61d00d629420e4cc19031a306a0e2cc37187203ae36180eb14a106fe6138aa1185106f66298c550dd106ee6228193188d034e6038c0515322f72053c0a717e1002e0058c0117e206e400581e703da30040698bb5178a2f5400581ed038e30040698c0317d22fac5ee8bd1178607d45d941b9952a2f22069cbf117562a245d6400b83ee034c0f68bc703ce2ee40f28ba903ae2e640de81bb037e07140e481b900163c6c78c8b288017002c59b41b983722d120e4c1c9169d07160e28b5c837f06fc5b641bb83762df20dec1d51715034e0f681e7038e075c0f18bd917b62f245e28bb5176e2eb45d28b93170a084c0e181bd16ca2d9c5b08b5501a62d4a109cb750cde2dc20fbc1ed03ce071c5f68bef17ba07cc5ea8bc5176e07d65d18b9b15022e720f9cbdd151e2f220f8c1f116a206245a941f1837a2d520f6cbbb03222ef20f3c1c703ca2e9a0e3c1e703da071c0e181bd16ee2de45b88b6516ce2d845aa80c316a507b60f18b8683cf075c5ca41e583ca078c0ea8b8883cb075c5cb41e396fe000c5c041d7971a062c5c741d58376071c5bd41bb837e06ec5b541bf838a06fc5ad41c5839207145a641c98392075478c8f17164d07560058b34839306e45a141c78376070c5b441bb837e06ec5ac41bf838a06fc5a541c5838a071c78b8f151649071e0058b32838b06e45a041c3837606f45ab41bb837e06ec5a441bf837e070c78a8f131645070e0058b30837f06e459f41bd83762d1c0de81bf1e223c3c58f41bf80162cb20dec1b9167506ee0dd81bd1e263c4459041bd80162cba0ddcb3d0373292459c400b948a2caa004c00915ce002a0dbc00915ca002a0d4c00915c6002a0cdc00915c2002a0cac00915ae002a003c009157a002a002c00514f2001a0c9c00514ee001a0c8c00514ea001a001c00514e6001a000c00114e2000a0c6c00114de000a0c5c00114da000a0c4c00114d6000a0c2ca4b148e29920c1ca49148a298a0bfca47149629820beca451492297a0bbca3f001505ce515800a82df289c005416d944a002a0b5c9c3001505a642c800682cf215c003416590aa001a0afc853000d055e428800682ab213400341539096001a0a8c849000d053e4238006829b20a4001414b904e000a0a3c6dd000d051636d800682871b6400341418dae001a09fc6d3000d04f63688006826f1b3c00341358d9a001a099c6cb000d04c63508002824f1a7400141258c66001a08fc631000d04763168006823318ac00341118c52001a083c627000d0406312800681fb17e400140fb8bee000a07cc5f5000503de2f9800281eb17bc00340f38bd6001a078c5e9000d03be2f3800681db179400340e98bc6001a070c5bf000503762de800281af16e400140d38b6e000a061c5b5000502ee00385b3000902e600385b1000902de00385af000902d600385ad000902ce00385ab000902c600385a9000902be00185a7000102ae00185a5000102a600185a30001027600185a10001026e001859f0001025e001859d000102562b68008812715a400440918ace0022046c5030011022e2808008810f10640044085882a0022041c2cb00090206164800480ff0b1c002407d8582001203dc2bf000901e615e800480ef0ae40024075850a0002039c27d000101c613d800080df09cc004406d84e20022031c0fd0009018607b800480bf03c4002405d81de001202ac0bb0001014e05b800080a302d4000404f810e0012026c0850009012e041800480930204002404780fe0012022c07d0009010e03d8004808301e4002403f80ea001201ec055000100ee0298000807301440004037809a0012014c04b0009009e0248004804b0114002402380520002010c0270001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x1c13b420384062942186c30d14a50c2e1858a52860f0c1c52945e392aa296a2f0c95714b517664ac8a5a8b8f06dc51e4325864a295218ec31d14a917064f38a5c8b7f27ac52e45bd93c629722d9c94f14b516564f68a5c8a2b27a452e426b93ca297212bc51514b9078e0c585fc837300242ca408f84d6023c6078c050d0e301a047c5b304ae2fc40dc825717e216cc04781e317c62f2c126856703aa090c0f88581046a2d7c53d8b6083732f745f081b903c5023e0478bc8882737f42098dfe8b77157407381c68b7332243aa8c8a884f109c0be45b79216244c53445818b022dca12bc25717f10dee1bd8ee08b6b0dec76f45b384ae2fea0eac1d5173d159e2b38bae852f08341058a5303060a5c231830c89430b6c16f82d10942263a2d8c99d13420da22d7cebb09e23af22d6c1dd154607822d5c4eb09b2299a2d4cdab066236b22d3ccdb0f6e33722d2cdfd120237fa2d1c763031e061400281828b43346c0da8d188b3f33a46758cdb19ba333c55d8cc68b3b2434534459b8f4629422ccca59151a0f9a184c30914a5165e15a84868b270b2428f4591934614622c7ca57068e0fb41c5458b93f627d453445899372117c4c744a1937229521f4ca5b053614ec22643d591fa23e453443b391422294166c2cd14b90cd62ae81fa86432944104820284cb29641f483fd07cd0976087823f0471096e37686f302fd06d612d881514a106ce0da81b302f9092630d867083e70ecc52e41ed87aa240452b41e7864229520e4c7010e0605fa0e3c4ef094107160c485c0837f1bf437b817e83770efc1dd8a66814f36ac19a8dac801706fc2c481bb038a075c61a81c904ba092400581c703ce07b460a8c05182e07cc0538bc9180e19245ce40a797462edc0538bc9180e19ac5d640a7978a2ecc5e18bd717d2029c5fe424984922f4413280d317c9097613280d304ba2fa45ff800b182d16260de8c5e837f31cc638858918c206fa2c4c1d7186209d413f826d837a31720ebc26d0b12095c5ff81d704ba2faa2c4cc1304ae2fe45f88c11180e2a6c602425783ae2f9c5f281f303c7070c5e641d7838609245e941c384ae16242c581d703c616040e1458b83aa2e822c4c567176116065b885df16dd15f669380071a5115be6b180051ac915b65298d711ae60b7c52c44c59c720f1471d44938926296c75889a91d65124e75884191d650dee1bd8edd09263b6a1bdca5b06f63b742628eda86f70dec52e456b9dfa06dc77f42619e0a0024783425d84922f5c130856703ce2ed2124c25d0ad60754124456b8ace2eca2b4cd57056e35520fdc1fb14a1159e5d5806b1759159652b8349051e0e2a2aac1850322060a2a5ca5d13fe1dd44f54547855e0b9414345418b921caa295c00105ae14aa29eca2f134a2642297c9af133e2652295c291050d14664cb8b131321103e302878c87eb0fd41f6840f0cc91446499850d93462652285c6390b8a1702284c8a90c0217f2283c66d0cc9141652d8a55106625640aa81671109140e49688428a0303ac035879d03f513fe24684fd8c6e18e40bf43438686294a27dc607031622a4307839889f33a3c24a8e9089e7054c0a784f289ef1d0c09a80f5030913ce52b84f3162a234227aca5b12aa2c3c4ab41118222047c33944f39192295a09ac73f026a1d0a276c3450676060a271c8110d821cfa26dca53005a0d1418344d794a21574220805d94a2017403281828883294406f844089a337f46ff83c3122a295a266ca5d13c62c544f5421f86b6087a102c20514a1131629584a78926296a252c51914b9128e405867089430ad423e449d926a24dc0bf4493940214bc52e448d8cea041c23dc681030911d604f8a5888c7294c104820b041e060c19b846314cd0186529830d004e296c22a844d010201840c14473813e2962238c4b5097a299a235ca8303bd11a610580cb03c1119e07281fa88c7294c25a83390619117e42d885d02fd10ee246848f030510e621d843902f9116e25b84bf14cd114e4fe8444889f295c4678b0f11a1041e33a81070ce111164658a568887254452d44418416080a02ec1fb0402017421fc20d030510f64888917030910662668a52819b296c24780cd08a1105e15a8a54882b121c553848086f3154c1bc437b9db63b741bd8a0514ad104e483890503090f2e40583ca882314ec1c1440f8c0e295a18fc31f14a910366478ca48817336c1088cdc88132bb433d412791a6295a07bc0f7024e05fa1b4ca1306d1101635686a283373b140cd8ec687c7044418943c39bfa0f0c6ff43dd9b9e37921edce47032a39221e4cee707910f66567851a87971fbc31d8a350de20dc43f3437786ee3bc21e4c3771ddd0f16495840f14a90ece28e8ab30a250eae33b8aeb0cf10e763788a35132d0e6e49585dd06d90e6631b85fc871f14b428c4385932a2c744c943818e9e1d4c534437d9d1e1244748437b9db614f476e4379833a147a1bbceeb03523bb21bac7350e660db21b5c5dd06d50dc63c5878902fd0c8e456832286df28c4521436d8ce22bdc339436b901618ec3384369942e29a21afc7870f0a05fa1a7c7ef0c76198207ec0fd02fd0d36373899a864722ac0bf431b8e7e2c043a043198cc22bdc32f43178e462c04390431594222854534431382d20612163c2c714ad0c4652a82e1158e0c7a170c32314a9) (ReplayFast.packedGroup 6 0x1e4e07185e88f1f1bec4dc898e8eff2944106806503fd1dde303867f0cc9057e2f0815f08851dce37887e68edf27fc135476d95060e223b5ca5104062a2c10244278de2268c4cd4425884a109a3b4c20303f601040c1444b94b60344265829b07d22b642254767851e17d23b2c2b30be91d86529802b0eb11d7e14985f48ebb10d4219817c8eb3294c14d84cb0609164637885908eaf29744fe893304d50bb6218870285d70bac176817c8e7324e449d817e8e6b24e4399c83f0c09089e1138a528e4f382c70683c31be21c866e98ddc8e2b0cc452947038aba039423e46ff9d26159a376ce6b1d091ba67358e7e8507396c71782828dbf380c70c46978ad237ca336cdd91be519ae6ec8dec8cc736c46e3465f8486366a32dcd851b3515f66c28da08adb15f42b6465599c233d2328cce119f5192e2aa8cca8c9332d46654643996a334213cc279194906f60de8c808c6f319c6404635837a31ea319cc6718f518c63118e950cda39f2311c4c50cda3a02262c4c50c4619ac72e44c5898a39b2311c6230506198c71846238b42197c70d45a18ade196c702456f8ad219546f745698ad219446ed45698502192c6e4428184e216846d94271848615bc6ce42438ad2090c13882811a9515a62b48d86848717fc12186491a1917fe2d1864319ed168e2b5863719c515ae2aa8635199915562aa8633196d155613c8631194d09e61378279192109be0de826f18f906f613381bd18d10d161a28895113a0cec2aa44938eb6061c2d14399915a17fc0c5877d0c2e0e621bdc8190c45070e0e1869683e3070c5fa81f10ad63032133c1c304ce124c5fb419b83360dea346c68d06f51a460cd86908dbb1a3434846db9d1a3a8236cce8b1d411b5e7468e9e8dab3a2c74f46d39cc639e2368ce631ced1b3e712828a8d9b37ec70846cb9bf23842364cdfb1c1d1b1e6fc8e0e8d8b373c6f346c39b4e36f235ecda91b791ae66d48dbe8d4709f46c841f79a0207da350cd0303ed1a7e66c8cec8d3b3364677469b995a3302005c00b19391a660058c9a8d2f2fd413341c38d2e070c5e7469797962f8a130cef504c109fe779826084eb3bd477c426d9de63be2047c08f190908d60478c828017023c0058c8683af08d4635408f8d2e09b413f8275011e075c6194697846a31ba34ac23518d9098677b826086ef3ba41bb437b9db20dea348ced706f516d676a85b48d1f3b4c2da419b9d5e066a346cead0335160675585808ce73aa42c045679d4e159a337cea50acd19b673484c58cd63962145ce3705150a1671a828487b738cc1ed84c51c810f6e1ed8e4e8cd7198c3358e2d098a38f2335c3db1c95198e70b865f9c02196e6f586559bae19466e2864b9b5e16866cc856f8ad2360a13ecd5104f909ee6a7827a84e73534139456d9a9209c22b4c2810ada15bc6a385691ab115be2b78d668adb15b46ba41f79a2a07da134cd1104d10936687824c8afb342c12142818c920a042be8d090b4234722bec57d1a551926679864399be18de6648635996618ce6518631991a09e663c826f837a3192133cc0b03e106f62b581bd04f209bc6158c0904cd06f60de8c568ad72fcc249cbcb17bd07565b081d4851b2d7c0ea4261851a09842b58f0284c30984785428d851a124c2b58f0089270984784419b83363b0c2498eb88337066c76645818b023b042498eb68b03066c76545678ace3afc2498eb48acf066c764428b85161314722428b87b6394a142c285098a390a142c3db1ca10a0e14184c51c7d0a0e1ed8e4c84fb09f414185691ac10a0e2b78d6e84fb15b46be427b84f609f42b48d5e84fb15bc6b6427b8ada35ea139c27304f615a46ae427b8ade35aa139c56d1af109c613882730ad2356a139c56f1ad109c62b68d7683ef07dc13885a11a4909c62be8d3284d30a2c13485a11a4509a62be8d30849b0a1412685a11a4109362be8d2e84870a0c12185a11a3d090e2be8d2c846b08d413e808f185e09ca11ac1bd18b507c60f8827b04e209a461641f1837a31620eac24d0ace075412181f1046a1602317c93b0d5e1dec2f24463841a118a285c25b08be05fc2eb850a857329742a782b88b3b08fc06881de89a337f46ff84d10b3906de0db8a2f1479165e2a785968c5b14644cb84f114a9151e0008546817b063421080c7017915063a885408c57268c35c87288a13062c31b850888d7082c065846b08d118a60c4850a882f26ec4dc8417090d10160c68404850f0004148841f050d04560c6811501c602f21b7c00906dd189e0c583988c4b0edc54383b08b1b198c578866888a30fc40db84bd0aea163203eca5b00fa020422846218c1206443e389130c69146e40b8009137a24a4521451794ba146c56a85168a3b297428e8ab70a2d02260c880888c3f146c52e45138a26297230ec51d14b918363d38a50800f001c40f43838706295a302c0011055180e4a98a5a835306a451645fd910629522fdc1b70b190f9e1f38a588bf3064431a45f7919a295a2fac001050d08b6035822c8be7233c52b45f1800617c20cac195126117be4468a548bdb221452a45eb910e2952226c44d14b517a60c680bc870f0e1c52b438b8716295a1c4c38914ad0c161828a5288ab115452d444b8896296a2f3c45114b503fe0c980fe8bcb063435141ff83fe2942100c20114a107f60fe8a5084ef))) (q (ReplayFast.packedGroup 6 0x157423347c599b61f1466e498194a60c2455f830692fb247473949758c0e06123c9c4e108f912162708484822f045c3c945b381aa16ca4b8c783143227ba14ec29d14a5166e404859a92db25b452d496f90de000c0c1496d8c062bec2ec496b80060f340c1495981c611f24abc1370e8920d65288203150a07fa3b6c0d9021617a21c3c059070d03f6070814d01f915966ca8db71b02196a0c7c8051069061e6448c8b030e063c0c1434986920a3c3b6856488f719fc23d495594a60a6c25c830492a719d4579867892a3294c14a830c929f177433a40c1818203642f4494b86920acc3b349498106060a4a3c6b713461c8a4a2c63d0cc9250e52d84b907d1250616489398a5220e2498c1b5100e080a497c193030924b652b8a0310b1215e52b88570bed1f5614687d48d1b0a3434646239112222c0ea87dd0b5e188a367c8890d9d0a0e445888905051bfe14686fe8cdf0a3433744c58b5e222c44481d50fba131474243db91120f6a34ac5af0d2915b63ee856c848716bc3ee81d504863682139c7dd04e5168e2d781d50b4633ea13dc7dd04f51a8e3ee86a2846b16bc11a41d78b5e075a0dec1d50b5e06f2047c5af011d15a60ea87dd0b5e15a46f642718b5e1f740ea82708cbf07542d787dd0cbd192e2d781d50c9515ae2d781d50ad515be0ea87dd0b5e15ba140c1d50b5e1f741408dc68c6b07542d786348bff16bc0ea85fe925707542d785a319e909e62d781d504f109be2d781d504dd099e2d781d504cd034e2d781d501a515562d781d50aaa334234dc00b0d351a5e2d787dd03aa1a5a36ec28d0db9066e146819a8d230a343484581851a1602339c28d0ce51b4e44586d28da3222c368428591120a12145c8891c4e0a2a491c88b1cbd24764458e608c8318fc320817e922718fc32081f4921b03942f4490b82fa087c15983ac92131fb4475490781ce080a481ca970471048e090812302f924063bc877514a2095454b823891f3102c67448ed933a268453448e5816a173c24647c98a8217243a888e48f8b1f243e2818491d7202c37d87e691cf229c454817e91cb2bec39248dd9b560d146d64201836a204410043cf99b6086c66e43c7878e0f3c53348d985ae0b740be48d394ba1e0c50c85bc91a31e0c52848cf946a1e3a466cc070d0e3012465c63d1791232652b8dd50786070a461c73902fe20c44ad48c18e7222140bf48bf8236095411c48bd9d3a39ec74148bb8b8a1fdc39148b79d1e21bc74848b383aa16bc137840d0b710dfe195832d14cd0aae14c82ab0649089e113837f00b61112458cd9714aa36e46dd85a91b3e22be6bf8d88912736d46db85a91afe196a448c3770d1e0f24443488d88020d1c1d6488594b627f434cc8310885002e2d78699111a31d40bd88850015223611a800a82f705ec630488b9caa10dc72b45af984e0354614428d8b5e295475e89b883ab07542e5828c8fbb1f7452948899c560fe471448879df60982442c1d7011d220e087887f89be12ca43ec2b510f7137c23e486f92d625a40c2486d80d6186c1d84869856a10041db486794ba28643f548638d061a14534485f8cfe184433d485994ae089c305844490af2bc409345d1830a1744246485594aa26e42ee81bf0ddd214e33f86110ced214627084b2909f1854313484d880229544dc87e890971a0c3f9866890930a4c421484794aa26e42ee85fc8d4f05fc0df86bb0d4d210e15885f487f3210c1fc8a529087247452b468b8c360db2344c68b0d1229a22ccc4010b3121063a686bf0e9108863a686bf04410cce19981829073154428f48378e9a061241ac74f0e8520be1be8e9a905b20b430245359d063a5a264ccdb0f7633720f8c4c90a6a17ea0e1cddd1be2381a069c1c301a607c2415cdb5105336246cf48278c2a05fa412c7f70449208e4c5898504d52086747896b1d2105ee644817b19150f4e6fe83d31bfd1a9e0fa86a6903f15842a887ea890312045638484903b39bc741481b84da09fa40ccc890ec6322a40ac55f0a9e1faa409ccb11971203e06881d88f7b14a428f443d99b61ef466e41259bfa10f46ff4119824a04642f9460d8c1a04dc2cd411d824e0474222480d85d20b8c0be41ad835606b40be47f5833e06840be47f194aa17ac58882a28913122c24446a58d4a17923f5c515163a17023f4ca55078a17742f547418e9a26e43a047e38bca05fa353c17f0d4e17923f0cdf51c1503b605a80b101da13da3eecd43053a3512045c08b14cd03c639180f10e511f6e12d89908faf3a1c74d41ed83da060a3eac6dd0ce60ddc347826d079209fa244c48914cd1f463d981848f9f1b84372817e8f9b32e466747c394aa174c4dc85ea8f7f249430d85dd0ce1050622181410bb11ee633d8af50ce91ede33f86130ced1ed629682568f5b185c0f144d589aa12ca3d1c60b0fee198229fc7ef0f45129e29f84a68f57226c44c8a6887eb0fcc33f83f4853b089c14e8a568f5326bc4ce89988f4f294c260802f06091e960ff8aa504011bd60bf86f503891e8e37187e68df30484091821e8a0f180428386268cfb184433f867c81b7294410580db0ed51bd637c86f502fd1e86085817c80d301ac03486708f3f20bc41d86048f2f26cc3a987428ddf17f42f5815109ed1bae37786eb02fd047e08f8125000d10de4a0843714b91e560da806b0ce1) (q (ReplayFast.packedGroup 6 0x29446638cd311f12b3e04c8a58954729740d187da943b026c52a85db1439129652e84a50a25115622a8aa30bcd2b362a984228f4325f4743411382261e82545c46b15152b2e32a856c959309140f84007900a001a563c0310cc12b1633586de951710fc0c1805903c10ed61da8a8b076d26d6658840b197226d250eca1d0fe12b0e4658bf1119a09ba102c43f0409099e465826693ab32ec66789d4958328046d147bd82fa019e03383ac8847108c2bd835d0f79129656d84a484cf2334133495994b22a5c1f347018eba0ad44ac45e58e021792526c3eb149924be1e68911125d13b66d584ed1b592afe1268ce519f128b66d58a2d1b59014e02981fa956f2adc2de4abd91920f6a55dc197120501261c1804907152ae607280bc849b2474126456d923a15b2134c91d04d11a8648e86a083ef24740fb4271923a09c232fc91d0cbd0a0648e8280956f2c242ca4ab593e2218a559c98703562942497c92f03050a9615285f4955f26e40df899a955714ac5294aa7945e28c4431413f8d76179409f874a8f7f027c31e87be954b0ad42cb805f08f9148e29185fa807b057c0a38184807300e401e83ac80870edc02183ac9543153c2af85be85d7087c0be82eb0ec927ae52e8a0311421702054c0af015217745364937926e27aa409cce90b3e169c4094a9f8a52153c1ae81a30a3d2a7625389ff03b1126624c849b030527962e989e4953717744058134953336ac44e8dac93ab102c672496f893625ba078c0f113aa1ca23dfc8110f7d130e29285fa8667130c52940a79b5636b40538332952b174c3a8874292eb25d452b4a918b8a05fa4b7c49912dd2a3e43d84df151b017c2434a898c2e19c24bac975058d297e52b88fb14bd2a1e04d80a90dc21ab43608388927724ec202479381ce1e4a542c20f0412299a540c015001e0ab253dc9a314ed29e6528820b01be20d253bc4df0c5929d63bd877d02fd05e62778178948f0a6452944198832296c4d14777948e2ba43bb491d9a0e1ff4682408f923a023c5398c7e811f023c64b4a739912322c5578c748fc7370c5308dc087131ce43f1406f83b201bc0ed42ff833210c448640799266296a03bc07700f20e22153c2a70be905e62a882fe82eb05e40ba8a6683c724cc1b889ee808b18040f1403f830610fc02c8045009600fc0444a71838e13bc15a8ad908fd06ce0d984290bd129be52c834708021352525c1b50bba1d0a2f9c5f3045708ac52944d594b20b4452544b7896e1352536c1bf0e7d1dce51a88090c761dca3f3c63b0fcd29ae7038e090b4a37a43354a6593720d32531c74d0d661ca251eca3d0389200e40186830cf529861b08a5894bf20cc42b4629813a18a2527c45f0dc929361f88a6694970fb41f34a4991ce1812523c6070cfe199a522c42f086226fa345c9250d15290e0ef8a8303c118a612d86289483336c10c8cdc947f295c1c48a83071528f60188a5294772a4411c4a3993fa1b423edca5d0a52271a34fc9a30fb51a7634f869d19b633746698cc71576331251bca5b13fe110a28bc4a713fa145a369c00f002a087c157840107591b4652e826b1616165208ac0c902290a2e14586d284e70a2c368424d849a09ca11ac235192d24760478c988da72474369427d923a39d213dc27b0fba09f46c94a3384f6363a500c27b1b190a167118284937f028450044f189e229544df48c393fa230a504c0131411181605586049183230452d49098c762422512c40114b12126171835110910dbe4db836e8edb02fc3b64561943229442b0890691cb02cc472494b9372295415a84f108f91fa620087e8900318ec40086830ce91cd6455873485cb0b94512435988660d6216cc2d9085e252a4c6c5d5131928b644a84ed113a24ba08bc431022d07c61fb81f08a57107c1ad82b30a5518de34a863691ab20c446a4a2b94b627f40af4a2994321452513c42f086205f2403c8070f0614fa512c42f1085288e7108284943b117c52a42fb94ba24fc17d4a1b8bba1cfa507c0a30eb9282e120823b14cd28263ae8842940b281452e4a07926627f42ca4a059142280c3ba88669403028c0be49fb8b960c124faca59080e15e41f349ed8b8a251a4f5c6af0bc9279e52a89e7108d189e30086268fd71fac52e49e9923206524f3c83f10a927963a887448b8f282c2e346a58d761a92215c1af107110a6214842b02f927064e08a5a8d9f1b3c36841dd9b02362201fc03f00820772491ce0707b7248c70e83da92c3258474849e3874637a23d2c7a514a1012e024804f03b90116022804b03b927763328ae90ccd20de3a88836918f20243f348c5918a231c22149d5828a0612443ce651cde3a2436d86dd06ee221c1e4868f117b22f433949d19412171a4e5cdab068636b2302c49d1062181219fcdad1b560cfc52949c99b562b2c6d646df8dbe0a0a4e3ca5d04ae2b4c30f49c58bba17aa4e1c109021a05f24e0c6b71346110a16fc2df14a526f603f8182808f076402381de9377294466285a7136b333c672448589c2120c564848493670284175436f902e0dba21fc20b087d26be1a989ad8a5a147a4d5ca5b0d66110a35fc74d0d7e1d1a28bca5d0aa2067428b435986b226a614782cf1085167e675859f198a333a4ccca5503ce2b1418f46e58bb61b942e281c48993132421e8184931b1b94314498794a2) (ReplayFast.packedGroup 6 0x17d2074c0e901e61d0a2d1ca5d06a61ed2004c00914b103fe06f80fe8b3f260c4c4826a817b29542ee8925020e279a04ac92114d100ae05180a109520baa004c0a3014212a4004819f05d5002624f84a9012a03440158009014602842cf84af095613c412e81b509be138452a85dd017a22a44538a6d01d6168a05ec4df14aa177425484af0b5e02f448680eb14a20c3c4c589850da116be05180a109520baa2d6c3ed02ad168e05e82ea8b3f167c52c45a18c2a117a2cfc4a909562a7a11ec23d049e08e22b7c40d0a850a8e52a82a315da17ba2b5c8950309151e36f81d5096f0f0c6e944578186024440d42838bb628f2066c2ad0a8d025625584a90fb62972042c68f012101ee52c8a5300f62934186407b94b202345268a67010a0f9a004c647001100ae25389fd0899002600487ed15461de403d4009954628d400487ef11d500265518009114e22a40e484a9095a12bc25587890056023425b8a5515e500ae3f78aa30f06294400488a706e21e240d288a914b229840688095095a062424f84ab0b8a00ac2858a54812b08fc24f84a908ae12b45298a5108a2077c04a84dd019907563f188cb15a2247414187dd03aa16bc2d08e188ad3167c443456795a2232c45945558b3e1f522a6cad111961f8c48e8622851b1f8c56888cb123a0a342d7888b11121f740ea86310acd13163f18ad11196247426245438fc6198a121cad11196247412144e591962b442d144898fc61b121eec7e307b906f646581bc88c71f8c4658ad1123a15a2206c8cb15a2197a1e4c8cb15a2192a1bbc8cb15a215aa195c7e315a2232c48e856e8597232c31a429791962b442ff428191962b44495427991962b4413c426f919609ba069c8cb01a509de568840c848f2b44465855483d32b4434d400b95a2002c6568cc282931f8c56888cb123a1a5a061c59f06ed02462cf83c881171f8c6e5406f95a232aa036cad1195100de3f18dcc806329645268a6707f60f9a015ca5905021394036840100b61f441f3400989a61fbc52c8aa300f600c455180d10952127c25684af034a1e0c528809100b6030c01580c30a6214ec29b84a70df6024402d81a515461e0c5288acd00de1e2c3c4845f095a0a0451a80d109e224cc4cd8595129a215c0b6823f03c21c7c104858d006e0024045403795461e0c52881a5095a294c24f8a4d061a009c231823f0b5900ae2f3855d0a6214dc529823f03c20334201802b005a0c2401b814880f728d4475404d894e14a4135402b841a294c21f804d010201ec18483af076e00ac0f485e9043d076e1868027010210fa066c20914a6293401382968187024402d81a501a208fc0ec4091834a2a8c3c18a51159a01bc3c5878908be12b41408a3501a212a424f8091154601bc3c5878908be28d42788933084d02462f3844d094e1bec04881f50dc9024652884f10b2a266c2b1871f0cc20fe4013843b08ca1dfa045c99d1342218a037c4ab095a12a424f8a55095e21fa036ca530a6e14c403785310a6e0cac036837e80df0c341f58a4d00db2a1412385ac80632964018860700b62a8c57d878314a2069406884a9093e12b4278806d00de138404585e70122030c106820900f9030e11f81e081171bec3c4878b14aa117c51a893313fa16544cd8a15142226844a6873506e2030c50e85db112a1eac3ff84f680df0694294827703b601bc04a820d00fb294c26e843b149a009a036c4a9093e12b425784ab10fd00c65518a3501a212a424f84ad095e13c45298281158e00c4256849f158e0a045298aa3146a034425484af09561e9c13b893313fa0204036807d07f2009c182802b0a8627bc50c8a51033a0bfc4a0407d93fa24cc5298a35093e12b427886610b960c141f683f107d611142278831129a2bdc4f78a190596235c46f84dd091211945288209033a20d41b5406d89be2952018c4df09c2137452a86fb11d606943c487830f16117c528806d07f2246c0138305006219a403e86fb146a24cc4fe899b0b2a267450a8a1110c501f6066807d0bce060c21f846108ca06444988af880db294c33085cb060a0fb41f883eb146a13c40d287890f061e2c22f854d0bce022c2308465048e0c84036814895f728d44754af9924a279a2a6c93313fa266c4a684448a8714a40d2878314a210fc0ef82470496150c55c82c88a87147c1f3854d0a8602145334af7946a1e243c5845f0392266a579c45f01852b1e18683f914a60a04563830884ef0344294845682eb05d413b4aef881219da575ca55124a175c2fe4aa3895212ac5514a9395260f9a3e8c3f90cc11ec63d887d0818f031c2f447a781a214a422646f5924a211a320c63b124a1edc2e840c382fe19042ed80c30de9022e2f3808b0123113404885e68503294c1f987a684e32b443f188cb04e2198c56982809123167c348889095cf102c6624ae589320644437479594a2037c528820b08821e540ff4ae399ce32c43244ae193461bc44c847938aba1e4a56dc6af146d2b5e2ee81070ddd2b562ee89b90e851946328824c937b03ac39f40638eba147a026c08300c6060a014c04d005226f206cca5101ce1daa05fc0d9017e17a2468c54f0aba234452e4ad39b2a27246cb459f9dc6157c772421b99aa167a10cc21b0432060a3edc1a30fb5030e06b80c314a628f4265830895a3327c0d28ca091f3)))) (q (q (ReplayFast.packedGroup 6 0xf9c3b2807b078a26fc23d879501ca00140c5c77f030505a64f9838081ef07541958de90b4a1b7a04ac0db00b9013639a8a350fde01344c1893d09be295437287e2809b1fbc39a8a3509be295402688a9114e1ed4475404d8e6a28d44038a51032e137c52a87ef00562964256849f07f227ec04c858d0cfe23ac04a878b10b61ed2015ca590e6a12a424f84af005624cc4c18a5b08aa137c2328a550dca07d40c5804d033e028c175404d80fa0132015c02b033e068425480a305d500ae07b86e700561fbc3fe8735095212bc25584f1047202640da80a101461ddc0b485dd15aa0c6c383870b106e03ac515807d05d505a6254849f095a12bc255887f14a903de254849f095a12bc255885080fb03242f4402b94b2027c39a802b14c21fb452c807d0e6a00ac4548a610fda296422f818d095212b43b289be80fb1b94473818d095212b43b289be809b028c175402b8fda177439a86e709e200ac0d281970faa294440884e310be2b543ad88370c96117c0bf81f500f900ae07b87350fda2964255804d01321ddc5178a311312177437384a9093e12b427884df09c2063c0b480090dce1fb4529873514b2013404c877712e61c944c486e5163a127c25689fd0f0206143cf85ad0c0205fc0c6802a82d3296c22a8a9f03b6204456a87970dde24841c0836913e61faa07bc04d0e6a273400487ed14b202643bb86e712e61c944c486e5163a12a424f84ad09e2294c27081b70dce1c943728781030a20cc2d6879f01ee1c8c4ad89fb02d20fb409341b794b611540ed881106be1afc0c2807d907620b2026c07d0e6a1fb452c84a9093e12b40db86e5009a24cc0fa8a5b08aa180442781da809b06dc03e8a590952127c278834d1346296c026844d019226fc4d18aab14b506de00487350fda2964255807d01321f743bb881b0bba1b9c254849f095a13c44c1897709c2063c0db8a5b08aa2a7c0ed859f0b7a204450b8a1313f21e5c53488631242254a0dbc5dd13fa1e0423081b710460612230c7570a9e108a03eca5901321ddc40d87350fda2964254849f095a118426e84d314a61f743bb87350fda2964254849f095a216c42e835f14a2157403e885d10b625dc4c1873514b20024373849f095a27f43c08185106616b43ff80f713f6256c1f6882a80fb296c22a848b08ca01f2230c6e5012a24cc49e8a5b08aa0d7c0ed40958dce13c42ee84e1031e12a424f84ad09560d344d1899f134a296c22a8a9f03b62c2c40886d10a361bbc4f9809483b71194245846109ba134c528807d83b61dfc127807c905705a442b4823906614144b68921125225744b18a688f5736ac3d58dac903712a424f84ad095e12ac43f47ff92ee216c42e80f70e451fb6254849f095a12bc255887f14a91f8e1b888ea8fbb1724340858c8b5b19842d689fa8fab127c25484ad095e12ac42847b58f121ed23e8c7a702fd1dce3c187728f6b0dc43d3c1890a15076e528876b041e294c528876b041229340ed472b90c61632099c6e7093e12b427884df14aa1d342ee874507be04cc39547818dce268c531445588aa296a03dca510e9a1b9c27885dd1536292c3a2823901d608ec1208203041e01ea3adc097149d0af61ae82bc8e6b29740d18a5914ba12a4255835d0a9e144a128c251047608e2399c47b0b19176e3c085da8e5727ec39547258ea217243924009801229622d7cc750b5d19961e28a55037e1774408839b09c6184422f885481df03bc332469b9b2e29545298d810b5220aa0a5c14b108d186637b86c1126d176e30c80448b5f0b2c34d4525858a181c22741f38bb60712079c8310e6500ee2c08890801314940048a5b01e600ec0f980a314c227f425484af095613c426f8a550bba1cd45308a35045e1bec40587570b5e0ab239ac35d104600ac0cf847904ba03ac0da830e8a4b12a424f84ad095e12ac42841f380760d7452e40bd817a295201dc4a903e600ec051819f05d507ce079800914b612ac25481f3126627f429287350eb516be2d7873e8a4b12b425485250eca1d8a292c4af095a12a426f8a5509c213c429288110eca0284051817d08f21774075831a8a4b29443ad855f0012296c25584af095a12a40f989fd09ba134c079849f0df61bf437b823d11ce208c28f85250a4201ea3b1c0a30fe91d6e25584af0952137c52a84e109e2177405080a30eb6028c05085dd10161cfc075847905d51d6e12e81b50e7e03ac23c82ea83e729742a781f28e6b262c37e86f711ce27ba38fc197117d115e0cd85b508ad1b161e98183079b37f41e68dfe834f069c23c469b84ee16e234bcd9714aa362c6cf88928d1f214c2e84663816a174232fcdfd1bfe0f4c4b581248c9718044274635906611ea213ca5f12e903ce25480f30142028c17584df14aa13842ee81a5095212bc25584f104ba03140da85e901d60c6a151c1550545050e3ad8763030904c60a1895681f3295407c8131015103ce0048a5b01e6137c2788b0d12661e2452a878b08be109a318c0c505fd188e41888568ac7158c2a885948bff02e405b847b0cf62bb4429421999b6086466e45ef88f623942e785e795ea19ea07cca55124a177433880f9017b117c05e40f3834a12a425684af095603ca2d7c0eb08f303142f440f394ba03cc06285e908f20d740f9447786ba07ca079c0a314ba26fc164851308ee) (q (ReplayFast.packedGroup 6 0x16a4385470185c61c0213ac27504c103d652a87c30ba603d24a4c19d135d1f5e32887d7049902d605980b4850b381c142494584aa221a4a0c0bd050918c65198da2811b10e4046410b821618c249bc52d06960de207ac0f50e890e3e25389fd138d024e0d1838e810f021c0494257894e27f412b426d84da09fa06ec0dd0e85154e4df8a58828736045298555011636ac6d681430cb5019e2a98066871f0d2c1c749318c021112074c0e90309109e05a8426925f26ec22647ed81d21fb246fc5a315be237a079c93501e524ae0698632923b36e411a476d87da1db21b3c367137d232e1ae88ca92030b2416648df86a60e3a337ce711d063a74339819b04da19bc13f46db90b6117c43b86da91af2b2c2be4321849e0c82465c54f0a251f162aa808b1532196c3e28aca8d171774408868a8cdf02443378e971d320df4464ce650dd11c1e6588cb90c861c1a45fcdf71c150cf6658837715962b9c1404337950a0cf419b463f80d60daa2edc63f0bb50d961b28c889087042406246db8d8229b22b4ce8f12de3a42195c27d0ad23a1c1be8e9b0db60caa380c36710850046008800d0e0106ce00a8011036522ce04e80af14911dce3f78772909302bc3c28a868d43026452c41158842067c08a427b8d4209ea0fbc1f704f51a8e35086a2891307dc3514275818609d2136c0c304d900de01b8488907700dc6f14235806e3782037c23500dd023e047806e84d333fc134406d992a01b23f1ca350fc5078e51a81e2904720ec52e46a794ea1a9a062c199018903ce44f80f28eb7026c3ad46f58dea295239ac19d159918a620e8734812f025c31443b9878215741a3840100ca0ad41dc4605813a18123fcc25514950d261a48a568ee3069448045c78ff2171a0edc4cf03b518663b886188edb2a4c52c46a58dc21a9232ac41f109110c6218876c88ab208c22a40bd817a23222b6c6550ad9166e528861b0b352266294825691272024320489192362742140c2810ad9222e6d18db88113016404445c79236171a020c1fb0082080a444cce50ca1208e41189d4866f0cdc21f45ef9016013205ac0b50bdd139648c8a68849b13941264887847e2aea436c3d511ed217e6ef881b0cd921566fb881b1bb917e630985f88bcf11ec2f3848c901f14a440741338daa04ca429c2770c85070e6e981c28cab0f242058654909f11ec4a2483b94ea27aa22bce9b1d2e19cc3378456906b04f423d482d8c2e0eaa415c5010e7d022e6db808a90471f5c67240938126299a249c55d056a100424982e30b3908c615b8230903729bc6e946658c2a199214bc2b5052d1ffe14c81a081532044054439b90220e6a312c625076e21b41e2836c8fdb173c33d47db8bae2952252ca5d06ba12923ebc5a7198d1e563ca856c8fab29740d7857f0949070e0e183da8f7b09f474347b5813e296219dcdab113236b20a1c895067615b40a1879589861952330cd8114a629546cb85a9005515ae6d58dad153215aa077c0ef0cc1159604589c90ac91cd62bf8a9e8e17367c2aa470788aa102c67240a98d8202a223bca5d083a1f6c52e42a394ba153c23b416782ce0a8a372c93d06be192c0fa425394a2094c190468f99fa09a22ffc0a3043e17fa24cce8f09323a42204c68f08f610220edc57107e2076a34dca790f291a5e649806c8c1f264c58c898e8bff02844df85f591b21d922dac18d08bd16b60848ab88b3b087c3de44798fea11e22c6ca5d126628e216ac2d50b19166632f8922818b03144864493856a087c42187bc86cb124c645406786ca019a103c065040d16361568a0902f915566da808a866f0cdc542454394b20d742cc8a5885bf0b7c52c41fd956207f20b4ce0b0d9e288c0b4453184ee32ea271c1970b39130e13b8648893f37f46ff83d3093d12de30885fe895b19bc048c5b5012112ae47689968953362c6cf449f922e24ba245c607122e113a239c34712b111964de81fe88c336d40458ddc830f1a5c04541439912322c0c381910285115665d8cc51376333c571444d99f20932206c3b7008625221a6cbdd17e223341e4432b8ce622420d0c1a114a50c3e0cb8531041e1672175c2af0be90a5e021829883b7092c26141d5865e0c2a0dbc69b011506861868a7d0615062e14b856c82d31b544be81338fae1552066ce8f15ca3a4205ecddf1be229ac25b8e06811b03340be407d881a09c42a1807b8b5235fa026ca55017a17744928a888057196c2a140098c7a1cd4004893f093e12b44c184df14aa1b9447381f5095224cc22a8a5b127a00ac52c8af1009a29440cb81da809b0d7c427400989c21b9c26f8a550056296452984ad093e0fe44fd891b12321cd425484af09e217740c780090dce17740c781a50346065c528881109c62b543cb875b06d2239c26687eb146205a2004c099001200ac32c87fd09c21b9c26f8a550bba013452c8735095212bc2558a3b047206d405080a3061e2b5433d82eb01d61c1c385818d00fa28ac44288370c1e142a004c58d0cfe0024408830f15aa03ac41b807b00fa14ac4df407b94aa296c4d189fd10450026256802b08e6127c1fc89fb095e296425580990b1a138426f8a550bba1374186808d004e12a4528855d00f629442ae84ad093e002401583f913f612bc52c80990b1a138401384a902660d6c23d8005137e0304072818a80f7) (ReplayFast.packedGroup 6 0x8ac1f3840114aa26e209bc8a7087a22a449980790d3e275c35b88250c1628c412d89a3132a14f44ff87a313ba17141c4813708f620cc4ad816b130903f612a833480f3229c454843d04b6268c4998a5914c20b7c03c89d714ea146407080d714aa294c20086a080f32b3c52c80790b0e1adc4ff8a5301fa298416f88a914b208ac45a83e71332100452a845f031a0a1c4df40fd8c7a1fdc03c860b0fba1adc41288a71152096c4d1893313fe1e8c4ee877701ae0e2409b81851066256c0b9895d154d01e631e843d12660b7c5308a591346229c454825b0a322954200895901fa01e452886b713fe0fcc4128791099a0fe43d185c90f6218a44a843f394c22964200895907e6294a07eca5907f2229c454825b12661adc202838901fa035c52983f30f4501e652c82df14c2228421e88a71152096c07589a31266146452a8401132e13c44ff855d056a010c4a5847f004a2b6403c849b14111a864ac83f307f21e8a21ec6b714a627fc21e8a59114e29844548a790d42296416d809b031218e42e287a304560f9c200850b14a929e6473818d148a17fc4df829d05222662463c783118d293e4998a4e94db26e454a41ed8826000c0f649bb94b61adc4d1895104b626ea535c34b04d51ce652e88a70e71293e4ff89aa933f0b6c4cf40c782fa1094063495194b61adc4d1815e8fcb1f943ef89aa9073129c4fe883906a6295a44ac1b51022080a447c06b0c3607fa155c2ab030517362e681c483fb07f40fd433194a617f444781c506622542030c06114b51f162aa87c5112a36aa503cddd140d1c8e1ed83c31c0d0226032808881e7216c07946eb8dd61c8a2cec55d0b39141e45485068aef15dc527495594a60b6c4aa46698cd2172a527c403037117ee15a8702843b17ec10e4a1f94a2007400b819709ad0ebe15a83ae9133226452e49d18be60a74182493994ae02c405b82c5114217da037c06f1912023c0eb8c61155a322a3ebc55f143d017602e8a54849b1f5c12645f5843e17d243ac19d1271115621689d080ff01fc529427984f211521c6c279071914962928a568db721d436d44f78ef213da514c7ef145128265048a5a85530aa452a4a4d8c7614fa46fc8df14b9024e0498a5c9197232c52e4a4b937e29620d9c00d03650f6652e83d90a2526ae52e85bf162e09aa3fdc2cf135506063fd81808e0310cc38045db9146176a0f6c1ed1bf929260d7823c938b271452a43af8aba0eba286c6e70a190ef652b8295077a28fa012c325004a0c72228c24108a1114e14e828f08a6295a371c7ef0dc501560dd8a3e80a701540294a3d8cfe27722c5c58b14b920d652d893b0d5a17840af8834947328e452a49f793ee2ad251dc6b303c928e614b82b506491e363c68a5c85c329541708a7f0649040633f81010cf10a9614482a4921301ac1b644f7946a242201dce971d9e00ea243c36d0c2613da241c4871552120a514c7fd0e3d274637f8551129107b66ff83d303d90c3652a883d0bda2254186464588f6061430986788947175432284a292a3172c183407f94ae0a544a8807f147d251e08d8583148a21422fdc2e714a915d63fb89468a6715d42fd43d78836160c17389d0870f295c29983d7070d287642e8aea934b269452e428785660a1a50bc93315c11b8e3718a629427296c35b89ff02bd08161028a50934b269458d88d294131adc4ff85e084ef3b3c13b49ab85620a1a10eca55080208720b2ca3511d5054e0a981650bd90c4e4d583130bb1281e6fb86cd0d9e1b5436e8275010a19cc74d8e8712fa288c1e18e0a88d7065c11f846a93f3027c52c49f38d2e16e223eca8d08f91bfe2bd8a58854f0a24153451d8dd21bfa1c6c45508990ce670483da866f082c106833706720d040c140618d6e28da024c04900c1016652e854f0eba1472025c05900960e32409ccb911f2335440949ef8bbe177410e40ff830610fc07f404388020ad4021443b85a2294a03cc40d087601e4550445584ce1a5463f86971976091c22a824c93d7130452949e7934626424c2c17310c51f5e1bb87d68503331c14048f7924a184c47b495594a60fb44aa458b8f0616f2231c58b13090cae6588a51198e102c23142779cf60caa126c2670d2a31fc34b863304ee1c1c6588377049a2b9c32849d58982220a4e8c4bb110523262c0853511923a624e6c113098212ca39cca5d13fa1ce202ec0db0552017219aca5101ce0cd229fc80b0a7d1ce639c826a934f29741358595034a1582228c53908a11e361b8826a879f0d6c1e742a986520aa20c0c9a7112105c60c081708c1318243c642a985520c92292c8210a4a22da4e3c919070126f61fa83c507cd26ee07885e08fcf1fbc3f349a594ba1e0c514499f8236160c259431f80660c7a4ccca5b0887268c4998442892b125c24a8a669327281c52e432783060a6401983268a6b39ec1be8534930b06a453449838a9e2a924b0c9611d1d25d62e2834e92df153c43e496b94a2154407381fa920f29442a889068493202412440118a9e004202ec05d00660cbc4cc496399ca09a22fac5f502f91ece3d9840e92a7099c4a946ed9b7200da22bc6ed08ad255e5ee8bf1069a233419ecacb0b4e0cf22a3c4630a8d254e31b8696887b160c52c43cf85c60baa1b2c43d079e0d924a6ca59119610d44df47c3907e1bd2385ca551b2e))) (q (ReplayFast.packedGroup 6 0x28d449985890f1200a2029c6fb101602ec05b89b901d2214420c84c10dc5014601f8a5914ba15440028237045e08a4051809f00661efc07289250c7e07ea027ca5d0aa20f6201fca59000a0c5c52d8237046608bc0518051062e296c0298a5514a6027c051831714b6001411b822f108626fc000803f009e295c4508933146a295c4fe89930f1a23bc47a84a280a7268c371405180661fbc0628780809f0a7c4d4403f94b624cc41c8701053a05044d1403392022972014c6a90d761792002c005013e2962002c04f14ba28d418b8a5b14b200145228a16800b294c3238229045e0c5c52d843707421164027803300a200a452c80050146297451a845d1cca08dc111803f0f1214fa01fcd81086e01446ea8a5705be29641fc8e1519622f741338695011e32f45f888cd037a27cc4098ecf14ba39ec03987d90fbe1f4c3c1878b14a2331c22f89b514aa365c13485a900a628046d18db9046a37d452a85a903d22f741338695011e32f434e8bf1119a06f44f988130d46365c36183dd04d228046d18db9046a1b343678ea3086e268c1ce873d0f721a0433f8657065e04cc4be8a231c1637f46ff8413120a1acc01f407394ba28d44d58a9d00b6163c22f8a6f14a900fe41b872c8067291452c400594b229140278a5d086e28d401f84a713561e243c5807308be295416f8a530f0629443e987d914b211641d0831714b608cc11782290c8e088c07384ef00a2295c0148a830a720fb40f0820d04160a6402383c507c2101c1fe8a850066294c002807700fe079c26385df0f021232019c43f006605c2039c04f14ba10dc51a803f094e26ac3c487d90fca116418b8a5b0c8e01cc5228a5880e726444c789a1133a1cf43dc86830d0a0c542ca83230b8a071201fc31714b600fc21b804f14ba28d452c8a4515c100fe52c804f08b210dc18b8a5b045e08a43238a45007e014616f8a5d146a22844fe89a50eae264c3f289a714a21f643c4878b0abe284450a820d01ce082c22f81fb14a601ac3728047078a0db433b873d0d0612aa023ca55053213bc039403f85be29640278a5d146a11641d0831714b608dc117822314ae00a402381df00a20f144928a5509de294c26a8357134a2944105803f00e5014616f8051045e088c1d0802903b2016c0ef80471baa295c73d8a59148a3a8c16f80a31c2a32c422e8bdd04ce1a540478cbd17e223340de89f31026013c52e8a351d9e07a434e83171cca296c11b82290c8e26945288cc7041626d4134827b010e1f643e987890f161edc18c80ef08be22dc6c08a55014e294c50083dd07da00fc2e587ad00a60c2c11a8df506e61b346fe8168810f013c52e8a350c8e14fa039c31f055501460278a5d00a229443b9405194ae296452983ed009e29741178223074200a40ec805b03be291451a845d086e0c5c52d820b00a2164452a803f06160d3a028ca59009e297422e8073137e06344ba8322809f296405180a10eb9012e30384288053296405180a10eba296402889bf00e60004050802314ae028c14f8459074210dc18b8237045e08a43238223148a1fbc52e8a5901aa295c52d802914ba28d42c8402994aa099452983ed13ea012c52e8a3501aa129c0e587e5134e26ac46388ad06e2294432880cb0051012e025804f13461bc41ce81e50e6d013e52980cb0ffd00a651f8a5714a6068414c8029007e0cb402783870a7205d4043465193461714375445d8132296222cca53062e296c3238a59013e08dc5228779045208bc73283a1014602843ae809917ba1164455845d01360f2a22ec8a114ae29bc2f74459996207a463a806f197a1a74133869518fe27cc40988cd17e216bc383826904f628d437d8ecf1d46202c05a8e1514b239ec21b89a514a2331c20586490ca228cc3e287890f1617bc2c4843b1b2e368c35c88b1006e294c6c08d890e1620ec42a86cd0d9e0cbc099897d1446382c2d28a571baa281a197ce8f019a116422e832f08020c923e2ca35134a294437d880b0b7a1d5c2af8a570f8a24942ee836b137220aa3e2ca5314de2952053ca551b2e029c36147ad94aa365c053888a8ef3297421a8433137e2962372c685123e19da1d0c3a10ef2297421a8433137e2962350c5d915fa178a20fc6b70e590e8618b8a59074202840518a5b0eba0ca21d0ca590142028c51a875d14b90ca65278a5c807f0ca4197803e80a710041f3821f13c60e840294317862e107c21089bf14b11a7e02989be87cb133452b40758de21f9a011c075004605f218bc3e514a60c5c119822f14b2028446c877305de29421f2ca59062e08dc11783e5113117e625c887e8b1f22b43d6434f8b960d3a23fc29b0b1d10f625c8009096510a633f88ff0bf10c5e18b862914b110162af8a190c3d0c5e52c8a5d0ee629443f7864702ca1e243c580a3046608bc17789bf0002142c52a831714a50fce52e8a3511421b94469404594ba228451a83710f1a07d430b8044862f028c10f8173137d0bbe064890c81d32a6c07442eb9b3e09262aa87c51b59049e4928248823b0474093890f03090ab626f842d0b2d0a1e214817d055a05ce14882ea82d7153c17741118bba044209bc0d501a20c5a03cca590132229c4548a5914a601e416e82d105ae2954285818d137d01e652c80a514b2229c21e88a9126601e434f858714c2096c4d18995026e) (q (ReplayFast.packedGroup 6 0x79e47f88f683c7134c26e8a66808b16bc3244023845e08dc01181e3146a01120f1c023045e08dc51a88cb14b1011652e8015086a078a011c0450045005600a800f14ba10cc15c41e3937e29620efc54f1471008e11782370046077c4658a5883bf008c18b8a5b0c8e29644df89330df6077c528880683bf17ec53d4045800a0c5c52d8029046608bc1148237004629641e783c505c60d6c1f3804511a22932022c8cb12660ad41e2804514a60c0443f808083b32b6c52d41cb848a15cc267852283931ae435e8ad31b45069e1338632831729542ee88110cfa1bba0b8cc7f0d2d05563508a5a829f15ec15e40fb8f4a1192077c3b7076218941e2806914a103a6127825914cd032e0d287830471029e3a187990e89021e52e8a350b150046277801080ff0b4c2fc40758ea217c2039ccd319d1017e012840c80a7257c4b28a6880a31d340f2403980a22962010ca55056a153c01c802080a329740d18a9711bd008e52c802308de001401483c508da00e456e84f1086e0c5c52d80a30eba29740404023886e008c52c8a45062e296c05080a30eba297451a85908047014452c4021886a1d7401180210639014602880a301421d7452e877280a3295415a8029078a08bc1148a510aba01cc032843b064a110414c8a52805300a411b822f01de00a452e8a59014602843ae404f809e296a014c64700522344065402994b200a402f8a54805328d418b8a5b12661bec0b88a59013e191c405822f04520dac2ee89b900d619d44008029014e2bdc03a402986de021c52c831714b624cc4dc86fb146a294c16d809f0c8e202c2ee86750d0a041c400836b00d605c40288237046608bc1148a4500a617440a7815502a201fc4fe89f114ae23b4014899b031a261c42e882680ff021c52c8a35062e296c499807f0bb2017c4bb89c4810f05c452c809f1016014418b8a5b045e08a432386fb126628d4043878f06d617744dc851910ba01ac33a8801020e294c4ce83710fc6196432980a706de03a44fb81e301f605fc0c6813f137e174427984330051029e342855f0b6207ec52880eb01ce05d2043ca5914aa001404f80a1014608bc1148647010e0c5c52d893314b2027c05080a3000a08dc11782290c8e017c2a780a714a505c652c809f0142028c002822f0452191c00089bf02e2032a0bac9b9143505c63c1898700d60dac043416987fe0eec1da4165887224da099c4010551049e658840b0315020e058808281df232c52c40af8bbe0b7c15a840109de21dc18e405180a203bc02880af086a10cc4df8a58815f02bc04f8a58815f02bc51a86fb00a210dc18b8a5b045e08a4323880b024e26e446785dd06d6146442d885d100219d403589a1133a0dc434281330abe2a8428d89f6826703a41b48a51066a140450d41278c8e08a4117800514b202840518087019503be52e8435086626fc52c40e98a3627dc2df40a7946a029c537855f07c9032e0b287ee810f295421d878311a2021a057c051148a2962039c005045201ca041c0b30cc502064d1839c80e71b4c34f405f800a01cc11782290c8e028c05080a680a3001418b8a5b046e08bc114864700a201cc52c80a30142232c4998a350106295c1c7807f014d011620b894b09e226e402f8325004a0204206804509ad029e51a843b100e021e200880b14a2287c220808700d601a41b585df148e0c42043c9871215020e11b8a6f14a501fe4688aa080ef153c4d64073813e2962028ca55046e08bc423885b10ba296446583ca809f03542d98b1b0bc501161a3835d06c2295c52e8a350b1900fe04183268053028405189bf051e17d2002c03f14a2001411b8233045e08a4027802914ba0b342a889070c3e072c4868a81149500a60398647045208bc11b831714b60014014803f14b2011403b805114a901de014807300ee1f64320883d0f121e2c22f892514b20c5c52d803f000a08dc11782290c8e0114028884680ef01cc492831714b624cc51a803f009e08bc114807f00ee01ac1b5407f915622b40e48a3510161f9a03bca5101ce25ac0fd855f0b7901ce04f8a58809f08bc11b8005007e29443238229062e296c0148a59013e01140278073062e296c3238a59013e00fc1178237000a08a40148051008901ce2f7809b015e0f2a028ca6f14a5011640580b514a2295c1d98517058a297c42b86410bce0614529883114aa177c2ea81910802012c1688311008a084414c855101be080a01fca590c8e08bc1198237062e296c002802900a201dc051809f010e029c4048a57014200fc053880914ae176c2008073094e095c4fe8517080a297430f859b00fe0b242f481a70df61cbc3f7862a80e7219c0398a57031a02d40624073859220341f383f9084d00fe52a803f00e6175c0c68a5f07e60b2412b40c58baa0b14311817e814f202452b85e7071e297a043c07714ae08dc002822f1142232a03fc0eb03f2166a03bc07700a2191c3f788ea80ef08bc11b8005146a168c52c40738052027c449405194b208bc11b80050f06232a01fc61b14ae049c20485d7106623ec15d838f10ad00a61178237000a00a4528861b1012296401f860d0f06232a01fc22f046e00140148a5914a228644654029807e014452c8005062e296c11b82330c8e027c49285dd10160dac3dc861714a600a416f82db1266233a014c6fb00a6) (ReplayFast.packedGroup 6 0x150e52c89bd020d14fe6f4853e87e329641f8857107cd14fe39383ff1be914e66f486cb0d8e37d41e18dd3094d0ffe1d883ff076914ce60386931809149e4b0841714d1148e37d89b90c1d147e1ae83610ead131e2bf84c686af0d5c535451d86ba0d84368434f9b16367c1a7451b8aaa13cc066428794aa13bc14342118f22209200fccdd0422336a00ec01f003a1042059c0b10166104a28bc0b90176104a279c01700321042276cd81094d02f605e83da89d33a3c7488961116e259c344410589c210b4082831c865f0cbc52a44c7883a131a08fc11f0b6d137616d848289a7214c2294459998e116452844c786a6149c21544af8aaa0ed2255c2d70ecd129e6c4823488b314c422c408b8afa022a017c02f0cd105ae2ae816a8947153c20e861c85471d741514235874208d2241ca59068e1db2161c2c3096511be0118cf08233295c08c860888db36042dc827088cf229c4fe88d4845f31d411782cb07e511961178c7517e22f7446682cb07e511765288cc708161e520f6c1ed1cdd1166667845388162afa226cdfd1bfe0f4c0158917145911161a78a5286af0d5c52c40dd81ba32c4409440980d6102221dc11b10a110e61fc83ed088910a642b85b70309109e3b78a5c882f3a3c4b38e90863b130418e40bd9bd202f2209c56b14a616a452a441189da294a206c6ed07fe00da202ca55080213bc10b816300b908d648e823507ff2b4c6cf43fd94ae22a449843f789be106c52c85fb137e14ac52943f38a6216e21f7c7631205099e133869700da29cc0d343e5959616e4261404f853a013a1f0c853157e0e3c1dbc40b076d07b61ed81ed1c0d0f665f888cd05950f2e261817b06310f060818944826729541688132856310bc158887a8473137c24141b1836208e21dec37711f10ede66284c284b72944663840b199e258a069c0d30d2e01b4539892a845f096c0b8422998c216e44a941f78a6216e20f4c1e9045101c619e83770d3a23e40fb4059801e0a741178071088a129c02c41bd84b606f211acdbb04690ed66dd883a806f36ec01b43b19b7220ea0e4ca3303910e865198da4873b28040e4426999ce09a21c7cce7089901be0378cbc870f01bc65f400b80de002a047c08f19790dde0478cbe867b023c005431f8ace190a18cc5670c910bbe2b38cba84cf099c31b42cf84ce1a52069c0d30c6d0abe05b82ae85570aac52a42bd802a253452e405b8026016a13cc9c30579047608e8a56849b09e412642578dc2095a0a7c14f14b906660cc82ee82e70b3c0b9408192660202055c0ab0e710c0620e887485fb2adc52e42e791520c7a056c1b500d602b433d41cb87ee072a157c8370d621cb2156c58714b10a1e52a82d1042d08a634e82288503035451b41f78d1e07da114c22903ed025e42e809684b7034c34a41df946a24cc2c840978bae025a0e2ca51198e102c039416b81ce29c206eca51198a169c039405b8eba1d92010cb150042294c52c862902d5008645488a711ce016c52c88a100421c744ef870513b2229c45488e714c21fbc06e899105be146452a80a10802265c2788a5303121d7452a898303bd016e02d8a5914a60b440e28a5480b7239c37988e71152229c12d8a590afe062401089df13b22c5453084010a86256431e87dd01420fe42e2877706321e8c02d88b9047e068c4078a5b12da21bc156875d0b2e268c316425b94aa07160c4850a81bb1c74386871b0e0a1ff452c857f0312043c4f581a3120606d405280a10872037416f82e70fb6071206ec1890966142c2788a55133613a406e402194b22c54010862914a62964050818d14b61ab4051875d0bfe0a744cc416b8142063452d86ad01461d742ff829d133100860108a551152229c47381890a1502361bb82808043294c52c80990c7a298452c857f03460084294816a804322a445389e114b229844ef857f01460284168840112b20fe43bb8b1514b6096c01088a71152096c4ef8b1515d21714473818d050e296c4d186ad0bc228ac0784021934600843568835133222e4333402194b6298445388a9114227644ef8a5908020b44051825b1346142c046899709e2153c01089831471023652c8a550802298452982d107ce028c05082fd14aa0484091808d055e0bdc257832485fb29645308a550802294c16880a1014610e41f3887f060229545298a6114b2100416883e70142028c21c800909660bf415a8324849336546cf8a5504920d3c6bf4281867a0a02089c4c50a9a3a62063c113018d0dce28e809086e3295c1a383bc837315640dc436b86ba05aa1a7c70b0aca1552044c20d078202221a5c6ff085a147a045c55501162b4c32d433589d606e2197c4ef042d05e61588178863f1e1c325405794ae015c208424b8a72092c1f78532863b0b6c2bd84b286230f144ac430b8b861732171c0eb085a25ba15ec1ad157205f203bc1a300ed0aee513887c85732a5457f89e4855309b42c2827484cb13c42ef8881042d095e360830284231eec1088a5080ef0d2c03b41e593460792122c3ed14b101ee6cb8a5503921b0c03d8a00847329442a88466842f29542008216846724f4119423788be1f0a119c1f5127e1e9a117c29108a6296a0b8cc750b7205c2114c8130d1d00f601e84f4827b051409e874484471a144908678841729440cb8211040507e60ab8119106d))))) (q (q (q (ReplayFast.packedGroup 6 0x253c3cb8709106e27dc0af40ef821e296416d84c11266295c52a82b30bba0fb407c834707ce0c44201813f14a2065c443823d036a03ba18fc36509a616e209fc63d14aa26e440881e310b60eec37340f994aa26e42ee83ed0d16249452888870c7a06d402680f9031a1bdc09f89bf0bce0a3c18642b3813e2962094c129151505964d186e7132d04065298a5714b20fb470a8dd517ba0b3c658808f02e233c40f488130d1e15cc1ee80491b2a295465c8c7518c216e40d383e10c62040475189b91266268c3738d810a1a265c6c482df10b60ab40b28bf1119a02341a78ddd0566294c0b2810114aa26e402489a30dce24cc4cb82ad0a1a0b7c52b8a5907da1a2c1a383e7014a0ea41cb8349137e063402681b515650ace6f4853f0a720f0c1a38df114460a2c49183e703c62944663840b05e219ac36f8e71051a16420f1ca55137219941cd416594aa04044dc804913461b9c4998997055a143416f8a530906295a080ca59196201245298dd517ba0b3c0478171102633c43478cb918ea31840d385b907c2078c2058a5707da0b6c1598d9517e22334046834f1bba028c050863d1b1629542ee85830c6238540f4857307ba26e43738d8102ca04044c48a550092294c0f18a5714b20fb416d82b30c7a160c345831f036a0d1c1f383a9072e0e9c1a481fd01ca26fa0b2cde90a7e14e41e183471be2288c1458923062205941958811198e0bc433586df1ce20a340508e7b05b23a0c4df81230b4602ac732432b919a2fc420585b918c233c46588c7517ba0db408388e5063604d420988b70f3a0cac13e8cc70dbe39c414684c51d3615da18fca55124a0dbc3738933137217744a7879701f227dc22a89aa8203294c52b81e302020122178cd8104e1040652c80a10c7a29541f682db056617740cb858313721b9c08086e714aa26e4050863d131a177449286f50fe20adc41e883f148a0c7c24389bf024606d40c6890302fe1ff4416878108f504061a3831107ce211c2f5840307f60adc0a883bb036a116c37389a30ffa08ec3c0872508f606141d5810100d619a41788a0b08e20d0c4c0445b9206048c258831e87772b5c52a42b3813e29620f1ca5914a60b6c52b83ed00922954528884903c6294c52b8a590b0613720f1c5dd10220d1c31e83110ce226e430a86e708be062a0ccce7b0db103be1a3863d0332043c2c1810b148a15744d989bf056603bc1df83bb08b6078c25945a39d3a39ec22a86d9055e168a22bc28d0dbe115a2c8ce7b0b2115de0368e970aed0a7e73d8a230f7a3a6c6f485390a8e0a2c73886d50b5d01260248a9714b1012652d831714b629643148a5314b201246c08ea31baa2f741678cb1011e05c44098cf10d1e32e42dc8c75013e2fc446682cb07c213b470a81e90ae60f747338a570bb629545298a5900923a8c6ea8bdd196205c46788cb90b7231d404f8bf1119a0b2c1f08e151b2a1efc22e834f1bba0a7a2edcde90a720f0c3f08273144612aa14fcdd5059e32c4047817110261a3c65c85b918ea0b2c1f084ed14b6295c0f4857307ba399c1be8e7b0b85012652b83ed0146028452d829b0a7612e416d842507d2032414f80488bb3040451e435586a60c0202bca5706aa015a2e8ce15097d173636489230d9e09822e1c3c302f50d966628ccf14a22afc1b283e082e30b3c0b845799baa295c2b98578870f0e1c47c403b9d3639bc741803a8af313b41ee8564867b3a0c13a8e9d067900ee13f803a8acb37a41e18564895739ec52d8e6706fa12aa0dcc4070af206e22dfc6310ad516ce7378e9b0b5f14d42d1c06d0aef160402c82a88a9b1b242aa86cf0aed0d861b0821f102a1532119c2e704650c8e52a832311d228722bbc6d51bba01bc45f857686df28541b7459b9b1214e429f84be88870a7414d8a5b0d6e27fc22145658d8e15922bbc275144615da2cac3990465164636c866e822739bc005c1130015162e1e98a2c8b0f3a8c339458594b624d434c41dd83ba0ffa2b5c1dd081907b673d8e9b1d3a3a3c74888211d06126c0f645658d9e15aa0dec06f0ac905ee36488bf097d034e069817b037911e636c847884c339bc13e8261105e0f6e03783da8aef1e842ad456b8fc215aa2b9cd81073915c60618df10d9e02442b5c6d51446159e03787a10acb09d42adce9b067915663f084bf8d9e288c255c6d50f4211e60378e9b07b709b419ec67300b10abe3748e9884fb09f436b428d84fa3a2213fc97d0dad09864be8e8883af37dc70640c39bea1b2a048cdf51c19021619e869c80df3b3c36e406d9d9e1a4202ccecf0109002e146806f03ae31fc0d3806d1972086c3478ac1123a37d47058a2312fa3a1c6678abf1b12367c2aa8ddd1be2381c1ed8e6f1d063a742c0809100161a74351839d07ba1b1c36786d9033601640618efa80b3098413f858714b1004e0098058801b003423c40bb81760aba131c55b04c511fe23f8a568947027c52c43638946297202dc36300b501fe20d807e848f0bbc123431f86a212aa0fec1fd14a106c60d88a5084970bbc18f4199897e092a055c4210331027604e80aa85df099c17744e98836138427441bd837a1a5a1c8c3dd0d9105e621981788717296416d83ed062200a2149ca5705261d7c1c8838a89d312e44cf426384c615da109c961082e084c274454d81c6071a26ec4dd14b1) (q (ReplayFast.packedGroup 6 0x43c12e85dd0142028c0da84250e7e10f40758291018d006e0e08a59003623346788cb117ba05c465c8c750b720f84165809f17e1006e0298dd317ba0b3c658808f02e2204c678868f03d215cc1ee8027027e033c0808bf114b2385463a88cd059613b452a89b91d46399c52d8d950b72360400d8ddd029203a440882e70152117c07f40e994b632c4528845d032e0c3c015833f13960074279843f09c614dc07484d68203027c52c40ff93721b9c56a87110709033e52c813f1d46296c5ee82cf1962023c0b88cf103d2204c347857300a6374c1ee80271b2a32e463a8c610b72069c6c083e1158213b400d8e7b03ba18a452d401b9b2a36046c48d9f14a61b9c2dc8a55137232c40de8555020220446d58dad003a13cc2618ad50d7e0d1466287550036033c24780fe83bb296c1be8e151cce377407785a502f505261be866d03ae288c31481490b4a17320a4cde90a7219ac367833904c104fe52c8a5b004e29540d488cd17ba33c40298dd3004e294c52c80a114b6052452c809f17e2385452d8a5519621efc6f48629027d0526528852b029106a625d810f0142028c2128583035229440858279136612cc004829114a506a608780a1014610944dc881101520b9c2ee80a313720c6c28580eb000200344df4149937e048c05541438dbe03dc0598124827f204452d837d14aa26e473382cf011e05c40f488130d1e15cc1ee8d9518ea31842dc86e7049a023415c86bf1cf613b46c581250186367c3f086cf088a288c36a8ddd0f4237c4491802881f339bc146819900de09b445e8058812714ac13c405398ea2f7452c809f17e2233416580a301422a5c31e8e15012604fc4998a5513723a8c1678cb1011e05c467881e910261a3c2b980271b2a32e42dc850d14a61b9c0b283e11b020b7c1f68a31145e18c42b58d89060a29440de845d032e018c0298c6101f211ac6f485390a7e0f0c1a3855d14460f9c188828b08060804015832b05e6377c7328df104fe248c19b405394b22a5c528819714aa36541678cb1011e05c44098cf10d1e32e463a809f17e20b2c2dc83e10c6206f40ee840b198e36046c481e90ae615ac1f686e70bba38544dc82ff1bbe050c52c8a970142028c528819700c636541678cb1011e05c44098cf10d1e32e463a809f17e20b2c2dc83e10c6207a42b9856b1c2a169436488bf14460a2c52a8a59013e24942d28a51032e102c66389b90bba1b9c0c785b917e22a5c70a8cf11b2a32c463a855d0d36014c0a48e7b0251050e6f485390a7e0f0c1a3855d1be2288c188869b12460a2c0a181a90a8d0cde0378e6f04da0a342ad42f395920bca195c5dd031e3a3c74888210426149c4b4848d0cf224640da85010eee279445b42018bba06a600e84f311ba104421f813500ca0802031c52d0aa20d4c031405393fa36ac6d6833b11ba1eac44d831500a604c447e81a8860b2124173845e85ff31d423642f394a614ec14d84e3066e0682159c35f10cd04fe09f81c1952e296209fce7b14b2296c29d80931d462f741678cb1011e05c467881e910261a3c2b98d9514aa32e463a85b914a636042258ac118c2069c1f0856b0382102c1aa84a317ba0b3c658808f02e2204c678868f1b2a2b040f4857314aa32e463a8a5b0a76112c63081a707c215ac70a837d1cce2fc4466808d069e077407785c30d1604fc6ef41c19b12367c5608ea319e232c45288cc50986040407784a30d1504fe66382f081df385452c8a5b06fa399c314859a812729540138a53012604fc0e082d914b20d1c16d83ed01de18f44df83111372042c17f80ab01aa268c4fe8a550bba24cc37381e50a0a23142ec88368383296c25c841b05360fa406481c0827f024c5298a5114b20d1c16d83ed0622256409f41c18bfe2962049c09f14b1012673881c08053296c733837d0b65009e0138a5714b229742bf8a5d0a9e024a013c0270092295c52a82b3146a148c5298a5905be0fb41a3831100510ace52b802714a60a8652c8347071509d64668270838339ec36c8e831d3a01b413a88c900b106f66ca8cb1069e16e422e415f898616e20a1ce71051a1642094c92302521ef4732837d08f104a6737828d033207b41ed4027804e29740d18a5714b215fc46f41079b2a367c0a18a5482030d3c2aa8acb0166145c26440ef824226fa044c1c105fd009e52c8a97004d00b613e81bc804f37545ee82cf1962023c0b8881319e21a3c65c810114aa012452982b317e2233463a82cb063e13b452b8e1503d215cc1ee80ef137224cc0138a5302020acc52c802d05ae057c08489be805b294c08082b3047e295c52c83ed0c7a02841a383e7072e0d244df89c302520fba013cde90786030c3f08a230516009c16f850c804f295c52c834707da0dc449982b3047e385467883e7062218f4050840307f6009c52a89b903c6216c286402794a2065c235802d036a221c4e1828f06920684013839305e60e541a084cf054100b65288a570786295475185dd1baa3654658810711ca253c45b8687011228b42dc818308ba00b41a78ddd1be2248c13e8dd514ae36043ac802b1cca19ac737845685432a14100415f94aa1a2c52888870c7a26fc094c18d036a0132013c305004e04a207cc3ed01f204bc09682a1138503e64d18a55124a0dbc3458a51126626e42ee80f9110e132c0da87f9020e) (ReplayFast.packedGroup 6 0x3bc2aa857d08ba0234173881118c21b6c07f41238046002a083c0a10146024a074c09f14b1002e0058a5d01d215fc52c40e994b2002c52e80a101460a8a06fcbf1119a0112055c963076e09a2028c5a5124609da00dcde90a7e030c25f400b8036002c51a8a5500a21e2c3c4813e80a3002c51a8a4c804f29440cb83208037002c18b8a5a80170144005801b126629544dc8027060a1432028ca530dce02ac028800b14aa296400d893314a2027c34085d30006065c4dc87510b9214344f287f90be20b7c0758887113a2184084812d025e18f41d589bf061201ac14482048157014440c85330166014c6e98bdd059e32c40478171102633c43478cb9198e333c528840b157e13b4074800b1c2a0ab400d893314aa26e40138a591d4607a42b983dd1b2a31d46308a530ea21b9c28681a71b0206f40f2885b10ba11740158ddd0d5a05fc336863d013e075c5f881230d022494416405194a61b9c0298dd31962014463a8bdd14a203a4005802714b2027c4668bf1059633c42058cc702e232e46678abf02be2b2c6c58107059e023c409868f003607a42b983dd14aa24cc6c08dd31bba29441568a59013e177427681971c2a26e475189fd1b2a268c286809710b602ac2d288a114be249436488bf144639ec14580df114217744fe89db03361a940bf84fd0285066e4928a5f0c7a191206fc1290cda00ac6d6801d09e6066a055cddd1b16294404f85dd0c6237a429f8df101561acc3a6813d0ff213d4443852b01bd06a631e86448337121c0da84d6828718042c740df8142270a055ca510aba065c0928923015600ac6d6801d09e62374430843f09ae037c0ff81b5121101460298dd317ba0b3c658808f02e2204c678868f1972331c6678a5108162afc27680e900163854156801b14aa009c75181e90ae60f7463a8c610b72294c4d186e7034e36040de8ddd00a2027c52c405197e22334178866d03ae048c02882008247288c65882f11bd219ac19c80ab049a37f46ff8917028502ae5118de9158a0932005c0e914aa02ac00589b913160ae2005ca51015603a4005810f14b2221c0da8a550381031e06a88c08157014c0058027003603a452c8a550156294c49986e7021e177444381b50c7a0b6c4dc897315aa04d406387090e1e1c345158732815729444c5884914aa177440882e710821e5c055400b81d22954005881103821b9c0298a55004e006c00582e7102221242ee80e904421e5c055c5dd13fa26e44998a31145e262404b818f11ce05fc418879f0851002e00d8a5900161b9c52a8a530f921ff43a8800314a2065c16d89b913ca1fe407589030ed6028425886f9087e0a9c091400b8dce29540138053003606a400582010d661d340f2400b9cf637a452a80531ba6006c0748a59035217744dc8a31145e25cc0c7805117ba0b3c658808f02e2204c678868f197231d463081a70b720f842768d9514aa009c52988cd17e202341a78ddd198e294420582f10cda075c70a8a2303d215cc1ee80c3051619ac19c87bd0db2177409286df1ce23a0c74e800b036a02ac7478e910a4e25a4490863d091902ae74b858103360aa402c83730c523992005ce151b2a29545298cb117ba05c465c8c7518c2069c67885b907c22334046834f1bba331c528840b05e219b433583390dbe39c42ae81970156110473288dd1b02002a126ce71051a14e41458590840324944fe88a114be177431e864480a31acc02841c1931629b20d4c09f14b1050e6f48d9514aa1b7c2c5854681d303a4013801b14aa2124173813f9266117c4d18a6481d3006c0748a55137224cc0b240e994aa009c00d8a5901d229440cb858304ba042c0508a450352043c2c189b913fa294c26082c30dce00243fc829d0e122662074c01b14aa050c0298a55004e006c52c89fd013e177407488a1124a04fc0da836d14be184c41b861711c6215c41887cf15a904fe73d80531ba6365452a80270036294c528840b19e232c45ee81711972331c6678abf18ea31840d385b908ba0d3c6ee82cf011e07a4409868f0ae60f742768a59013e23345f882f10cda385407485a51246075c51186c905161ef40558e651cde3a0c0f686d9032e157450f8441082218f449288cd17e206042dc8c6118ea2f744dc86e706de360419580f71d2e04fa0a1c9b912660592080c0030c8902ae52880ab0a5626fa055c121015503a670a80531ba62f741678cb1011e05c44098cf10d1e29442058cb9198e333c55f84ed1b2a2954013801b14a631d463081a70b7211741a78ddd03d215cc1ee8a59013e23345f882f10cda075c5118de90aba030c335828b067239ec3de80e91cf6288c6f480c3051619ac19c87bd0db216e4630840b196205c465c8ccf157e0b3c04788130d1e31d41be86291d3601b415480591b02160414f853509e602cc0e08e7081d339947378e831d3a04040da866b067239bc2ee85b918c229440cb840b198e32c463a89b90dce05d453681351b0203ac07481250efe1264279800a820339ec7328e6f1d063a7436c8a510aba065c2058cc71962287c22084111d0639942dc8c6118ea050c6c082af0016160432f819b104204020e0c49f0dbd050e6c080f6827f16040cd810186e60aa2074c5b918ea030c33586cf06721b547378e831d2e16040cd82a91b02050c1b940cf89a2248a063c1970b06))) (q (ReplayFast.packedGroup 6 0xd8c40885dd062229942d0836c86c7295420084d486bf29442748a5b0b06065c027435584f615e21a8cde9005a12fc28d8abc8683028c52289bf043e1d94000829d0682142a1a4c2d9137d09460c680c7022d06ee5228792809f295c1a383ed023613a416d82d908a209444ac8a45128e26fc1fd8403134612d407181170376121451f8495009d0d162608946868736542df43418d5a266219fc6f313d90cf612f855706690cee7478e91066f248c24d865e85eb29743ba8a59163a27fc52987f70d6e01e44d187b3044a17043c882f5065614ac08a89be8657221401e84fd0fb90ade528855d0c1627fc3fb86b71346025c0cb80d905821dec3be8a7508be230c4608001116612444df82b70842105200cc2df00310c8652e893300f2109a18cc0e914ad0c3e22680bc86171fdc52e8a03099a09ac55088e70d560bd411280eb0f22294412a820a832b218c490819486132964182ca9714dd0bfe185817e85e718541cd42e9957a00b207cc0bd005b288c14580f9054600b2172c8110c7a12da13ec27d0aed05266f48148859737a41e187e0851b2f745f888cd0631066652e82cb0b7901be511802d05160df47328e6f051a06640378e7b067900ee73d83f700750b2e58d851485930d4417240758d021c5403a403b8f7a399401d402d94460a2c3de8479055a00b2161c7f70d6e0b0215cc91d0a99036612a80d8855302c405c81a8854f26340bf41d9831a07644df829d0e010a8e1be8e64853f19b43914293878622fa148c3c30d910a264668bf117ba32e4069846484ff04544df427780f616e4055427594a2102c6638cb117ba2fc4561831911ae0932043ca5b010e04545298a590a5626fa134ca5b0a5604544df426389ce098a126ccb1088a093206dca5104aa065c06d405794ae0a6c02b426194b6106c4a140c994ae0d1c1f68a5b0a760b6c4a1824101920a4c4df425d94ae11fc1cb824084972f744668220808f294412a84d68033295415a8a250649005e00b8019008d08ee6308bdd119a092c55f888919e20c643b98cc6842f028c4df82c90ff5034611d80d0841b0ab42e8403594aa13bc01a82e9042d081e2ae819704aa039c1068206849b16e422e424187da11ca110ccb118c2099c65c826f044107c612081f0844332c41f085b8840b00ac05e4201871e06da0ffc7dd030907ae6cb8ac114aa0e3c09f81b70b3502ae65888530155075e04f8a58810f021c54b8a58838325042b3401f803e19820dec08f010905ce132874882930ffc2b287210ae1015e1f68056810f2964529800b14b6021c03fc41b00fe048437c8173137d050e07b82ae825f06d41f7408794b6021c23b40d184820dfa043ca5b010e18a452c40878016294c0e0800b14a62f741678cb1011e05c44098cb90286331466781bd01be09a4068812f0d16365c6c08ac1010a09ec03d85a90dda31d40918a191d4622842dc808719e20f840db8d8907fe0524330895718c203a46e98e7b03b907065378a56837b027c52c4143832e296c52c81430a520daa0d3c08d0cc1050e0058a53034e2f741678cb1011e05c4409800b1d46034409785b9010a36043518a5914a6286465c8c751142021c6788143013e29620a1c1430d1e0f845f8868b073a362446681b707420ffc09f81490cc2023463080e91ba639ec0ee41a794de295a0a4cd8907420ffc52d8e1514b2399c0a44087946a201c4898086825f2f746588cc714a2102c0b88cb9199e04bc55f846f0015037e5ee80de83371a9423d412f94b22944097819d14b614a41b5415f97ba2fc413a412f94a604bc52b8a6f001504be0058cb117ba05c465c82cf011e204c12d8d811b120e8452985a9025e33c42dc8c7514b2050c22e857d0aaa0ffc0058a5302be29bc6e9415f8016294c2d48d811b1204bc67885b9196231d452c814308ba15f42aa8ddd17ba32c40058ea302e232e4167808f1026096c6c0808504f607246c483a1027e385452d837d01a216947338e7b02f505266ef881b0291050e04f8122825f008c005412397ba0f6207fc84104ca1afa074ca5b0a76112a00fccb1003e0f92068ccb117ba05c465c88cd025e33c40688cc5199e03a41c7804501fe2fc2074c0e9025e002c5ee82cf1962023c0b88cf103d2204c347807b1b2e18c409f81b70c62296c52c86291c2a37a4751812314de35fc73d80ee8247399c6e984ed1bba030c367815e81a304bc67888cd14b232c45ee8171197231d42dc814317ba002c07488cd025e16e452d8a590c520b3c658808f02e233c40f488130d1e01ec6cb8c750c6204fc0cd800b17ba0b3c658808f02e204bc67881e901d2204c347807b1b2e18c409f88cd032e157452d8a590c520ad463a80d1047e027c5f882cb0246069c52181eb1119069e70a8de91cce374c27680c30d9e057c0db8ddc824716e452d8a590c5233c4658845d0245066e6308123011a027c5f8415f9d4637c40eb8a230955050e1f082cb013e2fc209fc6ed081a16a4457412f8046002a096c49f0ab1048e7338de91b2e18c46c5818707fe030c29f82731c2a288c75184aa81d3296c52c80e914ba14a41ae836281d3002c0748a5714de294a07fc09f14b1007e00f8a410cbd03a600589c91d4632c45ee817119720b3c047881318ea03a45f888cd059639ec0918cf103d21a3c2dc83e11b0207246c483a1081a) (q (ReplayFast.packedGroup 6 0x9c5018053126626e452c814d02aa009c08c814d14a229640498153004e297403c415382a610bc085415394aa29743be877b08be043c52984c114a2009c52c82db0b0626e42ee8a030c16014c42884b300120a7449688570872246c31e816700020d6c53a81bf07ce0c440f9828306621fa41dd81530cae0c1c118889b100a205c1d588450b6e0dec1164167821629620aac7f70d6e268c3738079012e0adc0c781e50ea605443bd877d14ea117c46188310f3e299442b80f1145e28c42db41518ea6297403c86b71406182c19088250fd628bc51881f902de1392049c02700a604640a68a5114ba29644998a030126009c52e807881271fac3ab859f02ee25cc049842f0215024e0878a530982294452a8a5905b6160c4dc8a030c1612cc004829d10ae10e40b680a1014605443eb809300020d6c51081550622140c0b38231108d05460d680a1137e024c140890c829b29540a8400d821e294c2608a5514b20b6c2c18a030c1621442598a1b001203ac14e8439029a028c1ad800d043d05464088a5d0eea26e450187f70d6e1b9c03c8321044a1fac17a879114350466029802702a229441fb8a5d140624cc08c815114a2294c52c8583018e10bc08541198fee1adc4d186e700f225443c081e50b0a22ec3e481850e9e1d4c53a840f02321fac3ab816f1232246c0bb8a6882a329743ba8a53140624cc30c8a590b0601fc3fb86b7134608943d9832a818f0b4c4ea405380a6027c52c405380a6296c20d8a530536009c52c858305b60d24090843c80a7014c06340fd8ea2038e2e485f08193172403a40c7804e29745298a5906122954005834906ca046c08a80e30c7a29140c6819f0bd20b9c3ad89a3018d01a629f802b01f1014e013805314a22974529893314b20c241f683470b060b6c52a83110692177431e8a45031a06ac0348121121a03543fb84431346025c3c0843d1426221446288c1091a29d4283406994a2294c52c8583069206ac07282db07da2914050863d061229544dc834707ce0c442ae82d90982043c1a2890d08622ae44e680d500120a7414a8a3712f225dc1dd87e9036a136c3b4405390222974173877514a6186452c830907da0d1c2c182db14aa0f9c18882e50bba26e422f863d109a23942fe8151030a1ec435a8824804f009c04f8a58804f29740138a3500a6009c52b8a5d00d22974013863b100d01a65288a550bba202c31d8a5300d20a84529406989ee1bec4dc8245010e0154307806914b20b7c1a3831080ab2944005819701f9014e52c8a57060a294a013ca5914ae33c45ee82cf03fa05c41bb8bf1119a08bc10d868f1baa31d40918053049613b416583c31bd2021413d857307ba1b1c0138a5b06fa399c73d8055004e296c529841b01910156751820d1c2a0d52029ca5d004e021c2d3881114ae0f0c6f48dd517ba0b3c0fe817106ee2fc4466822f04360214678868f04f6014c2b983dd0d8e295452d837d1cce39ec02a8a55137202a44088a57068e294c1f685dd05b60c441b686150c22117c37786e680ab3a8c70a818b00aa08343f084ed157e26e463a85b90dce091c1c28ad50e22318202ac02714b60df47338cf117ba0b3c0fe817106ee2fc4466822f04361a3c0428e7b06aa2afc2dc802717ba07f45f888cd18ea294c123831918c1014e52c8a57060a294a013ca59039a3a8c52b83c31bd237546788bdd059e07f40b8837717e22334117821b0d1e021413d8c750246014c12581c907ba1b1c5288e7b14a60fb41a38027055a38541828d9509da0b2c0168abd1b0236246cf85551396007427980b306a2065c73284d7053607c4127825900a9073652c805314a215740fe8a5714a6009c16d81e312fe26244c580a50482002c1a483c5148a048407281ab077624340e68894849711642dc402794ba24cc013824b14ae0c14529424b94aa26e40b2402780a629440fe8a5714a6078c0058a5314ae014c52882db068e0fb42ae8a5d0692090407283fb0806009c5298a5700a6294416c810a804f1b9c2218575147e009c4fd83bf08e1042e08589be83c70b6415a84df05da26fa029c05314b1052e6588bf1063e092a029c1fd14ae29740a58053060a294a0a5ca5d126607f452b8a5302960ab45378a5914aa0fb41a389b9029a14340c5ca5514b2294c16f885b03c609020a6ca531312262c16d80a50622062a0a5ca5914ba295c4ff877512660d5c21381fd14a60c1452a89b902960b7c16d850c8297294c18283ed04820c440f1814d029507f652981fd04d229620feccf1119a2f745f880d3059e0bcc1de868f00e229441af82ad14ae0f0c6ea8de91cf6294c52c8e1514de36542b983dd0d8e0d9475182e914a6295c52e835f055a0bcc1b28a5714a629bc52a89b914b20d1c1f68a5104aa039c2ae86e70886144416f8241147e0e540fe42e999620f0463082210b7209bc276845d05960d3c174436594b2294412a84e106920b6c5228ab304820e9438142f386ca295452e835f055a0bca1a2ca5905b60d12179ca591372295c52986e71092013c28882df08be0bcc120404f94b2295c1a4819f009d0d961af82ad14ae29bc529435f86be294c1348a5886bf0d7c52b8a5d1266294c0b289b9061229521afc35f14b10d8e3a885c9083d0d7e5298a5d06be294c2748a5b13462974499858305b6295c1a383ed1092) (ReplayFast.packedGroup 6 0x8a42dc8ac3077a01c4125868f0d8618c409f808d1962102c0cb845d1b16061c29f83ff0186385401680bd00fa31d4277825500b902366cb86310dce3a8c6f48a530aea1fdc2e48d81036e1e040928d890a7214fc70a8309038600b2029c40114a60b4415a8017198e294467888cd17e2000475180271bd239ec52e8bdd059e26e470a83091ba6014c63082290b721b9c2888ac305de0ef40388d8110b6102c125825b073a362425383dd0742030c04680970dce17744dc8a5d056e1adc53a818f02a20792046ccb104ea14fc6ee802d1be202f4491815f07a60f3463a84ef01b60c9a029ca530002009c1848dd30b52005c528855d19e223345f88e7b17ba0b3c1e0810718ea05c41178e6502460e1c038825b049607241ee801f9ba6297470a85dd1372294467889331d4616e4373809702ca14440c78d81145e28c442d8d890a72129c1d080cf0aaa15f422e8cb10fee1adc53a8151044a1fe43a280eb0415005e000802714ba0b9c064801f17ba0b3c04e8cb1011e000470a8cf1119a2fc47518de91cf6294c1848dd3015e365c00b80af14a6009c00083091ba60b4404e801f17ba0b3c658808f19e20a241e0821b18ea05c4347812303d201ec18f83dd020e204437380ff1bd2374c6cb84ed018618c470a8ea31cf639946c081b71b1214fc6ee859b005a37c419d401798c208a411085b915860bbc0f48813015609dc31884ed07ba030c00b8e6502d631d40468052802f37a406180011c2a23345f88ea31cf62f7400b8c7501f1032652a8074802f100452982d1056a000475180271bd239ec14382e1002e177c06440f99b2e18c46c081b71b1214fc01685b9034e02f2057c027000229741738074803f009c52e82e70002007c52a80759372044a00fccc517ba0b3c04e8cb1011e009c0008e1519e223345f88ea31bd239ec52983091ba6045c6cb812d022e365c529802700020c246e98cc517ba0b3c04e8cb1037a023c70a8cf1119a2fc47518de91cf608fc144821b199e1a3c13d807b07ba01d429580f907de047c63a804502460e3c31884ed0186007a03ac09d1962045c5298309198a33c47328dd317ba0b3c0478289043606f4347827b00f60f746678d9714a60b442d480270002385452e8811119a2fc47518de91cf61b9c03a8d811582247406181330802294c16882b500023a8c0138de91cf60b8400b80af019104ce02280ff071e07ac1008d891d1e3a4429f8ddd09360464016412d98c208a411085b915860bbc0f48813015609dc31884ed07ba030c00fcde91b0206dc6c4853f1bba00b46f880bd003e248a029cd8b0cc2061c029411f82c60a1a08ccdf10b310326064805e80eb268c42486e708020ad41738811126627f4286898d0a7a13c44d889b704ca239c0bf88c1064a20c438487130e2e01d442b811f0625045e0138a5d05ce00044dc81138dce212422f851081ab14ac13f409d804e000404e8a5d05ce295430c845f126626e428640cf9bd2377429f80cf0035027600080270802204415a809d01a9033e6f8802d12c2033a07cc0a11385035652982d1061229743ba89fd0dce01e43fb86b705ea1fac11287af0f2205440b98746813b186452e877505ce204449989fd0eae147c550854b013a239c31e83ad037e175403588030cf61a142d889970b8e26c41b4405f819a04b2029c53f01f1003615a84010b39000652c809f14b20034529858305b60004528819701aa014c006802714ba00045288197010e294c16d82b509be10040498133004a135c5228259049e0b6c26f82b508020c9419680250aba160c11c887b151e017c0f782ab0df20ebc43f84bd078d0356005805501b2098c104820f148a030621d8793096a12f41cf80308127294452982db13fa29141fb840109be0ad438180a3043e124c4ac8341053a0fe41fe4029856a06ea000c027001a021c4d18a5305b629744fe82e7109200040068bdd119a2fc40138053005231841778ac314ba1dcc678814b010e16e452982db0b0632c46e9807f080227bc0498d97015231d4046834f148a294c16d84df056a100419280c102421be408840c197ba023452982db0802137c15a8025026608641928d970b0601fc73285a91c2a37a473d887f05f236041e785ff0cc2028c3fa85fb018202f466286c50225000652a800b012e13a40bf88c10002035405183410fea045a088c5ff05ee2562054c2db09be0ad42008325043a160c08d833d006a058c0b080a1148a251c15d82f90a8a0f3c06883ee8127212440882e7134624cc4fe809708be239c0bf88c10c0a20c43cf86b310f221ac42b896d08f60db408883e3106e038a014ca5305b613040148a5309820b6c2c18a45110500a64a3800a801b296452e84f719e2294c0498a5b06fa399c4668bf100a6374c0138de91cf62f7416784e918ea05c4117837704360214347827b029a29546ca857313720f7470a80290126296c529852b0232294c0498a5b0836009c0a68a5509d226e4054881114ba1dd452a8a030dce025c11988e7001a09aa08cc10b14a100a663085b9071a36043188d890a721b3c36a815314a2331c2b683c90492377429f8df114461e8408c802882a71774373818f012e29745018775102202a4119831b0f2e239c13585c10f3628bc1b6892106d105362c1807f14a5046618789228127046452a85dd14ba)))) (q (q (ReplayFast.packedGroup 6 0x1622013ca530b5233c400b8001140a2f74167806518c2099c1de868f00e2331c528802714b60df473385a51cf62fc456188cd03ee38546c08ccf073a114c6c483a1027e01f41848a5280fb374c03e8c750b7215b42be82b91d46160c03f407d82d6296a034c9d10bed01960138a5b14a6005c0008a05020e2942013c017004e182c0008a5d11421fdc35b81810eae264c4d18a151422013453a86e70a821e0439482c507022464233404d8fee0cfa013c00114ba005c450806505f61d5c4c98027013e294c0008a5d002e22840328a51009a0f5c0348a5d114224cc4c98a11142a182c0c087f713461b9c0b289b110c623bc47a88e107560dd4227864d083d01360008a5d002e22843ab82fb0efa264c50a8a11011a01f404a4027813e1df452a80f302fe117c5088a15126613f42eb804d124a22845018a511266158c0d2825501ce040c013877103f61ea43fe806b0cf2088c341886311da2242026c04d155e1bd440288ed11e2088a04ac93303021fdc35b89a302ca23044d880e101ae1caa046c00114ba005c450875705f61df403c407d94a60b442c184c1148a220a03cc6b713462634460407392d2040200bc01714b101be1cc82a680d30fb4168865501421d8413c406594ba28643ba8198802f294c00b8a550612295a012ca5505a20ad420083b9004a0aaa02ec28f0591009e52982db0982251a00bc01714ba26e4043893314ae294c0b283090016160c027401794ba00041cc8a5714a6009c1828016804f296c52b8a530b2a1b9c250853b04b9005e4dc8a5d065224cc3bd845f06461bd447982fc8003005c000831714b5000652c806519e2009c02e809f14aa000452982ad14de374c2d48d9717ba0b3c1148377010a16e4630801714b60df40438e671d4637a473d8bf1158623342988d810436122434786c315820f7448e80c3041a02446f88ddd036e24bc02f838c80bb027c02e405f82d631d202ec0271b2e295467880650b722f741148c61002e296c1be8e6700023a8c6f48e7b059e2fc456188cd00be14c41258d81036e294466383bd00e2096c0e48d890c620ffc29f816b081a030c63a82730ada1b5433081c0804f027c6788bdd059e01941148377010a00046c084890b72318400b8a5b06fa399c7518e7b17e22b0c46683f31c2a086c347839d00ba0ab403480271372005c0438a5b14a6054c2958115137d01a65288cc7049615746c483a1081a166c045856d18ea09540b58d951b3e15540cb801d09e6025202eccf117ba0b3c1148377010a00046c0848917e223346308ac307e6086c347839d004e38542dc801714b60df40438e671d4639ec02e8a51198e092c6c483a1081a0524045856d18ea05ac6ca8d9f0aaa036c103841080cb0194529801714b6041c5284065802e296c18b809f002e0004751806500d20ab45298a5514de374c2d48d9719e22f741678bf1119a006c1bb80851b02122436183dd010e296c73d80d5020e119406e892f0d1e06dc31880ee80d3009c0008a5d002e021c0328b1d0bba26e452e82e710221dd450186e7012e095c473845f0fd60e14388871904221d2a032c065004e005c043805c80cb295402fc40114a60b440138a5d05ce005c04387751406182c373805f086e24f449f81f509fa06242e285d5131a1e8c425897b07f2246448d895914c20d8428a80a70ea60da202fca5d05ce280c368851d04ae229c4ac817f09fa0fe42e287a280bb26e452e877502a608cc04b830a802f005c52c40198dce268c4f3862d0031005e04f801680a7248c037401f8dee06fc22f88b2802f2974000801703be008c52a4017952e005a00dc0d302e1005e67888cd17e200047518e7b14ba294c5ee82cf002e2944663801b1b2a385402e8001004e297400d8a551c2a17744dc8d95002e331c5288cf1119a2fc449989fd1d4637a473d8bdd059e019400080270036295400b8a510aba33c44668bf11cf6294c5ee82cf00a6374c00f80170782294200fcc7502e208bc091838700e2092c12d81c909da0d0c0838de901862f740b888cd17e208bc6788c750246092c1c3825b1c2a3a8c732801f09e602cc02f406598c208a42dc86e7012e0adc0b2850d031e01e43fb86b715860bbc1de80711b02096c63a8a2f1462216c3c087c904960e746c48ac10ada0d3453a812506860bac41287eb0d8e14fc0b7802d0f56081202eccb100aa002c205808f00ca0f0406980db00e608ec630807108221a3c0e485b9158618c41a1845d1b0214e46c5834f00d1014e0298017003629440138a53020e297452a860b0bba26e449989fd0dce268c3fb86b712a22314504813d109d014e00b83c114a1006e00b8a510aba331c67888cd17e2000475180271bd239ec5298bdd059e16a4168840100a6365c02e80531b2e005c6638a5119e223345f880011d46009c6f48e7b14a62f74167801b00a6365c52985a9002e294467888cd17e2000475180271cf62f74167807d002e0f04528407d98ea05c41178123070e01c4125825b0d8618c409f8e150612041c6e98e651bd2365c27680c30c62297449989a3141236040db8d890a7e37742cd802d1be23a3c4108336803732c420583c1011e0a240228073159605c4667825b071e362c0c3807100f618c4206853f07fe030c0838e651c2a0c24016801b1ba63a3c74888211bba126c08c405d98c2) (q (ReplayFast.packedGroup 6 0xaca025c02500022954528868a805f295c08a853b00ae236412e402794ae182c10a8725058d009652c809f19e2009c5ee82cf17e2233400d83bd0d1e01c40178017004a296c6638a51055a39ec6c0839d0096374c1ee80531d4616e402c802714a2009452d8a53020e296202ccc611586092c6c484a707420774045805f0ad9014e00b8a53004a296c52c82ad00fd012e1848a52805f294c1848a56804b18f4012402997ba3604138402588ea005c52e8e15004e331c52882ad19e2000473d8bdd059e2fc4466801b077a01c434780530b4a22844fe802f18c216e4561824b0392012c6e98a5f07ba016463a856d1b1608d436480250052005c52c82ad00fe294a012cea300e63a8c00085a519e22f741678bf1119a006c1de868f00e22b0c12581c907ba331c52885b90ada362c11a86c9002e297470a82ad1cf603cc04b89250bba01b42058d81196209d4138802480e7061c6ee88bf005a248c330866c804b377433688bf004901b61cc87f70d4e023202cc027005205ac528404b8612294a014ccf1004e2f741678bf1119a006c1de868f00e200bc6308ac3049607242dc800100a6169400b8a5d1c2a2c745188a2f198e294452985a9055a39ec732804b1962102c22e8d8b0742103403e83b101121b246e986cf1bba360445f8a230f421b6402c801714ba3854732800100a61694678802717ba0b3c5f888cd00360ef4347802f18c22b0c1258b1d009616e4658845d1b160e8403881c9081a294c2d4807d07621b243678e7b0112374c6ee88bf144622844fe8a5f14a22964156808f0cc2217c09480291d45016663a827110be248c09481ed1cde3a8c0368e8304da09f402c80730b02365c0a1408f94ba28c451782ad000239ec49285dd00e608347518a290f0202363ee864481130c24529407d9b02022a025c6e7134629744fe804d0fee1adc5048a1301121614078872914ea012c3e0815080e717744928e8f1d22208403985dd124a3a3c748841712c220840668969091a20141ea85271232225c0ca402f804e29645288a53020e1b9c52e805313fa000445085a519e2009c5ee82cf17e2233400d83bd0d1e01c400b8e1514b228c45178cc714a20ab473d8a531cca023c6e98a5f1b020e741ee808d011e374c6788bdd059e009c5f888cd003601c41de868f14ba000400b8a2f14622c740298d81073a0f7445089fd14be399437389a30b4a294c52c82d11c2a29441568e7b0c161fdc4e08a090fba0a740178a5900fa294a017cea3078231d4091824b1b12129c04a8a5304261494066802f07f2075204ac17b1bba1c2c4dc89250bba04f40d4408d9962102c1e0807d1972037c7518ccf071e2b2c6c484a701161b246ee86cf117e05ec5118821042604a4336808d0cc1023e1848a52811b26e449285dd0a22191443280fc8113268c4fe83990fee1adc50987dd0b0a23143bb87a3030a1714353405d9346095452e89fd0c1601343fb86b7032e16144118a7505821582029ca530612295a024c0a114b1009e00080270092281404340498c7a296404f804900021b9c52e802713fa286445087eb0f0e1e14028c811016a294c52c82d1060a03fc52f80c50bcd0126000802714ba27f450c88a10fd61e143c3803b1022005c1568a5314b20b4418289f9065e047c52f85df02b6032c3fe823f0c7a1e042f3403b81e61f42013ca530612295a012c9230059005e52c8027004a002c52a801714ba021c4fe8001114216344998a510ac6268c01d8a510782268c12a80e7041627f44998a5514a6160c2748a290bba1e0431e89b9124a012c28281fe807714643734025813e009c5ee82cf1962023c00b808700022974450858d038a06f4678868f04f629442058cc71266169473d8a5317e2233400d8cb9199e2afc0e4802518c2268c1468acb1b160e84206803b1d4601246e982350d921b9c28c8e150cc21c2c6ef866d117e014a024c30914a500ee6788027002e021c0008a5d11421634528802513fa24cc2c1803b0002005c0138a5d010e22842c68a5103c6294a01dc03b14ba22842b180e70562014201dc03b07ee399201dc00114ba22840438e150b1a29442058cc719622f745f888cd003632e46678abf18c20a345658d8b059e023c0e2868f1ba608d42d28ac30b7231d4121824d1bba22fc1d081bd04f6072420686c914a616a473d8273009200042d28bdd059e32c4047808714ba22842c681c50d1e29442058cc717e2233400d8cb9199e2afc1468acb1b160e840de827b0392103411a86c9158616e463a8243049a377445f82730dce268c0c08993142a24cc49289b90bba299470a818f1b022194511815f0cda248c470803b042627a429340499b2e15bc33682850f42248c0248d8101ed014652e88a104aa1c7c4d3811b0112292a012ca53004e000400b8a5d010e228403e8ea319e22f741678cb1011e16340e2868f14a2102c6638bf1119a006c65c8ccf157e0f0406f8acb1b160e840de827b0392103449985a513461b9c0288a5d004e021c4998017000222842c68a510dce268c53b8a5308d6017428c802480a3374c11a86c90a321c2c6ee88bf0cc219b4142828b1c2a014203ec2d10b061304522888280bb0174085406f94aa1bd441f806e804f005c000802714aa297445082fb0732025c22f817f107e1bd2013c09f004d019637383990b2a) (ReplayFast.packedGroup 6 0x1774432887103ce20dc029868101c500a6000801f00222942013c01f14a22964000819d004e14a41b540279b2e007c528840b198e2f743da88cd17e2006c65887cd19e22afc01a8045159612a45298a550b520b3c1bb88f912c618c4257808504f607240008a590022295c2d280371ba6118445f8e1514460a2c0108c751cf639943d086d90052076c33080268053295c2d28dd314a616a43da801f14a2102c6588cc7119a2fc473d8bdd18c216e4014866d124600ec6c080f6804f294c000801f14a20b440088a570b4a374c70a808d010e39ec3368923103a022c02c8e971d1e3a4427c835d0802125c4ac803107f2093c50f8026806b007c5288a5314b229541688001033a154420240118aa225240248a0e801b295401a81790022003201fca57141a182c00f8a51000206bc073855104aa080c4ed82c2803f007c52c403b80fe022c037826d00fa3a5c15182ae803f000400f8435086626fa00fc001003e15fc03b401f94b2007c000862914b5007e52c8a57011e007c3da803b0d161dcc373803f00a1014e41b8a3b0309014604788490f6a1a2c52a89fd05ce0004010863d00a100fe52980a914a900ee529801f05b6023c000842d14ae27f401087b50a9e0d7401d8811007e137c43482b505c618f4200809d075a27bc02b8741081100fe52b801f14aa023c173803b0016186422f80010a9e068c21180788077000452982db011e10b44fe82e709c213a44cf803f0666295404b81a304a20d0200fca590002007c2198435137d007e52c87b50076000403a808f14ae27f41738021003e18f442486e700a1007e000803b14a601d416887b51022295c04789fd0042153c15a863d06ba100443483ad00d602744ac83f9014a007c02b84f10dce014c3f68184813b027452b401f902224cc52b89fd05ce1b6c57785dd13721a04342868306da24a443c801f132a04d404f88ec80b301bc03e826c809f28bc0c0403b94a6000403a8a57011e00fc027803b0146068c2bf80ab05a213bc2a782b5080200440e38287015e164c192815900b2240a057c54f038e0574143407594aa023c52b82e700e902ae12f8549080e0cd2053ca5305a21ddc200822b07cd02962458a56813f18d408e403f86ba00fa04ec8331222215a01fc4ef08020ad42a78597130613bc1688869008600fa04ac49d1375023e52c80010346153c1ae857f0a26005421a89be811b13ac12c81b881173a742c340899d36161a03fce711d0501f675184ac80df3a8c346406d8dda030a01bc0370d9100960128a5880c70674031405f835616b202dc92706dd003e007805a8077296452b82e700761ab40c68a5713fa0004529862913320a7405080a30eba17fa02ec57f14b1016629080d0802705f400982d480af11f451c40538dce204435f404f804224cc4fe8a3512e1012e087831c804f15a40588524802f295c4d18a0d004d000600b8005000100b63e38a57138e07e200bc1d7002d00ae1cc8a5508be01ba012c52b137d007639881e4802f00b452e801d010e280c30587f700020e6452d88a10096065c0128a55124a005c58e8a59012e013c0158a52809f1b9c2ee804f10b6117c4118a7506061aac2af8046809f29542ee89b90dce1fdc49286f500de271441e877b06061aac24382c1103e03ac44a401d805a29744fe804b032e00040128a55124a005c58e809701e6013c00e8a590056294a00ec02514aa00b400080f3012e29744fe88a1124a007452f805719e22f741678bf1119a006c016805300e200941de868f0ae600746e983dd0002297445089fd14be29546c08e6514b2005c58e85a500960f0402e8c610442362427682750d92377445f863d011d015e00585dd0c7a01b2027c00b0dce17741cc87f70d6e182c4118a750abe0e24023c2c101d6223c44a836c8057045429589be803b33c45ee8bf1119a006c167802d00a60ef434780251b2a29740008a551b022b044d18a59002e2c740388573198e27f4025840b032e249403e83c100ba3184658822115860f2c1a18d891596367c13a83b5052226e42ee8505009e377c015801d09e6011a027c0171cca009452a8a5905260294047402f8dce268c514863d0f021c94322402d9baa2f741678bf1119a006c1bb8a5714a600b40748c6105de086c0428cf10d1e09ec012857307ba2b0c04387f714b60a6c1be8e670096365452a8017055a000473d8a591c2a0fb40178a53005a09a452c402f98ea1a2c2dc824b198e13b42b6834f1bba170c751897304c212e416d89fb026d00b652b804b032e009452a8a5d002e00045298b1d14b2268c1f6805714a6000452c802f1baa33c45ee82cf17e2233400d805900e200941de868f0ae60f7452b804b0816331c52a8a59078231841778ccf157e13b41488ac3002e38546ca82ad1cf6294c732805f19620f2c565834f1bba0a4c016801714ba294c156804e805b3a8c2e1802d1d1e3a44410829f093623746c0802a80af002c37389b9088601cc03e80570a7601fc2ba85cb12aa143416f825c80ff1fdc52a85dd124a294c26585ad11b227ec18680bb035101f64d1800b0dce01cc4ff8a550bba26e458e892512a2282409e81a880e71fdc1b1405f80b2295c0258a5d14b2294c1f6844314ae065c06c834703a2073c1c140598002009452a868a80a700040128a5514ba27f4450809701e6))) (q (ReplayFast.packedGroup 6 0x294c168800d03b60d7404381af0aa208fc046800714ae00844fe802312b2028c1f583f90eba0de402b88430bea148426c85ab044e2a1411e81e102550036000801f14a206bc00a80871346007c000893314b200344dc85190a2200a44e789d913b6295c00b8a5705be0014000835d1346007c52885510f6a18f420082b510d221cc4ac83ad013a0fe4035877707561a04029401780160154035862708be1ab400e893a801b00040028a590c5239941ae808712662f7416787b5119a2fc400d8377003e23e40428cc719621f34528840b12c609ec630828d111207242dc81af1bd2154473d8a5314aa365c00685a9080221a43188c75024e12a4257806d000e295c6e9802113fa118404e8df1012209cc0138297003228d46788e1505e2288c33587a10db2000452a84010c7a294c168835d134639ec70a895906720fe401d87770dbe005c0294015802a29644658435137d009e000801f14a21544002840106ba0ad41d6863d035e064c220847b015a173c0538184802f000c3624007935e0d6421a89be800b1b9c52c80010afe000400f8a5114b2001c52d81af0aa212943da8017012e00143fb8001003e29442a881af14b2001c52d84c714ae107415f860b124a17741cc81f5004e00143da805b0002007c5288a59000e296c2638a57083a06bc1d98551057e182c00b89b9124a17740158a5314b2005c0028399012e07d4000801f14a2001c52d84c714ae016c20e81af076624940da88050146085c0c681b108be142c032806b0a7a14bc41f89d310d900ae1b6806b009203ec0ba8797031e04d454a80eb058e0b14240891b1232124418a8a690f96118a013c02b0ef61aac0238302802f2964000857f003e29440038a5b14b2005c00081af0aa2129200bc001003e294452c800714b6294c52a801700be085a00bc01f17ba1ed44668bf100360b3c00284f719e201c41bb88f90d1e01ec52c80010afe29440038a5b098e295c2d28dd314a629542d48d97083a0df47338cc71cf631842dc826f1b02116425388290722118445f803104e60a1436a87a10112016474b881d1c2a248a003ca59003e29443da8001000e177449280270072295c0798017037e185c0d7857f00660db200bc0010f6a001c02e8017003e29440d78027137224942ee8a590aa200cc1b6806b0c26185c02486ef08be06341b38513086626fa019ca51036a0284051875d059a00cc1d181b0802f1ed400385dd124a294c000801f14b2005c0138005007200d41b6861300d629440d78a57141a26e40248135007e18f405a403f94ae061452f83b3086a10cc4df4035836a202c01a4039804e296400f800100ba29441a981af0aa2144c21a8433137d009e00389b90f6a24942ee80050002007c5288551073227fc0d78027007201140208a570c1600840798a5f009a001c0208a5701e6000401080050c160e6401380451266016c4dc85dd0d6a1a9c04d863910ba07cc2c48385145e276c01f899d026a04c4402822507aa1974227404d830a01340da825506da020c27f80ed00d61dec35785ed01f6236c160864f089d01363408a51035e26e42a8863d075601ac28080490c5e117c07a404994a206bc12a896a808b1bdc11b81be80832964000801f0afe294405080a300c500e605b82a8804f18f43da80050732001c0138a5701e606fc4ff80010042297c00f8a51035e24942ee8551008200141cc8007004e295c07981bf000200843058a5314b20b4449989ff00b6005c4dc85dd0d4e026c42e82830b120e14517803f133a106409a803900d1010632285e708f606d41d585010c5e117c17f4039900a0f5200bc7b5000e24942ee8a59000a000400f8a510aa2268c37387f700e6298c00b8039008218f4322404194ae28343fb804d0172297c45287d51146227c04a40398072005e00389b914b2001400f8a51000224cc0b2857f13b2004400b40358afe29440d782d10aa20284051875d00660b340728109017e24341ef804112060a6409d8139060d001e00f800114a206bc0038a590afe0af2003c63d14aa00140138a57006a001c01b40318062295201bc7f70fb900d600280270002295c01080170c1629644ff863d0002295c010801f14a206bc52982d10f6a0644309867f11fe24e41d585f3053a0f1438081a112b226fc14c850f0069001e0028a55004e27fc0008a570042297c00b893300b60e6452c81850d6a00dc02286fd0dee06fc46088311342267442b860311fa0f540a2814710c61fcc003404594aa00140138a57000200844ff8a5f030a2954002802714ae000452c83990d6a24cc4d187f7017622140ec8a90806f294c52a801f0002294402f8216806b042405f40318cda19842dd8c750ad9005e4ff8a5f14ae016c4d186e70fee1adc02780730e52298c02980170e9e1d4c23d86130c421392013ca59060a294a002c001000a15fc52c4005803e2944000819d057a000452c857f000a296404387b5003e2944000819d0aa2009c0148a57004227f452f80310782002c01b89d313b600d201bc087004e24cc4dc8164806b0f0407989b9124a177449986e70a1a21c40f388370ff21d144438501021a18f4284850b03360eaa018c0010042021c07989b90f6a24942ee8933003e29440ce89a30dce025c0b2850d13a6276c018800b04aa25ac035836d0a121cec49d817e8063) (q (ReplayFast.packedGroup 5 0x60008003000a15ec52c400594b200140008003085a007c52885511291001652c8001003e2944001842d035e053c52c80030002007c52b8007010e27f4528800500421bfc529800914be002c00684df05b610b41ae82b5080217ec0888324801b000c00086ff000a001c00f842d0012295c010808713fa297c00584df14a60b6c528835d0e6a10042fd89590142028c1a083f90c02004a005c01f14a2021c00187b514aa002c2ee8925005d00260018001003e10b452982db000e021c37f8a5714a215441ae800909be10040498983147100260008003085a007c528835d0856148452982db033a1544005805501ce094c13180c0800f29640018001003e29442a881af06ba0d2c2168a530012137c1fb85fb14b6001c2ff40098c7a001452a80030002007c5288551035e0d741a58a5305b6295c0048121001a0004003800f0aa5003639a8a5a80131ed401b80030002007c21685dd14a215440d7835d06961b9c27b8a5305b61fdc37f8009000e296c012844701ca06ca004c43d001e296c4d186b714c624cc51581850a86074c0974007853a268c499844900c1001652c800100061bfc2168a53020a0014063800a800b295c000800314a610b40258009053a280c00f8a51020e296c49989c080071b9c00080030afe2962001c001003e29440d782bd00022964001862914b5000e0008a5914a6000c16e80a10eba007c003800314a6294452c82d7108626fa001c01f00060014006800114b224cc4ff835d137229444d186b702ca144403989db060220944e0803d053a13ec00785b5137d00360008a5714b2007c0088a50800f0014499800313fe000452c835d1372007c528857513461adc0b285c903ca28c451789d913b6004452b860b104a0c04016803c800b000452c80170002001452a82b5003e294452c840100ce15441ae886914a60b4400184f713fe001c00a8a570c1600844ac83f107d60fe42f980a310b20f443ae849300ae042400640178c52296a00ac2b50802019c2a8835d10d20d640e58169137e0efc4e184350e06003652485aa800f000c4ff8a5514b2100452982d100020d7431e85750fee0c144ac85c90f020fd452b83f9030a182c01081568007000400f8a51035e0af400389b914b20034043801f14a200540438a591266001400389b90052295c4fe80010042003411f87b50bba007c528835d060206bc2a88a5305a218f420082b510d2010c0118067075a0f9c04e83c1014601ac1fc875d0446029442189bf0bfe0a9414e822710ae11a448a81830006061409a8141102e2014476401580160f0404040078002001452a82b5003e294452c840100ce) (ReplayFast.packedGroup 0 0x809914b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040010000000a000a000000000000080008000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040010000000a000a000000000000080008000000820000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040010000000a000a000000000000080008000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 87, 103, 157, 159, 173, 175, 204, 218, 230, 235] 0x840040010000000a000a000000000000080008000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
