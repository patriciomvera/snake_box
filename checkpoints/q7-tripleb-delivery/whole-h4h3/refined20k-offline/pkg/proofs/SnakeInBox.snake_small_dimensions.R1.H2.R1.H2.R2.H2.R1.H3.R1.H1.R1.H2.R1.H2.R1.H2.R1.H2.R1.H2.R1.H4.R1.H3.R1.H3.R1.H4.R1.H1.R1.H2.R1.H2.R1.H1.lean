import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10216d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x154878)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f4768bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1181dd)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x152874)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x107131) (leaf 0x1ce39471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bf)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235469895)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee62a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b7)) (leaf 0x202304588a1)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x420740c815)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x10915f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153876)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e23bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10e1c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x151872)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846e8d1)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10c16d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ee37c6b857)) (.fork (leaf 0x105175) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x102139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1816fb2a8)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141d9)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a6ed2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642a819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1b23542c855)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e72a2)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bb)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12e25449883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a17b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234466891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11519b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x117195) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17def42a6)) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1578fe)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1181c5)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x173ee02a0)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10a16d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c63857)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18ff1862e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a23344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x106605262))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1528f4)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c23827) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x63e)) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3a473867)) (.fork (leaf 0x13625c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(finish h)⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15687c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10416f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc56831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x176ee65ca)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61d439863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0x121892))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x10617b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220430841) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1538f6)) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f87d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15787e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1518f2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc35863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be35c4b857)) (.fork (leaf 0x108175) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b5)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181d9)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043c861) (leaf 0x107607262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10d1c7)) (.fork (leaf 0xde19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1131e9)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x16a2cc51833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1887092ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c16f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1776e75cc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x104131) (leaf 0x1ce394718a3)) (.fork (leaf 0x15626c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2bd)) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625449883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354648c5)) (.fork (leaf 0x10218428821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e6f52a6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043f861) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a045224493926224d417b44918ada123e1d183a105d112062bf87b488df2de45b88465088a0ba4236c2cd068511965b8844500fa03da231cb71088a020407b439987320e5c17443b1925e0ec2230c37106ee0be222dd04320a50d6e1ad8e7a88a70d6c73c443d86b639da21dc35b1ce90c961928d8e88670c946c6442d864a362a214c3251b1110961928d86865b0cb46c04421865a35fa20fc32d1af910761968d7a88330cb46bc43318662358a20bc3311ac110561988d5e88270cc46ae440d8662356a204c3691a0110161b48cfe88070da467e43f786d233ea1f4c33719bd0cfe19f8cce87c70cfc666435186a233021b5c351197d0cbe658836b065e328a1f0c36b193d0f6e5b7889487af2dbc34143d396d619aa1dfcb6b0c350b665b482d885af2da416b418596da06120b3cb6902cd015e5b68056877b21d45be43bb912229ba1dbc945076327ac4e043af8d46202a1cfc39f05d10eb6289851f16fe0eae37b8768872b1b2c3668b8c86db3a3c4498e9086b739bc0008e70867b01f403c4339945628b417b409b8d02026c5bb43319aae0c046ac432d9aea35dc0c1c7030e0a2ddc0c18b7e865735945e08d66864f36440d88d92864b360c1828d84820b34ac082400b801634f4695832700160d7c1b48d3d064a33c46808d13001634fc68d8d24864f34145dd8d06864b34ac6738bb119d1002e1b6832b06d2340c1af8cf506b6339419f8cd5067a0c9c196833106720c940059051209e3192005c00b18e50c961928c8086730ce4645433186623262196c32d19510c9e1938cb8867b0cf4663432b86d20d7c19b833f06a2345c68c8d071a0233c46798ce919c2333c6608395065e0cac6508ca3193a32440bc8c8e872b32c465686b086db346c694436b86d6323417e8c8e86d70cac648436999ee0c0c67c435f866e0d6c671433786be0da419b832f065632cc65a8cad1942328c64e8c9102e6323a1b4c35119850d7e19f8cd086b70d6c1a8833d19890d6e19f8cd286a332ec0018cbc867f332417f8cca867b0c9c19b8cb6864f0cb41938ca6865b0cc41968c9686630ce41988c8886730ce419e904f209a318a19ec00b18e10ce61928c7e866f0c9c1978ca4864f0cb41938c94865b0cc41968c8686630cc419b904d2096318219bc00b18dd0cc61928c7c865f0c9c1958c92864f0cb41938c84865b0cb4197904b2092317a197c00b18d90cb61928c7a86570c9c641832b065a411c8228c5a865b002c634432b864a31da193c327065641248238c5c8657002c635432798f20c965b68c7480172da463340098012301400543218012300c005431d80123004005430980122ffc005430780122fdc005400780122f6c0054005800a2e740034305800a2e6c0034303800a2e640034003800a2e5c003400180022e54001430180022e4c00142ff80022e4400142fd80022e3c00142fb96de2dac5c442f996da2da45c342f796d62dbc5c242e996d22db45c142e596c6002a170cb6100150b7e5ac800a85b72d5c00542d595fa002a167cafb00150b2e503800a858b281400542c39402002a160c8ab000d0afe4548006857b229c00342bb9146001a15cc8a1000d0ade44f80068567227400342b19136001a157c85b00050aa642b8002854b2154001429f90a6000a14ec84d00050a6e424800a8533211c005428b8e2e001a144c715000d0a1e387800684a31c34003424f8e12001a122c6d50005090e34b800684831a5400342338d1e001a113c68d000d0876345800684371a2400341ff8d0e001a0fec65b000507be32c800283c7195c00141a78caa000a0cec6510005066e32680028333192c00341978c92001a0cac647000d064e322800683231904003418f8c7e001a0c6c63d000d062e31d8006830f183c00141798c0e000a0b9c605000505c600386030009059600386010009057e00385ff0009057600385fd0009056e00385fb0009056600385f90009055e00185f70001055600185f50001051e00185f3000104fe00185f1000104ee00185ef000104e600185ed000104ce00485e7001504c62eb8008825f1754004412d8b9e0022095c5ab001104a62d48008824f169c004411b8a86002208cc5410011044e29f8008822314ec004410f88de0022086c309000904261838004820f0c14002410386060012079c301000903c617f800481df0bf400240ed85f60012074c2f90009034e17b800481730b1400040b78586000205ac2c1000102ce15e800081630aec00040af856e0002056c2b3001102ae158800881530abc00440a7833a0012052c19b0009028e0cc80048143065c002409f832a001204ec193000902660c8800481230634002408d83160012045c15f0001021e0ae8000810b0564000408382ae000203bc155000101d605b800480e702d4002407181660012036c0b1000901ae057800480d302b4002406781560012032c0a90009018e053800480c30294002405f80e6000202dc07100010156036800480a301ac002404980d20012023c067000900ae0308004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2df2383ca4916f91c165258b7c8e070c845b246f396322e02378c00916cd1bbe5888b808dcf1ed45ba46d594822df232ecb1b1701176658b8b808adf2c4c5c044bd8ade2e0225bc2ff0cb9105600485d8880712dc25e8b8a86a30c043cb82170db21bec5bb40c3882a030c6a58d4d1a86350468d8b71027a34ac6988d1f06a234143528d068187100c69586d516e2346c68f83511a0a030c68346e5851e09c2191c32306520ba236fcb7f0b3e2dfc0c083688dbb370c3b98dc487571dbc1d546db894e093c3b882fa8d171a2c6574403880634d233bc677202d1b5e33b90148dab100c69b466b8cd6336a330c66119d51b4e5bc803b00aa0d12368cee306f23b92366c3030cce268434c46cb9c2e1fa470c40f196f20d0c07883448d831dfc10482fb000a0be235ace550526394a358ce251c4e385c70c8e0b17b2380a357c7d316ed0d1e1a38b788d5b2dc407b8bb501e91aae17984b28d2f2de41a58ba1068d1a56562864e8d2703642e082708d232ba430a8aac8d1f2dc407f8ba101f51a362cf82248a3b14740d284ea8c3f1c9439582f685270a4c5bb883e8c2309dc13344ad84ee099c202c221043e0ba21fec7010ec10fa639c873b05ed0dfe2568b7e86d3149430f435f85fa184219bc7350e5e0bda198cb750f7a306c3dc432d927624dc17b432b87fa0fe45c543259dc60dfc7724105938a31244e0400b86561a34192832d067e35cc198840507d2002c19b835f06d2354c6a08d551a0a346c0828d051a82335c06f8b70820b337c67981051a0e350c67486ae820b34046778cff1a2a34940828d3887d30fa46878d1b1a45101668d84051a4a34ec0058d548d1b0c9c6ce432b9b5e36b4346832b1b3d1a3619f8d6f084210cc20bc3271b350cfe20b868d080634ec19f84051a4d1a366a884031a6a34ac6a78d43177e3502201c33f1a36348a1a8c32f1a150cfe19783e91a210cbe201868d0d1e0cfc1a8868b065d1a3e3358cdc8d1b1984676468b995618dc65646899cc2001c73146879d3a001474f46839d56233c75646819ede27f47b8467d96f23fa427e8fea8cef2df48098619202119d681983212069102681d8009207910161f48d15081219841af8cf087d3101433a866b07d119d63308cee8cd7335c5ba8cd90a3e2dc21b6ce9106da2dfc17a8e8e844b08945bb46698a620bdc45f89c08ccb2ddc380882b0fb51986673809b19d1196e76e8ef11de63b8c7728ed717d63b3a299cb770e0220ac299465996f60e3416683d08caf0bec18182f88cab2e04592878916310ac65be82b90562290231cc639160215da329c9211719194647f89090c56193417d89191719193648b864c8c9f2ad46238aae8c9b247417d464b958a2aca324c18301361f3c1124387870e2de2283c50705ed191e7e384bb1f9119163b2824f03320bea321cb7d148e30dc5244243844e090c35c46418f662dd2105c20b1715093e3b0824f0ec918fe1c4838305f118f641b86fb0ec10e7e04782f887370e6c1cf422f845e2dda31dcaaf184e2ada31cc61916f915ce2b98b808c4b20c435b40ed87d603b41f8461f85e612a230ec1af09ea073a30dca15142e0bda30ccb3516e913c627684f11715185e0bf82248c2b230446382f685970b2c14c82e51719183e06280c905d11836242848305d1182e35d821b0d6d182623083448c0f257c5bd460594862df2301caef0ec118067e38a851f9117fe4ce89a105f517f65568a1916f917ee14a85f98342140a0e8c74103a22f240e545f789662f0c25645f593ca27c45c6423f9c2e08fc70c4531929e14c2017c02f16e117ce80c85a3203517c63b48c070ecd17be5118a2105ed145e37d85168bdb37246ef45eb93e627322f4cc090d81179e4b38b7a8ac32ddc41b86790f4615822aecb3d0ab917965398c3b14ed0eb628e83ac8bc707fc11986bc86133fec1848ffc8bc31bdc17d45df97a6099a200cf3508023cda2eec38f0ae5176e7838f1c8baf3df41838f7e8bab2ba455c45b9a03a16e22e9c4730ad9173e5f785748b7b1f745bb431d863a409a2dcc31d204916d653f8a7d1719146e38d86fd0a35150e41b88311086150c5bb45af94ea2dfa111cb7704462dd43f187dc8b5b2d0c41a8b668b572dfc5388c5914e916a63948ab48ac315845bb45a78f1a1b622ccc9091816241a18ed021063a408a2c7c70114dd15fe3d387a505ed15865a487010fa515765a28b8c8a8b1e8c3d082f68a87085c13245418e422ae2143c241050e0bea29fc76118461d8a29ec89316fd14ee44488fe846f385c11b8e188a7312bc5f184b08a672ddc3cf8b490fa514c64a682f68a5b0c742d645278ae22e02291c313061a0ba228fc0810cd22dea263c31f098d145e28a85170ec1146e18087950dbe1b62287c181095114365c087950a172c9c58945078dfa1d82282c3010dbe1c9436c450384de2f5c134450187fe0fec17c44ff97022c7c59c84e289e7205440b8b8c89df240c61d890689c72c645c044db944e28a417b44d797021e5461682f7144e2c6a269c8c915c223fa267c4730b2e15b2265c991132a0bea264cb7908ca11bc263c31705d112fe37e8a290db112e6333846316f5129e3b58c1f0ec912962cb85990fb1121e2398b7f090e2df45998498894719a45b880ff026f04d409b82f889432cdc5938574893b166c2b6449990de)) (q (ReplayFast.packedGroup 6 0x1ba417d42bd8e0e0af4302408196f602041e94835901e1ca440548338ce61f942de8c210e89204e5068812905f03343fa482195022a0c17d447988f211cc5be881d964a15ba040c08116e108be5bb822d176608ba40dc729158a2ae2409c8670f01202616682c690070bc41634083810a020c2b641f383e607dc280480182f61c5a3ffc47d08f60ba20e5c1cb178e07323fec1f303ee0be206cc0d908b210ba3fac28d04ee068413845f78bee2dfa30cc61916f91a5639486948fe72e045918a130add1fc601981bf0e191fbe34d84b68fd7286c50e82f68fbb22243a047db919a2702223cb7913ae111c5bd47d993ae2de45b884f5007a0d123ebcf431e8a10047948f0b1e291f565b880ff17561c3a3e9cb7f0b3e05fc25447d180fe03ea360cf111e551a1e7748efe8d0b3afc769441f9d7e3b621fbc3f7083d1a0e70e8e308cfb387471b446788ce381a33bcdf11c0d19d66f88e0c884b10946ef4327864e36ea336cda31b7519ae1938db48cc3368c6da46578cae1a1c70f465788ce1a0c704446788ce19f46f94467884a19d46f04425883210946e54419864e10646db433d85fe004c1cc833c864f10341938da4805b003c00682fd009e148c016407985fe031403e821500f10e264fe846687070e2448d89250706195a310c77904021b022d3c72d141e0c0437e86e30b4d172642286848b8f211433645a5908a18822c2caf7152d14d65af889888d72d7443c42ad96ba206a155c2ad05550176156805c88d311ac23442dd88d60b72108c535042105b629a816c80b314d402c43e18b4a1612151c5c90545083e2e4820e831317240c441698b8e05a2197c32f1a620f843358d48881b0cbc20686611a650c2618486768d131a2433b47cd9f8a3f623e3cfc31fb11f0e7e28fd68f833f0c7eb47bf9f323eba3decf991f591eee7ad843c8f733ccc7a447b79e623d223dacf331e8d1ece7988f468f5b3c1c78f47ab9dbe3bd23d4cee11de91e8e7708ef68f430db4765435b9c7a0d6a3cece3f06b51e6e70a8e288f2f3854715400b8016375a36bc00b1ba90cbe36b832f1a191b5e6848d20881340ac2044433a0521022210d02b205d105e814902e8187030c6df43e3818636f2005c0c30016370219fc3e31b4d030e36b841708661084061833f1ae11b5e1f18daa8d6b0f8c6d44409a05a102218ed01f063919de80686768d17402436b43099fce0c22344cfe50611114e7f184528d033f84229443d9eda10f221dcf6b0875175e7b485d70d023dda2ebc5d71f090db6746836c885b3a2c21644299d0e10a220fce83083d0d6e728835a883b393c20e44139c96104a1fbce4707ed1a1e70286839bde19f66ee86759b8e10966d98419864e3682206cd4707c10c9e3358327084a10646b48d4508190c9e1938d948cd734bc330cd091a390dae64e836a88b7326c1b5440988b6102433a903888131024820445b88b6198433a90368cc3102481f430986123fe433e8ff086130c24801445388a63fdc33e8fee88a70c24800443d887a1a047bd443d8bae3e2221dc43b0d023de221dc5d71f0d0db621d843d06da3a6a21ec6871d5110ee3418eb6885b10b421d836d1d3110ee3438ea6885b1a0c75a4429885210b41b68e96885b1a1c75244298d063aca20fc41f08520db474a44298d0e3a8a20fc6831d610d6e1ad841f0d6a397a20fc6891cd91076229841d0d6a397220ec6891cd5104e21e84130d6a396a209c6891cd10fde21d83f70d6a39621fbc6891ccd0f8e1f1842d018635b420f43e3864e36621f0c3e1085210742098d6a87c30c9c6cb436b87ee198433583e306d60f8434546ed8dda2dd2329c03f16e111e623c8b7f14222df2328ca1d0dc61e5415a43419ec23d7c1a08f5f088e3d821a0c9d716f503e63f087e50fce1f8c328888505f618ac481864d0ca503de5bc8b71007a03e407b8341175218fa14dc8290d760a6c3b144919702165424847939702166c2484781800222fc445885c8ef706bc30846ab96fe16543554603809a18dc30145ad85fe01f41c8807882c30c040da817d02c1002600485ac8447085c11142a185260a821d2cb81074a12723bbcb81164a286c58944bf860212fa267c4cf17011dd63bc82011a86350436486c1028a2dc23b9c3f117c60fca036c06d00c20fba3b5c06300e60fba3afc3f5175e0fba3aec9c3182a272a3adc267179609aa2bbcb750f7a30343dd4571970215dc5eb85708a3728a428d45758aea2e022b6c56d17011d5e2bb8b80895312a45bf47558fb62dda3a9c7d716ed1d463dc8b748e9f1edc5ba474d8f7a2dd23a2c7d916ed1d0e3ea8b7687930f245bd47418002217239eca4516f91c9e5388b7e8e4729e45bf471f94e62dfa38dca6f16fd174653b8b7e86430c842e840fb81f62dc234cc3030d311c664b08b7a830b060c0c242c780020b1a1ebc09b07ad1c5e180816087970f2c5bd43cd879a2dea1e8c3d116f511c61838470879f0f3c5bd4715860a1c62389c2ff00f103d607a8b7081ff03fc5b8471181ee2dc2387c0f916e103f607e8b7086870d0c5bc470d85fa00b2385c34116f10c2e002830a8db312ac5bf44b389662dfa258c4b116fd12be2578b7e80df000c03742b586021b62114c22916ed08ae1158b76800f001c15a422d845a2dda1a5c34b16f10d261a48b78868b0d145bc4709948e) (q (ReplayFast.packedGroup 6 0x80c103832a93bb232c2bf49db85261d524ecca0b168e2c724e9c6ed16f927467678eef1d761a124e6cb79007a13e41a1478b8d3a21aa10cc78b04322dda034c71100d21c3a24ecb81042e1272100cdc31b8a080410482f8937f117c04b83ea937b073404e81ce93771aec60786be93732de4168834a92d3060c380837e92cf18d435d4965871a0bc4404410d821a0be2428c83110a12466461866a881b0cbc20689191a5522865bc870b17ce0d22335c9f30d46270220dc44713fa106c4e5442585a62de21b5c9691b622dc41b58d1b0cd617b44a884248f77259c450434186821eea2ebc3410bad1ad64b486b487ef22b41fb4429915a10a2216c8ad08591e8645687a087c725a41f1433f92d20cfa193c96512d20c9a061c9690185119e4b4896508cd26de4b289690cd5195e4b289690cae38c24b5c96912ca109220cc96912ca1062206c96912ca1032197c96912ca0cba344c9670d110c264b3830888a7259c229468192ce1a023dfc96b0f7d1ef64b587bc88770d0421d443d86823d7421e49b592d63e524d8c96b1f2d26be34e894f138126b617883ea935706d40dc82e8935309b45de826e838307040e182e893431cdc348499f8d6237ac6fa499d95762b045c647f98ff61fe417d499b96fe0bec41088850b5d26661b984711715250613b81af039914f6418873310150bd617a853c927f24fc4a082f6932f3b8c1c18ee4932b18d457788fe80732de41bb80390691264e5718b7e8a3f147c5ba4991862a0c6c174498f97021e7c5a586ee93171e7c5bb498994162084383498783762616146826c93073f4c7ea86011f663eea4c0cfc708923f224bfca130cb90dce1b983751715188e311861306bd25f63c4879116ee0864146826e92f70c7434585b912c525e63a18c290d5d1e2e3c58b748ea71f94339875292e32a142628b7e8f9315bc3e4865c92df1a943ea496d901e2dd236bc8670c09002e4b486d7001623846d8400b87c6002a4b5cf8b08fe3e324b4cd6516fa1bb46b3496795d23fca4b2c36b16e122b64568b7886830d045bc4963a06210224b0c69d0cf212da4afc0bf052a23424aec1af12b3144c275495793e624324aacb71019209dc018871092a31b746cf494b96fe0bcc28984a892931bd43bc8768926b06b448841ef83de069c35b4045808a00bc386436986d22dfa224ca9315220bea21fc43f08922e2a496c1bb037a2aba227c44f085d24ae22384370eb917ee05f85fa81ff01b43b580fe9253026c33f83ee924f2d2450f8b1c923b0bdc19b875f8d4218bc1af45298a52145455b43fb85d60fec3af49199a8604f46a046c78d8e17421a8c2f70dc60cdc5ba82f70c360d42067c0cf019a270a48bc69d0d420bda48ac2f70bde1bfc282404f809e2442489ca1316392446018870c82f3111c21b89c882e705e40b986b6921f1af40c586b690eb2ddc3398874857f0afc15d8718921b2ba431a83371089010e01780430e1923f628a84ea91f307b40f484b091ef2ba431a88fe91eb0bbc16348f3859a2de2044c0350e1901ee044807a8d8f0ae438d46c58d8e1b145c648f184ee06bc13448ef895212c417580a505f123b65bb8b4910ad0dee1bd82f891d7165c2bc48ab851a22aa474c21d04821ae240ac31b062a234a0ffc23303fe1ae23f0cb750fca199c473457796ea20543f0857691cf2dd43a78c170ea10cbe68d832e91cb2c945ba445b80fe1ff21b5c45b007e0daa471cec31dad03ee7e38a931f91011e07d80470e2123866e181fb1b89104679a84111e6d237e7d28fba831b0ff4380818c91bb370c3bf8dc491b737b46fa48d9960e2ab246bc29504d117fe79a85ff1e6d235617884a891a7084c10a82e891a309dc0d082689193370c3bc8dc484f7385c3fc8e1884eb09ec13a8b8a918f1c0457183fd031b06343b448bd93fa13bc31548af8fc222ba459c8b316fd22ee4fe89030c69215e5bb87e310ad22e628f8710916f350c6a0814502960be245ac2b505ed22ce17885f691630bf420248af8fce2e32389cf2d1e8501ee03d87128c8b05740ac818f0c8922b673e82d31cfd22ae0dd82649107220c48448a98c3e2aba453cfa9114b3efc7e948a391222b8448448a18d121a0418e868b082e16e4219489f95ce1bc244ec18f032e1ae22fdc2770bf5226e10b8b7710e2304c11148998fca0bea44ac1830951224e14b8b8a911b37d470548818c5a2ba448148798cc612da43ac7e50e8921ce4fc867f0c6a1ada135c265179209aa438cb770dea1f8c3aa486d851609443aa4223842e088c5bb486b8cf612da284c50909d521a639b861090cb09d4142850284471bd4111483396ee1c0433f8b530d5d1b7e491891f17190ef627786de819720cc5bb40c7818e032c17442d3877a0b4c5bd486395b22aec55b486190d21e0242fcb7909ea217601e834290b70bdc398835e90b316542d086ee90af1be43aa482f842e20ba42ac09b01261ada429c2f513120faa428c80f109f1c74405484d81e21ff40e7484b8136042c35b414d829e05345c5484995de0ff2398c7310e5a0bda0d5c1ab05d1211e04d80970d6d030622c80c1085d17962f28b7e908b23fc48182b30c891fb633987ed0e8511fe5178b8108fe28945bf48438e662ba455646df96fe06042cf86df120e240c17a8529095120fe04782289077087412086bc87a7) (ReplayFast.packedGroup 6 0x51c31a8b5c976b285c57e48db9c4a1ac436588da93b709a42ef89da97632c945ba44c3898625c417c4af9888e10e422289c312722dea4c3c62d15f122ae4c38bb711552ebe13d8b74975b18d4418824e97573b8c4928ee49753388c6f58676940f25c4503487390e620da393c8c50c6623fa27bc4f716f11c6e5bf871b18a21c9a1bdc8370e021f7a192cee31dca0c941bd47718c5a1dc43b24ba7888e217a5d2c79110a1281e2618a06896702642594ba18cf61ada5cfc62f16852e76147822497372dfc0c08a2e972323345c84b998f2a1e6417b4b9792262df2369c44d0da52e5637d82b497271e24493433d867a2dfa5c8c6a1167d2e3e57a84cd15690ec646183b0867b149419e4b8997022d343774b879702284c5a048ad9c860a0472040c3915a030c5c28db88187030c6e84b859b8637145e88db097073bec77c8393127a2dea5b9cb75164a1b9a45ac7eb11691b3e36a8c510c09091636486cf05f5078e0f1824505ed152630c85490de52dbe5098b7c8a1f19fc487433d96fe165c28740bb81760cf234dc69b0d3e0bda5b6c1f903ea2e2a5b5c013001e2dfc3ff859702fe0dfa5b4cab7184a2ab25b3cd9f0cda37346e788e11b6219825b2c0cd04ee177a5b1c2930c6a1d922efc5df04d11bc65a786f096c32d243c48b2512252d7e352853113812d7619b876096b718d45a14b5995d215025abcae30a7d2d465bf870115c61c6a5a6c39312722dea49fc93f15952d0e41b83fc968324e44544b3f928a27bc4e04b3b95c615024d8c267177209b2454cb2313611e6e56288a88f2f1e6c3cb8e171c32383c7018bd91c012ce62df860d0ad929565be8b250c090b6e30282db0e1126c65c0856f186219723f6c197031e1afa3dfca5516ee16d44108a5b0fd91ef65be85b5171a2ca439e434186821efa21ec43d0f7d10a621e87bc8827104c21443e387c63742456c0c31ba51efe4d887be885b26c47d5436d885a22b41b68ecc966f10b4764443b885a3b1a06ecf590875036e06d80dc85030a045b848ef91de2dfa57fc15b15fd2c0e30d8b02959705545654b35827e04e44668a76884b055c5158615084a1d0244dc21911352bee0aa8afa87770eec5bf497f92fe2e023a9c75316ed013e05e804e9177115445d48bd88aa22f2434c73310d1214e2d0885290c32834430482f8b8220ba56bc78f0cc61fba3f8c31f0fe129165048b7c893312645be433d801a0cf22c0c6190b01160e30c8582922b055c48a4935809a2b5a1cbc47b072d1e2e18b847512c919c64a3878a8c8f3f1c7e48647148912ae064893482131e1c32f8671096d03a65bf80e9021212aa598c78f0cde197c3f74813926e204a16bc2d305ad21de1698b6b10ed19b635a866c965b0a4c41685028fa31f445b8497992f22dda595c8cd11960bda1a8c35116e92c7e59385d896372d2c2ec4b1988ea11dc1744b178f2215ba58ac47316fd2c4e7ab843a96232e04516850c961f18d43b04aff95fe2df2585c0530e192c1627d832096070bdc19b86fb0f0a2bf2580c82b1089037606e82e895ff2084374873c95fb1b8c15a4afb827e24c44478aca921b23dc444890c95f31dc43b3470396621c0a57bc293118d28963c48a2481fb03f45db80f48c832dd432086e694e729cc5be4915828e04ec3c2891495e3034406a82e895cf186c31d4add86821ef256dcebb1d852b5e05e81a312212b565648387171525ae20c896b0bda23846d84ad389ea0dcc51f42d985a60b624daca0915c2206a4c1cf3f0baf26d47a985d692c7008400f88b716e11f365be8f9b1f4a3f043e68689063a258c2dc868b13061a02568c8c313e62702566cb2d0e050e1e77183871dc92b2e30d88670e812b267728ee3070a2de2561cee317d63b922bac93d0ae92afe0828575871e2dea25ecb81097a2fc42ba4abd93e62a9e31a8902910727ac4414aa393e61ada550c1d51746074a54fc72f15c6288c55a4a9794c60bdc46589c087772b841dd4a79835206b41744a7795c629d619b8aac94e71bac56286048c8330a43204a71820e0be2537cb771c021b2c533ce0b1c4110365b88d1b0819229e34089b1114d08fe19c88cb0e8108de11f8237171503be25480ef096129965ba87e311cd298e4a1894705ed0e5e1cb88f5859a0c3447a498996fa2c944c44a5f96e202fc08a87d494a7070c006831f0066291a526c03306851ac671386b11c02382a132c26d176e0992525cb7f141620842e84a4988ea200a523c2e90c1e1c32522c4c11715185e5bb859f0c2d290e70b87f91c31290613b81ce8cd319a44e04a3f96f20d1c5ee8344817702ec05e82e88da711045c540f181e21b4c17c4a3d888e271a51ac9b11f5128ce16882f894632f741e64a2f96fe14542544a2996fe145425844c389862a145bf4a278d521a9c17b46ed96fa1bb436a4a2596962c7250dc3f117be0fba169c2d316f128665bd83d117560f2a472c8e516f9280e5018b7c8e3f2dfc3918c1f0e3d147e28f8b70942313d44fb4a078892000c17c4a058f222c9c58e4a038e7a30643824a018f3e2d2458e49ff8006102c17c49f7807a0732304cb79062218224f8c17d095114ce04d80970a6526fe22f89be93db2dfc0ba871701420dfa4dfc9bf07d6026c29949e7964a2c724f1c3b713d619a6462866893bb2de4222885e840f27043ed89dc8407)))) (q (q (ReplayFast.packedGroup 6 0x152220ac2f107dd0f565c08595157e2ce2070c9f312cd023604680e108fe11d434a8b7c81c3023407080c904b6095413186a516ea01cc20a83d5174a15b220ac617174a1242039c82d0f0620d2028c07300a229c21efc45d0829041e33c88be81c30234352859f13162ddc416883516e902360468bdf16e90236039824904c2023423f8475124e1ccc327408d819a1a94130824904c6095412d80c501920384071871716fa01cc0838b79011a01cc05f825b04aa098435283df05e2183c4f9861702ea20b417c814b0c6a1aea046cbed05f226f40ba84fd09ea183c509808d16f62594467863a924f038c0708be1039a26f40e780f1010a02dc307447588ee11d43074091937a02943998b8f156a2b8c5f386d8811b2df450980a5164624e404881d513a602343218b7506fe2964502409181460244117837f0f3e249a5f6c049039e187427e8a130e66193a052c0a5014207525f4c60b178d2f9e048808d03a9041e079810716f222841a4870b119e13f4509863a8e2f2e043ff856d0aea2b420bac17502c61c5a5efc5a10b2a167c5bb8bdf0b2a2e045098b7c97bf19545be4b1f970224e458f498b8b2a167c4c58b808ea32b0c76745f38be61d445bf901916aa406a2f9c5f316ed1d4680c85a120351ac670886b08dcf2e0450f86f2847b1fa411e8b76850f1b9c143875097bb376410c8dda933f2ddc7018e0f133d2ece2e1877a973b012417c437780760ddc51f48c5946a3efa45fc8bf118a0bda526c44514992a565be8a810e0906ae0d981aa94cf1c8455a46838d060fda03cc095072201e24f8c3f317660fd241fc59b107d08e670b82391c31269e06681a104ee25f24d2c23d1bd638646fa8a6693470a3c0d78277017e16fc138492b93ea227a206c40d115b34143528d0690ff37dc7058ba88f931f2438f816516fe05744108b7c8bbb166c2ee4879865a1d7242cc0971739214e21d8eda90670ba404a83ea8f9322145bf47c58f1a1e3c17b479d96fe1ffc17989f082c31ffc0b047818b5e30f42e846ef96ee20dc41946b39dc618fc7724585812e10922a2c4131c4238d2113c22717ba29d44a785450b0a2dc22a2c22714ea151434e4585819a10aa2b1c56b0ac6099a2a2cae9155a1cd4113858516ee29d439b8b690c762dc413b8545129e2f843598b75129e09dc3318879164e2c743e2874f13a6073401e8b788d672dec5bc803d08c625822e4c38d05d116161138a75129e2ba455687350e6e210c5ee842b16ea2e644a78b7116ca17042b78b2516f9021e04382248857245c5684427937a03da212c3eb17da0fb2211c87f0ddd104e456841287ef22b41fb441d915a10721ebc8ad0f390d6e456835a85bf2dfc5a48b50844f18d44f98a2b0c762f845748b69108605540ab89a1129a04fc2158b7104ee214c52081cd137a274c1eb822702ae04fc515884313e618ec5748b6902aa26842158b7107ae09dc5f08853039a274c4de8a4105bd089e5bf878116f210e411343d7819a2d7a16fcb7916e209dc04d89f317c22534515822708722fbc03480f11112109c211422796f22dc413b863513e62f844a68a2b02aa2ba43ae8ad117aa1acc3c0870f0e2201a4024851f05f200145f38be905a603cc081842516f62df444489cf16462aec38c873d044e0b7c31089a3134a269c2c285c9152a0f5c12887c90ec60784281485396e200f45bc442385ea108c1f5885316ea21642ca887f985a1972215c87f085627cc4a6844713962dc421c8b7890ff25345bd887f12562dc243fc87f16e200f45bc487f96f627cc515863b17c22ba45b4815502ae268409f887f17be2dea43fcb5f16e209dc5208069137a1f5402482f917d110ae31a89f3145618ec5f08ae916d2210c0aa81571342253409f8b7104ee2fdc5b8842b007a2de2215c94d145618ec4f98bef053a21fc5b88843019a2ba45b482770c6a2f840aa815713422f7c520871100d226f4387842b0a3e08645ba850b164e085c28185c10a86088c3038b77022a09144d989ba8857099c21580f097ef2d7c5bc803d14821c4403481cd137a1c3c024851f05f200145f48be705a62df45ba8b230e322c9c5fb89d30526078408a86b904860914310876304a21cf25fbc50304de08643f94be796e22de401e8be697df2f840aa842517dd2fd65bd82f90a020b441e74bef96f218d457488f712160c3c1bc834a97d7185c1098b7697d32de41688be78e1603dc1b88abc97c7167c04783ee97bf28ac31d8be115d22da40aa815713422dc45ef8277019a01a45b880cd04ee18d44f98ae9039e26f402482f916f203c4168830f01ee240a5f0c4fd16f11e063c0888b05a6242c07b4bdf96e2033413b870f007a2de25eec147145a29d25edc73310621d923fccbdb0ff21f8c1174bdb85f61fe43f2822e85c70b8c1634bd995d20cdc55c4bd5888e230c3ae8b7112722f4e2228b7a97a32b8455b4bcd87e20fbc4fe82f512112f2e31b805313e6240a22dc091011a074a06bc0d7009a1c321e8c3d1079a0b4422d4bc98af615f45b64bc793e62112104c03704122902190c57d06412f162df88aa97872ddc41b87010ce625e25e0c6fb0ca129d65748a7487270e4c49e8b7a977f0af414582fa80cf0fd403383ea977b16542d086f2871710d41c5842e8a172e0449c850a97772e044a286ee977300f44a04b5d82ae) (q (ReplayFast.packedGroup 6 0x2f8455a4be597022e6428548a5914a2de25d1c8c3044d2d3e17682c6914b0d2c5d183488f771f0451a88a50f75227e5a7889e97bf28e42f340e79f8e039c7e448839236220a13ec27d039d2f7637f8afc97b7013405e87f0976b1a6c17b863106bd2ec65938b9297430e7421c80cd085d2b5e17b867b15ad2436180890d0c6a27e45d04ba789ba2dc45d384dd0726230c3ae46878d0a1a1a5c4c0cd0d4a2b425c1c39d087203625b9c7850f0e0bda376c6150dd908f670b823d1c31141637e8504952b27e433f86bc90b321645bb40c1873a10e406046db8df60ad21d5c3ab05f618a436d4901910a246c48049e39056202a40dca091035272661089e28fe736c43f94881918627cc4e446458c8a22021ddc3bb16fd281639786fb176927fe5c08595100627de202856c92a31de43b147f38fe625423eec867142a1f72208c8670fb9102e20882f91e6a102c79b49518bda25443e649e382ba05942f245ff9e6a3cdc20889ff0bfd26de0ad815f0bc9262e5be886f15291d06433888b0e81181e4338606920b18a417d42b9857224123bcc7790efe0bea4bdc925117917965bf88210e46179444286f905f5243630a890c92db385c71043bb96a60eea0c5c18b032a1d92486c63513f2182c48640418c6226ea017c02f008109ce139828304d924164828c09121125ae139828504d923963bc81ce915b246c17d468b8c660d422dcc68b0b712266448890090bb167c3738b7e8f9b2f74456896a8be717cc3e6436b915a2f741b547bb8be61eea343cb830d0d1eb65c187ac8bb72e0c2ed4327915a0c9a233c8ad17ba119a3f9c8ad136d195e4568bdd0cad10664568418865f22b419745ed97ba17b2005cbdd0016379c6ff431d8be60c722dcc5f30b711cee5c18f028e532f746f2471797ba378a37bcb831e0917a62f486bc8ddb27e431888fe8083010438646e196fe1bdc54187808c2f1f8c44c402d806a00b21eac9f911ed0e4e5bc843910bd07262f9830912f5039e261830308910186461806081cb00f407a40b18c521dfc5ed406d93a601b2046c2d30d2d01b639e8c530dd901861c9806d00c2098c1308b79062213d44ac406d80c20e4c5be80c904b6098c124826107aa1244509806d13161fcc5de406d96fa096c064826300c21a941308249019a0314046839307aa124450986e1167e183c17980b116ea0184131825b019209841248b7d07260f542488a1301ca0184131825b01921a941308249019a03140468b7d07260f54247849100da00f45bc406d9426039c59f82f3013a07245bc852315f203c403680f481cf18ec5d2866881cb024431d40b18e2e039c07287f301622abc402873b0e72185a058cbe1137a29045bc8523068603c4058806c8e2f2de401e8af901e91b865628729155d19a65f081ce88eb1404494444b8a022dea1eac47500ee0f5422544758e6602445748ab088971ccc5748aac87ab0bcc5098a0918a62e042ca84a915ea1ccc558409191ca2de2030cb7d01920314124826108fe1ffc23a8b810cd2032406287ff170211fc5be8061129e20d45ba4061816602dc00080c9018a1ffc5c0847508fe0e4c5be808d0492098435283e90e2e2cac5bc803d016e02cc5bc8b81000223342bf846d16f6111405c847f00c21b84000857f01ea147c4b68b7280c32e0442e8939128a2dec01c844b06862f8417980910a020f540308a1a90bb20d45ba4717955e2de45f08af910b919a63078301010a1c5c5d88b7911ca19a455748e597c22b144fb47f3964a2dd238bcb81119a14c441a8b748d2b130c36c446d970224e43f9444b8e2e2c945ba406180c20f3a1c9cb7d019a0324062824904c21a944f9839308fe1ffc23a8b811232230c34a8939129e25344e28b7b07d2112c3278b7917c200f40e680850c1e02dc2364393817e03344f98b7d011a096c131824904c21a945c489191186284c1c98939129e25344e28b7b07d2278c2258a0517be2f845628b79007a29044de81f303ee0f44472871717ca2dec3c58ae915592f96307830102fa0bdc31880f500fe0f0c477870b0c7e13ba5efc6a5019a098c12d8b891232253c4a688c316fa284c5ec4b9b8b3e2e6a5c4cb810b2a15b41c98ad0962f18d43058844940b2bd428a8aac93c7230c4f988310c6a182c4ab492793e6230c4e2484b8c6a2ba43b2467d8cee19f4209483597022c9458b471793162ef2334c8050e76185e298856e882b2f94385408d819a0324062825b04c61a940468b810b2a1ffc2b6839315a10f565bc82f908c20b241a4408d96fa02343998a1315d2230c55640e3958a2ad2046c7330119037e2ec8c551711023623a80bf1062023407180df019a032412d825504c61a944f986350d6e212c1ea813b028e055c18084910c1e15fc178841510e6230c38b441596ee167c324822503022ba43b043d5817e20c406689f30d4a18d435b83d502aa069c21543d5906203344f986a50c6a212c04680c9018a096c12a88bf07aa19a41c98415019a1a9405f89f304b6031406488bf07aa19a41c9808d01be038c0828b7d079a20c431a884b10e61e7c30b8a1b0b42284c2a44617819a22fc35280bf106203840a5814513e6038c06f8669020a0e4c574863513e62af447f82b3048a2de41828bf4882b278c5bb86170b3e1054307471793e619ac0828393079a0fbc5be85a10fd6) (ReplayFast.packedGroup 6 0x55411f43d78022003c529436d87ae0db21adc35b06d91e861eb87a088430d6c3d0431d863a108220bc31d082d1bde37b87ac8e531bdc78d47178dee3c621f1c3e30e51030e06187288b47373c38b45a18b422dfc5aa85a316ed278e2e08b829263286c5e6491d96722e0244fcb2b123920e641c889e891711fc2454741941a1d02208c93108210dde1bb8b78939b29345bc49a3842e268a4bbcb9b16fd20fe41f8b7681bf037c5c049758d462e924b0c15f15fd24ae09f8aca91ef2d045c0481985022062244c47f091123a649d8960916f283c5ee48418f0a281229cc841125501b60368b7c83c714e45bf40578c6e015a0b3c9d302cd061e0c381e2805b06b401648a38c521aea32bcd431a8230ec45b43bb96fe1bfc1dd43f78cae0fda2ebcf431e52175a447c90f104121fe4618aac906720ac3c1880a8f030894032822c845308a443f473b93d6228a376c8910dd9194637e865087ab17b433a41d193de245c4e3414796ea016c0a381d116fe287c5a38b270cb907460e88b7f16f2016c5b882ab11860f520e8c14716e22dfc5ba8a1f00b62d1c5938b1d0f321e540e88c44828f051c5ba46cd91860f520a3cb8116f22dfc02d8b71028e0aac46183d48a6f2f845c7849594122df20a3c05b16fe2de45b8803d16fa12540aa8146892b1b345bf8337092a2de457a8445148a2ad45f085368d9b232c57d449596fe2bd45998a09156a2f843668b7f141227bc4e389170dfa12545ef87808d9b111c29bc34f0686233c1ea4147828e10aa297cb7f16a6223c5108b50892f0c345a7449592ea25dc38d43d591220f52207cb7716a619fc41b870112f10fae5b3871687b73bbc39d42bf96e200f413b870e85571704617405b96fa016c57a87331865093e39989e2845330f4710405b80b62e041138b7c83a32de401e8b2b03a21d74350844718260d3a0e8cb79007a2bd45958af9069e2dbc39a8c1282630bd41ed405580aa0fd204ac461069901764c8808880b731442e0805d073a016c24e822716f9016e5bc8c510b82017410b85370b2a2dd457a847f092a125c23d847d01b609ac1468b7104ee2d946178869087200f4629883316c6230c45c870f0e22025445d8ab300b62f8411480f7013e028c0e8412193e623da03ec837081d017602e8b790a6e314462d85c1073a2bd45b880cd04ee10e401e870f0242087c1108c25132231042818803139a291c09881ed00f904861ce85c10b2a15b41138b7c80fb02ac155405d8a6e11ec628847d01b612545bc8c5b16ee17045ba8af516e209dc21c803d11721c44387805b0442101453c8991188212ac61b89cd0c6e00ac09881ed0a5e017402b405b873a170423d847d01b6230c13b8b7d166616541358c530df61d6c149812100fa016c39b83ef07d618d44fe88bb049e211415f824511d21b32090c45902420faa62dc5c116f230bc5b84c5388f611f453c8ac298a32bd45b8827711862e24626836706ba22944eb875c989b230c5bc8b71007a2b4434e86a1182631344de873718322df24d2c5ed000a269410047758bda1dd46e24c4d957a1d7422380f69813350c6a08c09116d109e5bc803d04ee230c5c48c190e6e1cd44618961157a1d746098447084d312e19c8ba2988f23344658b02988b2bd446189f315a21a7435085ef185a2ab2016c0d5005927964e789e51395310e14a8270988326445c14c3f8196215c17d46cd8ce61b3261ec6cb1c051dd66cf8774987700141224c3983aa274c3024c3784ca140c06484048a6f2dfc29b8a1f174530a65bf888505721c8a5aeca7904cd29c65bf8a81110a1c8a1e9c3d30c8514de57a8a7118662df202ec05d0a6d29c63998a7116fa2bd461a499b82e205740b2899a94e32e045ae8b770e6e29c42e08b6516e130567018e21175230a45214a7196f22dfc5b8803d15a2061c34e8c150e5e2cac3ae8c1314e230b261ac8c3183130ce4618c1884fb07d413e4c31885a3efa617c455061e2e824f4c8af13d203e22eec2170bb92d765ae8af516fa230c60c4bdd8f0a2f72456cee31dca2eac4564c2d866e30ae4458994985323742f64c27800212b25aecb7f16fa2dd44b08813066d2b0e307861093a31cec56189d08df70334308440f8df62d72203cf351e6e101c2078b8a85570aac29742b985820ae23bac5ed0f9a1dd46e14c25835a06a41cd8c1714f1107671c841c98473f1c2618fc8906706b40d4883294e3111c1a749ad8b2a0ba424789ac844f230c509822680ab019c02a8a70983f373438b434f869e0d0a60ccab118a62ab25b7cbe116de2ad260bc9911005304e5f08ae716f920ce1cd883291530dc44dc47e39702284c45445ff8bfe260a2f9c3a30fc5175e5898f3f146a175c2f94c118c4237124b0c66312c1303e776873a981b2e0459387990add302e01e8a4098130c14122434f869e1c2a603ca7f14fa20c431a86bb0c162a0e1ca8820891702dc24549618f0e2582185c37106151f8e04983ea8df31be454186e90fc61c52602c5ed1bed300e2f68676873f14041cf4c019d8a3b5a283c3370a0d2ffe776873b1e292fde314876297df370c6e2820106061de2155c2a1055614da1cfc3f507e20b9c1cf4bed96462c72209ce3508252d0e2f68df71c1504361fa806702191ee631b8b4283933cb43dc87d715ba2c4c3e08a351f7e3f4c34081c897cf))) (q (ReplayFast.packedGroup 6 0x802325c7210c9520ee41d85e3178131c608a870e98df284c41a46398b4218e2634cc6916f5021e0458086961b08642d08b0d0ad931b648782fa8bb317645c042e385920b8a57fcb7909ea00f42228609062226f44ee82cd03551a7e2e18afe87930b4c1e446258c5e1a7c3124c6b8f222c9437943458ca60d1209bcb71007a04da634c2cd0791319e12286b88ddb2b843764c6589ea28fa631cae114122da2630c6a318bf27cc0824c4398862ac21e6c3ff0799315601e8b788d6f1adc09e86c2931f13d4605479f928a1e7c62a898e98bb1bac592870698b72dec1c682cd079d315e60f86dd07d5314e24184850ad22b0a259c4b3095130be5048c2e89c7086410b84e298a30bd444883ee989b2e043c48b4909c531163d284be845308a45ba453b93d614ea335c8bf0cd5279e3c889e6938b258417d4047808e14024dccb7906e227cc08289c516f6111c4dc413796e226f409b87d4949707cc1e840bb8a622d82049c09301752766592894513b117862f08a4a8a4f149c5c04c4398ae2aba620cb810b2a1ffc2b84c3d828603d261dcb71088a01a261ac737185f2b8c55a4c258c1e09ac110893e90f32cac43c45f984ee17e23c2c2e90a4628c236dc7850db528c64d58b0a87972dec51883ca91b737d44cf8e1111b524fe13b893e81cb2dc413b80e49843060c380822493372dfc577899a836327ac461889111fd038e0d880e284eb2dc413a87d4982f18545da4c1596e22de401e80691099304e5628aae982307dc4774bf983ee00dc61c4be9904227fc31586ba97bf2e04298856e945f11cc5174bdd937a2e725ddc2190f2218425a3cb81168e2eea5e6c61f15710fc61f889fd11fd2f065ba8b250e9d2b364ea8acc92bb13d44ae4bab835613d427545278b2e149a346cb7703021a321a7c295069d291605e870c80e71a8c039485594162dfa2d6c8550b59224e49c8a448d2f176c3d9437589da0dd434b44f1850a224a1a5c37309e20d2a5d4cb810f22142a5d3cb2b10352c6e5c0879115e72c9c2ec479f97021e7c58d4a2996fe06045144a8382062a0a56bcb7d09832b1450986048977130425d8b8a9507034c36c449393e622fc08241bf89262b5a0dbc1bf036d29be31182f6936b230c4da4a498b262e2a037c14900dd252e5bf8595129527fe53e8a7f150524ee2c983de8a3b13d428e401396fe165400941b7836e0ba240cc455085d19d66f58df50cea2dd22ecc5d918b215ba391cbe1092a2ada373cc1705d11b1e23f8aac8b5f1c8c61085ae8a6f2dfc504896c89bf00f421c870e80b72bd402d405f80be09c20f3cb810f3e2d24373405b89be079c28a805b118630645be42ad855a20620f3cb7900b62dfc26f81a10a6e079c6058b708ccf3bc437b4147974e051a02dc05b127624dc19b463d8c2e199c3a74517819a234202dcb7700b62df20c6cb7716fe1c040c686af0a2e1d5226fc4df16fe2bcc5bb8b5b17521cd4397832c8bfb0884068826a8a2f087436344df9752137c28b893b126e1cc457a84d9118630645be451796ee2ea426f8af5126e24ec39885fd16e224dc49d8731127224f441584dd0a2d17f66198b7c820f20ac35186350c7a041c591451797f227fc17e85170955137e5d48af5126e24ec461833709be2fe42fe44df94de2ea449b893b066e2bd426f85bf186a2df226fcb77175229bc5b884df15ea2df449b893b066e30d226fc93b126e0cdc49c893d04ee137426f8a4913fe30dc17e84ab0526145e19686370a2d29be5d489391701175e7cd87171e5a1edc56e85d690db37d4537405b80b62e1a363c5d10d8e21b417d4ba996ba2ddc5c38b7c973718d45514b8f8d921a623bac6730b7910266958774863b0c742044b8380061dfc1064b67880a1f725b1c6a5017e21ca5aec05b16f92d563bf876296a3101437d4b4f8cf21ada5a0c6350c15016e02d8ba68bd71a8c2f54b398c5613ba06ecf3f01b91f7605f87dc964720c44f98be895ff06bc5b24afb966e3b6a522cb23148919d633a822887fb1cc417b863310560ff2502c9bd05f10e4e5bc8319072527265918a0088671c043634417882e10ca4cdcb7f0e0228124b6cb7f1392266a083c10715450ec61d8896c8317062c17d4ab394de104a4c2cd43048a3502208ca1508211f7613b81a118850ea61978660874f3bc438b40db874e0ea406d8b5c8d270e745594427834226121aec03d08721c4202dc05b0e662bd4619434f880a1a4a02dcb7115ea0d741a7842715ea016c5ba88e90fb9109e5bb8b650e6e230c60c434f96ea2dc413b8af506ba109c5bc8b71007a016c4f788c3069d109e4618b8918321cdc2ef8b7715ea109a565c6170e9d05366a1814d1a812ace2ca856c94a7303c1ed8bab0d0a290c34147dd9082185460c87dd066d0d7626c835c949b1a9c5138731178129165058a00940b2dfc5a988910e35072639481c8934b3cbc7a142059b8608146e243b19c062ddc60a89a517510d762e0805b06ba0ec43528b7104ee2bd462649cb9822370a49fca790a050d9e7e38a071f910d762e088c306ce0d7402d479d9696244a1aec35d13d622944eb89ca8baf3c542eb434f95ea30641a781050e6a1a7430d434f95ea2de455b875d09fa275c1a743d196f611141e840138026003c3ce4161843e004c0b040bb8026005405d47ad827e055c49f423f827e) (q (ReplayFast.packedGroup 6 0x1ccc2ea8ac1180d1f1623f85ab14f6126c24f8b4910b114f60668b70847f2cac17b8ab9147208fa124cb710e662df444787c516f2282444382df16ee2b8c130825b04aa1a9412480bf106200245ba8ba50f222c941bd803d0a7a09040e6881113a620ec3c985ab0ff63082447c7c515c62df4131825b0d4a2e043d8839d071e2dec4618104910f01845b84835919e0c4460c47c596fe01845b841b383662e023d8cb81093a15b45bb870115d51e7e5c085950b9d1e4e41089ff11450ebe40683ae8e8b2e0424e8bf10b9d1c161768808848316842cd86f2837f274c0e5402996ea2dc406689ef0d4a1d144e088cd11962df43828b7f019209045bb802904c6096c3e289d9037e2dc40668b7d0e0a2dfc4f786a50e8a270446588cd0f8a2764504883504822ddc014826304b6166c2e741bf96f606fc18087928e8b09045bb802904c6096c4a283a4882b31545f0841516f11c160308b7083e3012c0fb81f083a700ec0fb81ce8147027c05181d28dc301b4501870517c2072a1bdcbe109ea2ad2120c241017e2dc2120c74516f624bc3d886e10d4a20b433f89ef121e132c3cf8b53131a221c120837a8f3f2dc40308b7e8e8b1d140308b708e8b2df45bf8a0916fe2b8c12d8263005229343a28b7f0e0217423a2cb7f0f3e096c1318029149a1ec43708b7d0d4a2a043a280bf16e11d16416867f0e8a090633f882d0481063e0c789088f3f1ec45be888f0f3e2dfc4ec8b748f3f223c12d8263005229343d88b7d128a1e7c5cb838f11d5223e12d826300522e042cd85ce8483321c4f7824118d91ec63c18b748dc32df4370806116e11b865bf8a090dc1105620a867a8f5f2e042cb85ce8dc31b845bf437186e231d233dcbe118aa0d0a23cc8c3108500a65ba847f00521e443c6878f170211e433d847d08f6183c5b8467b96fe2cac55646718e0a306c384447980521e445c084850906183c5b8402990622dc406280c916fa2b643ff8b7f017e27bc3528029128e2cc433d888f16e2033406480c50d4a11fc5be8ad90ffe1ccc4058b7f13de271c4e08b79088e233c01e84790f621ebc39e870705a62d1a23cc6710b4e2caa014cb7116fa033406480c508f22b643ff8b7f0d4a09845bc803d13de092464b8be101220214014860f016630bc1a1892f1479325e5be8b710192031423c8ad90ffe2dfc23f8733155e2ad45958afd0dc629443218c2f96f62dc40628b7d04c209245bc8445007a30bc5f08c97012130be6178b7c992f0214014860f01660d0a5a3cbe1068511e6306847f17022d1c4a28478916f118464b47398e7222da64bc2d111492b6656c8b808dc32b8c370490b95c221fa2a4c5a10a9102de461890a805302dc01482e8992b08e432b4c6196f614041e54aad8e662b8c55648238c6a2c8a0a2c14500fe03d2282c78d144614121d7c823075d2eb64618c6086bf23341af418b975a062a3fdc09b012e20c43518b9a847b37146e18e171c3208f43fd862099272de427a831106ed0f365bd807f079900de17c87fd006e2902357c0370d5d10ce2198b7e9923182c35d819705f5292e52581ce91ab23545bf4c8f85a62df44108a0b0e79290e521868288f311e45bf491b981e246c7724a43847a290a63ac2d106910b3e47f82cf120d1d565bc803518ea03c40e746af96e203d4356814b01c1174e5bf851308e61aaa0d9c5950ba502260d9831f011108763aa821d0d5d2c3631a82428e8716f45868742991b2e04505883494871b2c5218b77000608e417c4aed96fa2824539400995da0022645c219042e1bba644c0c3081a1ad2518c0c9006628c2643c67f13de20b435186bc990b18d44fc8837190719fc35c493b8b6e24ea5f2c8cb119a2f92640ca1f15c62ad263fc72115c62ad22d7c5af16fd21b610b8b751bd621b20d6c1ad16c92b665098ad898fb06846054a7196fe2b845384269852620ac1344a4d8b422d2c2e747eb8c2e2dd2354c2fb1042221c53d467d96ee3804365867c8d4f1aa435387eb149a253441a4c778b2a0e3c1fd456f871e15ba56ccb25189d278656c8ae5115d277e0eb88ee8b4b13d42638c76877f0efc4ef85a513c1294e5be86eb158a0af238cc7190a3e1c422eac8c30ba9189e53c8610892b2f8424a8ab88c27184c313835e9217287c1bccae115590d165bc88ff12160d7c1bc83449237303c529891b1dc52fb646988aa82e719fc0b948078d4a201c13749339702284c32a48c1969624ca208c8c1082124ce4998a1317d92e5e30c8b96985f1ccc6174c7b8e4230ba575c5a10b2a1c6a4fdcaeb13f5292631b89f311fd27ee4fd80088cdf162c524465f8cbe19bc25b4c7996fe0bcc3e94c77834a23f2225c01f00322d3449c844b143531d601a89bc982f05940af898490b70bdc317885a979f11641c543e387c6370c061833f1b3e2f3c6e249df96f62dc45bc844513bd0efe5b8803f077d0d2e188834a8dcf0e6c3734bf387d2305a518c0111461272649c89c881b72fcc06d479d928a1e725d0c5c117411bb609c86ec98bb31745be4a2f945e2dfa533cae914cd30d60d78c3486eb0c441ba44df89be2dc228ec3110a391c8e27a872286bb0d745b846938d262e025b7c4f516dd173e5c085cf0ad9313e5c086f3189e15ba622c72d188905860078160847f253411f4273842e09ca639c01d003208025e0c023003e) (ReplayFast.packedGroup 6 0x9c695832f07d60a7c5b88405001a00c410b8a7910da322c13b860f16ea2ddc2a18413061638b401284ab16fa169c0178db10cc2346c204402f8c6e0bf458589f3132a222c16f4027805e2dfc06380b30aae1594045821905ca085c110840514f221b42098e2d048e009c18586ee804f02cc578802516fe11fc5568b7d004e13d45bc402796fe2ab4415802700622dc2017c21716ed009e0178b7f0e021c340e789bd0c6e013430182f9154a0c0c4b68950804b02cc0128027060a07344de816702de05a416e848d05b20224245430b81a603cc1fa4305866a2de2172c40d07d5031e20680c6855b36e460f41ab85a21ff2063cb7107d6022c110829f04f6031c156847316fe2dd45bd8b7d0b4e02cc0d582e900620bf46cf84e509a20cb420d82e51a36258c3e68d2b024a2912156c2ad04f50b7e34d8b4f05ed0ab623f8842818f09ec23f830b16fa0ab404580b304420ba4018827b08fe2ab427b80c7064628fc1ab84aa818f157c059827b15de2de4391844516ea169c045822105d200c417e89fd0a9e15940d584c70e660b94182886105be289c063863504ee24445e78b2303ca073a16fc2df13810c2e5bf847310850c1619683cc85cb09dc3aa42df90c2289a156c27b0e660ab2163c67116f90ab623f8aaf157211cc4c9429f96ea37ac33a82170cf909ee716841310da10341f5426196f60cac50c425596f22dc401e8445187603c2129c317058d08e6415884e845b2de418f89cc84532dec2f389d70e3100a6592859f16fe282c120401d8046007401441a3842e109a0cfcc15033e068c237421d971614b454284bb16fd066e4a3886b0a3e066c4f7828116e21adc3478b7883fb1b3c5be41c996fa283436b41a78eca1f2c3b3401396fe1494009417f95d2230c5584173827e20dc44f89ef02e5052e5748c32825720dc33f89788223383c71240f5970216541c7857080cb186c609403980722dfc1798064807300e45c080f5043e2dc406686a516fe031406487ff176e02fc2ca85cf04be04441c78b8082232e045bf87ff043e27b42b8883716e22e6c4938929088e0ee4357850080cb2e0407a821f16e22dfc06280c9118604842ca838f1882247430c8b7d17120a940d340399bd62dd45c080f5043e346c20686b516e202fc6958b7f018a03243ff8e2d16ee380c2cb821b16d605fc12985b10b6e12a41168111025605341938c571bea382c10e833d007207f420940399bd62e041c78b8101ea2ddc5b58b7f16e2031406487ff0b2e05fc2548111043616dc10f8253045a04ac2d880bf019a1a94112825f13da01947168c891bf2346c20686b51a5605341938c5711b6107459b800b0f2e0db419287a91c060cf43f9867713e62bd42df8fb3200e149c5be803911862e2460c8943029500e67cd8b7d1fb63d2c7168f210492100411b86831d8a196c37b80391d8a303c20f8eba8073175c0e48f0d18460f141e08105119e00e210ecb8116fe2dc406280c90ffe086c2df80f5043e033435288c313e62e2455f81210a4e0a945be8619034d052e4a3833681eb2dc45bf8b81018a03243ff83990c1e00041148b710c1e00040648b8107321a9405f8b7f018a1ffc5db8239013619fc33c89ad13fa165462082f1125208745be8b7507720ecc4018c4710822c0c44f862f007e26ec07a814b0a020c14259824515ea0d8c39382b3154d08e641b8b9a84532ddc10b85970a4e2df448e8619034e23d45bc41fd881a1ad46d88db918ae2dc4710822904f608e432b836a834f2dc406686a5017e2ba4461863513e62e244938c19154e23fc3908337056607bc0d381fd033a251c41486bf0fda04c4143889705ca0ab210ecb810b2a31041da892884372e0410b87ae83ef02fc4dd400980121ccc5be8b7100c22dfc504890a801300245c081f7090612143078b7083ef07dc0668b7083ef07dc10d8b7b0d4a230c082421b96fe2b8c5be8a090e66096c13180090d4a1d142e78b7716ea1684415870110721e0c41985d116e2087440880bf0f2507de0308b70801300240668b7083232ba458740098012086c3d281f704361e943d3880516fa2dc403080bf10621a942bf862f0d76182c33587a50f4e2dfc5058b090f922bbc45f8bb50322178210dcb7d16e201845bf8a0b017e20c400482610d4a1ccc5718b79044e03845cd8ad1110a26d45d6898f0436062c04d8b4d16f607cc1e8854918a1092622883f913e108fe40f880a81bf2d341c780de83ef04fc14f8b5e807707dc01d861c840f23345ef41e796f2031430784c7059a217a004c00916fe01845b840a38146116c11740d596921952068c08f089502e65bb859b10b100260048b70816b20842d74009819200245c08249018a11fc3068478810f2b142d440298a020b441854009849211fc5be825b04aa1a9429e800903061c040438029016a168424d871e816b095412d80090e022ddc3fd8c20805320c43808b7708fe1bf4571873314ae02d423f8559005102d63248625121e14c411f8821040e178c3f7408788fe21642d08559005331ac5ba40098a7a2b8c399824908fe00a45be825b04aa002406a80d10a661f1404387330936127c3ff8b1910b2320451b81e6810f0b7c38d85a1010e2bc400080b9016a26fc39388c30baa15fc5af8a3b097d0026004806116e100260048ae3049211fc5be86a50b56))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd22e7c939073206ca2dec9d708721d722d7cb7d0dd62cbc56781fc8b571bac5be45a394b21a52206c40d183e168c5c2808a80df1ff403782f8882737ac5ba854508261b2c7018c02837f0a040df45a991c2307a2d3c8e11805165e5bc8445116d15fe4c7809d1421086e5c085bf043515d64f589471381157e5bf818103c5149e3518822865f0cbc60f85a3170a0ea2156c4911b72168c1568d9f075106e629380c30f2e04440dc45598a4e030c3cb899f0371152677987168a7b3bcc394453b9de61bda299cef10e51009659b80248a632cdc76e443b88760092296c43b1db9104e711841287c70f8c6fd400b87c6002a061c0c31bf5149e061800a89ef1f3433b44d58f9a37da206c40d0cd90cbe197866c86970d2c5bc4037834200da0abc6a7170103b60ab80ec80a7014c52440d58c1a03521fec59b07f9134e44284d2897f24e45d840d1928a0342255cc6b170112964548b78810f284c043449f8432201a225c3131461110e4a2844a884731bc5c040fd81fa2dc2173c423170103e622180f8803b0b9c00e449b82761bb21bac37516f1062e305818a88f327cc00443eb9416313218dcae915790256034804907820252177c27705dd06e620e835a82ff06e43d0817f1b3e0cfc0618deb1bf2236c20683ea855f1ccc0a541b982fe367c19f80c300161e5c6f58df882ff05fc061840d0d6905fe0058deb1bf21e5c21087a11c5a236c157817e81af00cc0dc831b01ad0abe20686b5055a2dd40888975105e2e020bfce2d16ea044424d8b81042e103435a82ad0e3a0a3435189f304ee068400482710b7e214423c817f0f1e1e344618919055e1d1c42d449b9c5a2dd44ba4491865e1ad2088cb771c021b2c088448b826a01fc080446f901e1e0c11c86a2871b0e3438240d5970211fc58c8b7f01aa2df222dca1f1669106e5958ab8881309042cf885487fb168442e40e981d22a0c38543f787061c2a1facaef07f90f6e2df8b1a874b24e41d243cb95522f921e2c2d307250a2e23f89c9162a23da128c251051616f21e0c2d109ea28120e4cb7d166607221dcc9f717010ece34183f7175e325211fc783101a08fa0c7c18f11fd04ae0958b7687632ddc3c1882d0195039e6e18dc518e61dfc073439f93a2303a1ccc575169a2e021bbcc0f07b61d44342427f889a09fc582436d97a631a21b5c69d0cf22e6a1b1c25910310d1e36f8a3e867b060c3808327962a252a192cb811752316458f43238ee230744c343218aca153c1e5430b91862f42027c8370c6a013c42489ad16fd013e31a8837009d0c1639a88cd0ebd0bbe0d785de85cb10142df877a8243230c090402f918600ba156cdb10dba0ab216ccbbf0c850a7e14482510ecd02d605a8b7e84f727cc4d742798c322c9425e425b8fe619da12cc00913e5093e2cd838f073d07966498b790e6600b441a8376834b1df43b4419b802e00445c0847b092104964678be109aa18ea08fca0b13cd03e613c85b109f60c82012c7a30f521d4476d4015804a0054695832f07d6009c574873318662df2012c0151a560cbc1f5829f1b3e03e45eb802505b103e66d886611a361022012c02501f214745bc40f991860054695832f07d6009c35181a510622dc431a89f30e6600bc5748abd19221bd43b681fb131e2de200ac217002a10341f5802701f200945bf8bd70e662ddc38088310322047c28e8b78823f1ccc5718c3316f903e65ba840d07d6009c418801516fe0864577811f0e661a8c43f89f31186265410b880b14c22ddc40886650a7203e208fc11f081a0fac31a801516fe2bbc013883116e21c0439981910eda06840fd898f16f1047e10b8b76820718d4577872d0e6203b64f9888b117e23fa05ecaef16b5005600a840d07d60964013408b881a198203ec2cd13b9013e33f89f90d85005620683eb004e0a7c6cf80151b6219842f68b7505b22ba40128103004e31cc16c8bc10116086431a804f011603b4013404f80fa091c5b8825b009e101400082ef023e165422f80bc820727cc31a882b11ba086439988c300fa0644090802f1602091c5ad821704b6060c17a8bef0c2e19cc25284a912d2040c02d8b7b18ee14ec08fcb710d46093c46189f30c6a20ac33f819b0d6e227c01f87d50e1e2dec223892f0bd503b6467873304420c8c60c8b7c817b20ac399876116e225a4027848f0219022e00780170809005600a88cf07d6009c5748733043e08845bc84c718322df200ac3eb16e2009c5748025126a10145bc8733002e005412e85a518662df201ac0f516f500960128027081a0faa012c02516fe11cc23f8478804b0094695832f07d6009c14f808b08fe00d423f802d09ea2de201ac035119e1394556403596e200440068a7900622904695832f1b3e12ac0f28db10cc2346c204402d95c61ccc5f340258116009405e8b70804b022c5bc802d011609ec5bc803505ca00942ab856508fe367c577863513e611e404484f5024a047c02683471b62240420683eb0cc20a7c2f68bc111922fbc1c1889901d90b96013840d07d509ee467847f04f6139455642d9842e2dda063c3b10825022e23f88c3081a0fac2028027090611ec5568b7e804b230c01240279c5a21b42094025804a11cc0138e2d082621b420683ea805f048457482b31579009e23f8842804b031c05985570aca157c0458d9f16fe) (q (ReplayFast.packedGroup 6 0xb3420a407b981e246c35a8c090bcd01ce2ed87b480e301fc0e28bc9038e30f2030c86f15221b52011c0230b2d01361e48706801319d4004804d08e62e044ba8b7104ee01340308675001211cc5c0879108ee11fc2858b7b16f2111401e8b7909ea132418f819e809b01340388b7b164e1e445bf800908fe19d40dd8939064a0f6c5008485090615a45bb828d16e2183c13b827080e301c45be89b516fd01c603880090cea06ec5b8827700e601e45bc8a110afe02140b384c702d2123424480b313b901ce5bf807116ee1abc5be4071801219d45be804d0ad2120c24285670aa216fc0dd8b710c1e1fd413b8b7705162de427a86bc809b2dc40048675170201345bb821717fa120c242860f0fe901360268b7f136a2df2026c6750d4606ec0048b8117fa2dfc5be8635090612144168b7916e2183c4c781fb0df2013433a84f5037609dc2bf80090906121430786a316fa0aac188823b0e720bfc1d1822100f62cac01b89b8809b27cc026806b96fe230c5708537192213ba026c04d16cd00260358b7d0012284c56288c316b101ae0358675170201c42ca808900e62ddc146849d030225dc10b83e7044901ce0048072811300244da8b7c80e300245bf89b516f9017e1c6823a801301ac5be867503761a8c0048b7f0a2a00d4038879116f2284c4618bbd16e209dc57c898f007a018401d871100d223bc0be81d700be1692038c67500122dfc28a806b03762e042ca8b7909ea13ac18b831f07721afa004c06b00122de44f9807101461e44044832516f62df4646894d129e282c27f84ab00d619d428e89fb13e613d457088c3042a084c263863507d20ef447f83af157229a456080f3068e194c5f940a38b1a2dc2038c06b0cea2de428e89f3037613d457080090f22230c3518b7d16ee1abc449882d169218d45bd88ed01be13bc47f8885192201c45b8408980d627cc10b858d16e100260358b8113e6002410b858d16e100265c086bf00d619d45bc851d16ee20b43c188c313e618d457088ff110a240c35180a316f20224223867503762e0427a89f30012091c10f8221098e3052051c56d0b42215c64887dd16e102265bb882d0f0601ac33a851d118627cc5c0863515c223fc44289030d4602245bb882d00d619d428e88c313e62df431a8ae111fe222c44282f50d46282439c89270146087c11084c7086a202445882de81472dec5998b71078a258406b86ce811315b42d0885719221f745b8407184ee1f742a986bc80d719d42df8b8112ea022412e825700d601c412e8257049619d40dd8b7909ea01ac051803b01122df42df8b81164a1e44131832516f62dc403c8a11131e111401e89d304aa30ec23186090782233c26380370e9e03dc0bd80050ff227cc59c407196fe1fec346406b96f2092c33a803b0d462df42df8b81164a1e44044840904c6097412b86ed105a2dfc4bb8a2903020bac4f98635108e08c405382f900e201ac347408996ee2df404486750b7e055a044c6750b7e2df45bb823916ee19d42df8b7d011216844994239970e2dea044cb770cea2de427a824b16fa1bb45bf851504c606ec0448b790cea06ec5b881db131d02260778b710afe00f461d8036809b01340444157901e2e043c8815704711bf60a187d08def1dac3e845ad85fa18c42d682e8872305ec1c846f187fe281a376c5bf0d5d1b7e5598deb1be91b3e4f986a316ee20b464888c309dd0f4e5be8b33131620841e9437d9e421b3a037c37d00dd11564fe845502091b765bf8177014a12ba1c5c455061e0e2a367c7d70a663cb2361cf210f6e1ecc79684011e1614c22f3c4190b4d10ce57184328a6714cc2f3853c8d7f0e741c78bad16f5024613b80908ceb2df4399814a8cd3023c1ff8a1a87e331441f8456f918627921ccc3990add0e7e70584d50cea30121a7c66918710c567628ed7073d035e13b81a101ae278c18a834e8d7b2dec01e8a4a8bd71ad40108c08875f1e441d74021804600842f546bb82b2056c45646b582ca05c445646b39d7614c2357cb81169212aa353c5e30e9d14061c7850114351a6e3f287748d2b2c4c80387ba828b05145b8468588e6169233ec397047519de4088ac1159919d65e086568117346c0458b7118060eca2c6c0090fe915e62c685788ce319cc3a144138d8a1af211ac05d0ffd05860418160800f08d400343d587aa104a336c3771e2916a66dc85a88a93380c2a4402980520342335cc0f0a790f261638619079118be592879c8a633b0c2984549980a18ba298c5310a9110d618c843501b10e061c088a08ccb2e042ca84730ead12ae5c08a0b0955198626384ea81e7283c57e40d381a603cc1f641bf96ea2ccc19888e7037e1d3a106c1130419196e6328b788c9324e458e462f9c16104a2c5c88b031d06c657081b08a5b162c2bd857087e73b0c29643ed87da2fc41f940358c322ccc59280348c4b08840e0441f9d8a107a2c7cb490b1d172657781550c6a03b205cc183017112be5bf86d917f612ba1c8c3910b910dc61b88b788c172b7c3784603817e235a27bc4f71806258c4e545ed903a2e020c5c6350316259a2f5c6b316f1161633385e70a75117e179859f08be1612156cdb1055915261d385490bcf1d4476b423b88960ba2115c08f0b2208ec11545e18502203c13345d7828611c2022c1c30089174610c82170a16) (ReplayFast.packedGroup 6 0x19450987211825042608488e91186019459386eb158a284c0b285bf07d21e6a0b2c0090212019449c8b891426230c562892d007e1842032c00900ca0a340848165127a2e242fc4165918627cc004803f00ca2dfc14681090b2a059423f856d0b82041435285f882cb230c004803f00ca2f145748b6880cb05945be839d021224f44f983f111860e841d189ab0dd62ccc56281790b7e0fa4032417980122e2401f861082cb04245bb88e902ca00fc5bf859508fe15b42e08b7d142e285448b849282cb2ddc5be810911d200fc5bf85950dd62ccc56281650b7e0fa430f864e82cb00240cd81610c1e09dc3ad411b8b6215f42b94119852e0f7a087c10f16f504265bf810916fa11cc562847f14cd043e195843f079d04265be8109158a284c4618b58821300fc5bd838f16fe16542b685bf068102061b386fd0c8d00fe01f8b7c80cf2644227402797ae3d2c56e87c10462105c10a86811fa6231458989a51e2a303c76b840d004e3b0a01fc721007d0186494889c807f085c5bb821f17ae08645bf859500c200fc4748b330fc2019c23f8a151426285c30d83af05fa1124247810e80cf085c5bb803f16661bac4748ac504422dfc03387ff07d20bf41a840678432085c5bb803f16661f844748061158a1bac5bf80670a4a1aac5ca844907d20eba033cb7900121bac030803f042e2ddc4748b3304ee27cc46182190fc22b145bf859507d2019c5498a8b151e112431583af056a060c04082f5095228bc08440678442087c5eb821916fe1654459860f080a26ac61b82fd11f20bdc3f882b5156a060c033410f91660ee2084caf51569020656286eb031e241c57281990c9a064c279874880cf2bd40f1403f80ce11fc509803e80cf2b144618b5880c32b140308a1318b901860338b33042e2ddc4748ac50dd6088410f8bd704322dfc2ca808108fe285450b861b075e245c17e848f077222cc03086d50c2e0b4c3a7895312b60bf45bc86e711010206562864280cf2b140338a1318b9019e562803f16fe11fc2398a66808f12442fd8d2a807f1c845bc806711862dec5bf800917ae2df40878a15142e245c1c785950eae0464375821716ee088410f82190cfa09dc01f8679008e0ae45488a89151a2b944598ad1124e183c4d5819d0c062cb40408480807f27cc4618b7f17ae2df450a8a17122e00d4375838f042e2ddc10c85950c360ebc318843506be05943f2803f0e9e114c11981f681030b2c2f44047842e2ddc33c813913e62dfc01a86eb16f6087c10c8595008e298c0ce84810e9e205c3f387e50fd618ac04080bf0c1e046c4dd88b3107a2a2c1ca4081888a2dfc01a86eb071e165422b82f108ee22ca023c21716ee19e45bd8445043e08645bf8595036e0424023860f11661bc462d4047842e2ddc33c8b7f006a1bac5bd838f0432165422b82f111660b344b8804680cf2de45bd8b7f0442087c33e802f042e2ddc10c8b7b16fe2df401a810f0dd62b1436a8277043e088433e844500ce285443b887b0a6a04e45bd8b7f043e088433e8b7d021e285450b891702322b4453181310241019e4f988c316fa285450b8917158a1bac30d83af0c620d7c01f806705760ac4483406790ee185c43e874f0b8e147c04086ad046626ea023c047021227f44f78067140d043e5bc810e82372ddc08d825118d9011e33c8b7b02f206dc02383ce88ef1bdc50344578012085c5bb822117ae086420289ab0066180c596890f08a5043e5bd8b7f17ae0e3c2ca875702ae2df401a8a7305a615f40878b7d158a299a087c00904ee1114110821f17ae06ec3c584c711fa30dc307840509da00cc27888a1021e1c3a229c6170897118c3a7443585fa184c1dc84491165104e3398412823304645bc411b8fca1a9a08ccb7f16fa2b1408c847f08e6299a08cc009043e2f5c11080cd16f60e3c1c68457086e26442278b7f16fa2b14375859512ca1d5c0ab83b9006a26ac2be803310ca291c5c5844b023212ec08d84350da9112e47c8516886b0b4c1a6442f9fb61a021bcc8c306f10ebe59583ae885b170437d41bd837606f46214065820a1a740324409904e20f45c643f18d421f6a1f4cb7d142a1b5a1f3c45306110f6e5bf85890eae049c2fb430984560c2203dcc0f004201ea1e4c8c318c5052661181490c8d019630f806486732e4419c43c58d3a15d21d7c91714dd0e3621c8991085d06d60da821f04c90df64ea88170e050bae57d8ec30d863b5c56e8c0f0f820df4175434795b614ca1a2c58515b50d06390814a86532c4c4c1834118621f04161406f8c620d12025c2f9009601ba145c0dd05150c9610a831c8613085420b42ff8f661c4c56e8694858708c47e982c3082d0bae1188b130516105a16fcfd3063a0b0e34082148517229c10a42639d7610ea12ec42d1f81095e51a87c2849728d47e042479e5e3d1211ccf2d0f6d002e00587968463401c344422ba00e0c2210ad0070b71071e4e082c3138506de28f84b6801b004400681b715c22f2c386405f8a46017a026c6430099071650d83f0833f16842d1416182c22e0202ec00d00b901860308b7c82e71e2431741698d362dda0abc38f0a5905062c78b7e81db0554076413b827204ec0b9404586520112079c22b16ed037e186838c81af003422540a7881a1352003c141000d028e0c78c2905f502266f5808a810b))) (q (ReplayFast.packedGroup 6 0x103c790403588120592001c8c3001a000c0d08277006a152c23f85bf16f60e3c5bc86bd17c218ea01acb7f16f6014c0098035018a19f45bc4035800601c42a68b7f00a616541b4800917ae003413b81a104de075c5be803514262de463e809f97c2010a038c00900a6000c5eb8b7b00722dfc2ca836904ee06840f5826e80a7000c2df8b7b071e003413b81a116f22df4029854d14261af45f0863a80a700240068b791d7605fc7678b7b1e1a011c6cf85fb1a560cbc0618e2d1bd6236c20e82630bb600e40048e2d001a367c2fd8d2b065e011c061800317ae2dec5bf8deb11b6107442981571f362df401e85c11e9616fc7ed85b10b6e3ecc2008f0d04ee0684432826f15aa0a341d386df0f6a3b0c56e8ed7181e3c544d28b13118a1f1c118831d042a1a047e98c3b02921f52001c8c300122dec5bf800d0342000c04f80530a2a09dc2ca838f16f213d4222878b131e284401d86bd186e075c477829700e1028e30784ac813f15a423e847b158502060d0805f01be035c06284ac80a7000c5be8a131745010e5bd838f034209dc35e84f9007a03e443285f9052e098419582d307a230e2001cb7f16f6000c1c7859502c206cc110868516f1000e78680091c5a011c0068d9f0bf634ac19780c304ee068c088841d03722dec5bf85951bd637d455980250bb63e6c5be838f02c22ddc7d981a11fb6000c23f847b184a2b0c30784ad05260a5c14282190442153c0188b791d7603e422286bd0cfa0f345f084f91d9e0cac13089f306420f4416982d1066a0cec28f8aa1058e0d3c52380431dc6130c5978b290c6e07b40f48c2305f212bc04f82f5043a014c1678307089e2b944f08b8d1e960cc414c8c8305d5000e7ed8f0d001238b4023800d1b3e17ec695832f018609dc0d18111083a06e45bd8b7f0b2a37ac6fa8ab3004a176c7cd8b7d071e05845bb86cb1c023ecc20080f50f3e15f41108b791d7600f4222805f1d8614c476787b513e63b5c051811902b605640ae86bb130a303c78a89a50852000c14b8285049a346c04084190b4e1f0434182310d0e105c360828a8233028c0048e2d001a09dc0d18d9f0bf634ac1978b7b16fe16546f58df515663b0c1c781610f3e088402f8ecf1dae3c3402380c3022210740dc80250bb6100429887b5088a00f410c80f50afa2df401a81571f363ecc0d08119052e0a141268ad5181e3c544d28429021e26043e08231082e08543408fd3118a2c4c7a58991089e13c45e484f918f90466004827716f6068401c85028007000c13b81a316ee2dfc2ca838f034217ec2818c370d4a22cc178890f014a11d2087cb7706061f940b484b903061d3c4e98aa103be3042051c00904ee068c5bb883680f70bfc1f28f20807f3b3c0048e2d00f500364618009021e00fc0068217178a04642e08ae113e62da40828a2301450466004810f042e0a3401f8265037a2b145be410f807e2ddc0068b7d14121bac5998ac507d223a430f891516562b8455c40eb93de143a071c4510bad028e5108916801b0024006803f042e2f141e48b7c80cb2b1463d404d8a560462006c00d009a002401f88c316fa038c0328483090a2b8423f80a31585013601f806508fe2b845be88c30c9500360068065043e0884026848304762de2026c03f11862df40328ae108fe192a006c03f16ee2454032847f16f60e3c0048ae116fa1bac56289f31186028c0718b79088a00341328293052a043c2398483090a14dc30785e100d601343c38c2b01d5043e5be806508fe2b1453340eb93e6245c2d682f6809b2ddc0658b7d0c2e2084198851f009901ae46189f315c2056c2c5862b122e01aa006cb79007e2df44618b7702122b143758ae100ca11fc5bd821f044203ac272848309a21834307822d00660f5c169800d147e014c2d7870905b6247c491892508121efa075cb7d158a019423f8a6681c716fc631406596fa2b1401f8a090012019410b8bc518fd019601f8b77122a019450f8b490f122df43758ac518ba02ec35088cd0e56188c55c80e31311019601f80650b7e2df45048ac518fd01965bd800900ca055c1c7803f16fa28245628179097a15b413c857d0b262bb416980eb15c600fa075c0a304ca0a140758721156903ae5bc837316f611141ba834b1142043c195845101d611c20bccb7b00ca087c110805f16f1042641e89f50c15038e5288752814706ec0714065807e01942df88c318c62df2032cb7916fa2b14375803f141227cc5bd800915c22ddc1c780a30d4a02fc08480c916fa2b1450488c313e62dec5708b77071e08642028001059a05e45bd82cd088a0e3c2a3865907ba094c03241798ae218645298c6317122ae4129861f05ea06740c7861711cd04263cf856d04f2168438389b702f20a4c305806b02ca18ac40b85e50bc61902051c19916fa00fc4618b7b071e087c11081b70442087c5be8ac50dd600fc50488c313e62dec5708b77122a0e3c2d085950a8e26dc63181bd098e04242f280a30c56162c17a84ef122e20240cb89bb17b610120dbc5710c322bb41698c63098e27720ccc00904ee1d6a0bcc3c9037609920b2ca7f14fa104c5f4410984322dec2228b7d16ee0e3c3f280cb0ea62cb414083310a3e0db4026840514b6014c1eb40659412230c570864a807f0194461803f16f901965bb810916f900fe004803f178a) (q (ReplayFast.packedGroup 6 0x107421d8853068a087c10c85f916ee2cb40018b7d16662de4474803d16fe16540878027091e0bf430d81e1069e219c58140278342184410f8b7904422dfc2d28fdb0b2a005413b85f910ca3e6c5be803d1d76367c3ab802716fe16543ab803d04ee068421c899100ce00fc0e784fb09f200d42784027808613e427d8b7f0b2a1d5c7d9829710ca3b3c203804b16fe16543ab8fb30442087c14b81330af60f6c09386471e160bc447c8531148e1ed41998ee3004d012e3698ad5009601a41b3404b9d9e214c7618ed7181e0d1c3da80270e220f1c7854043852e00f413b81a103a6302c0fc81df03ae23bc25881270da601a201fc1df03ba075c46a8a46806b0f6c09382f111f2291a001c8c300062dec1c78009001a09dc0d08b7901f200f45be8035164a282c01f8b7d14162dec1c78277034216fc2a686bd17c218ea01fc03f0ad21544132896b0d7a0a5c27c832b04c20f44021403f8012003413b81a316ee2de45be8003006a282c5928b7b088a06842fd803f018a1a9402581e7131e14741808017036a077c0fd80bb05262eac37c89f30c6213bc2698c908097002401a8b7d164a000c505827703462ddc5c9894d129e29da021c2d3069d00fe5bd838f04ee06843088553013e1af201ac03508fe2dec5bc800d071e068413b803f0b7e152c35e8be10c7500fe01a803f01920314306804a807f000c0048b7b071e00340d08b7904ee068c5bb810908fe2df4222803d01f217ec43285f90c222cb414b8219043e08842a7855701961af45f084f900860cac1308b2f0cb20b4c19a8785058e291c4ff863713e62b8435c81b1007d012e00480c501921ffc7d880cd1e962dec00681a116f21a947868ebb02fe38b40238d9f0bf634ac19780c304ee068c088841d0876176c5bb847f00062df43008f9b088a00f407c84011fb6012c2a7857b04ca25ac6f58293052e37d456a815d15660fe42988ec30f6a0bfc0388f211d9e22440758a9515c20dcc22880b50d9211c2025cb7916f60e3c00681a104ee1af45f0847f0616000a01fc09b038900d60048b7b02ae000c0068b7916fa18047cd838f034210047868a090096031401f85bf17ae16dc01a859b0ae237ac029805f1002058c03d863a80a72de475d817f1c5a367c2fd8d2b065e011c06188db083a10ec2ed8df51fb603347a5803d01f206844708ecf06162e244298be1181609f40fc8bc915aa05341d387b515ba014c5bc84450e76126c1c28a630e160c04479860e80a73c843898b1304ae08c418e82150d023f4c1258fa513063ca478a8c0f1dae3b0c1ea8d1b083100d6004804b007e16fc2db80cd1e962dec00681a116f21a940018b7d1412055c22285fb16ee042406e86191bd6014c4f9830b10c62f840488ac1082a302c1698bc900da0c1c01a4053801200345bc8f9b1e1a3aec0bf8e2d008e367c2fd8d2b065e030c088841d0876176c5bd84011bea2acc29887b515ba3f6c0018b7d1412180401e80f903423b3c185805317c209f456a40dd809600fc2df8003001a2de45be8a0916f60e3c0d082770d7a2f8431d407b96f6111401e80f9071e09dc0d08be1082a074c605827d076a0f0c5e4837301c62fd201aca7f006900fe0018009001a2de45be8a0916f6055c3008ebb02fe111401e80f9071e068478680471b3e17ec695832f018609dc71681a316ee04446f5841d1bea10ec55985db0a6201ec01f8fdb03ce13d42bf898f142200ec28e8301043e06d413e81fb010606cc149829702ba1be42d08a7100d60bec18183c1070200da01fc009001a2de40018b7d0c023c3475d817f1c5a011c6cf85fb1a560cbc06182770346044420e843b0bb62dec6f58df5156614c403d840116ee03347a5838f03421a9406481571f36111401e80f9007e037c61b83b905260a5c142859506e605747d883f908a20bfc2388f21029e2a5201fc0cd1e963aec0048e2d001a09dc0d18d9f0bf634ac1978b7b1bd637d45598ec31d9e3b5c7cd8f0d02fe011c0618111083a10ec2ed84010a621ed456e8e0100062df430080dd1e421c4c58982570462105c10a86811fa6092c7d289831e523c5468d803e81bb002413b81a30006103a03dc0cd1e9603247cd8b7b088a0e3c2008277034212f43ab80f50d7a10147d884f50cb23f6c03d404b800600240068b7916fa28245bd81570c023e6c75d817f088a00f407c81a108023c340238d9f0bf634ac19780c304ee38b443285f9051a0a5c0888ad5083a10ec2ed80dd0b7e17047ed8f4b02c205746f583f91bea2acc29887b515ba014c767830b06e611445f0841508e226f416881430095058606e85bf16f600345bc81a100062df4504838f04ee1af45f0863a80a70cbc6fa8ab31d863b5c6078f15134a014c589898304ae3e94118825d05bd03767868b791d7605fc0048e2d008e00346cf85fb1a560cbc06185f9051a044420e843b0bb62dec0ab80f90342219414b8ad500062df43008f9b088a00f41c7840104ee1d6c10f8221002a02043598ec31d9e1ed476b8c0f1e2a2694029842901ba095c0b0815d00ce3d2c4c18fa504ba3f4c1f383091f9e1a047dd8fdb0d0a3ec20b0cb7b04ee068407a86bd1f6213d408c415d97922e2c27c81ce82b3032c5bb8b7d141206c439d8b530c56208461f82bb0dc104664628fdb058501c676b8c0f1e2a269419480539e52) (ReplayFast.packedGroup 6 0x2df40018b8114262e8a030cac5179901365bd8b79088a00f40018b81006e25344a788c316fa284c00681a116fe06042cf804d09ea145407487fd131e2b145ec404d80062e045be8a13174500de0018b8116fa284c13b81a1006e17b2021c00317022df45098b2504ee06844a28c4f006f2e244be400783ea001a006c00317022ddc0068a1f16fa2c94626400d80062ddc0068b8716f900365bd8b7f001a000c5c08b770f122df45928a1302e617b44998bbd169a0bcc01b8b79088a010c03f876b01c9010e5bc8445007a0dc40018b8116fa284c5928b7f0a4a09dc0d0804308c20be451f834909fa0b4c0138bf88087000c5c08b7d14262dfc13b81a1003605dc36c819f014202940488c5c808327cc5ef8917008100de006800317022df45098b7906222e8a006cb77001a000c5c08b49143e19545be400d96fa000c5bb8b8716f2000c5c08b7d14262ddc3c485ed169a2dfc5928bbd11862dec01b800d04ee068401e8445008614544c78a1109ea217c0f983d113a60b4c1e18605153a2a6438880c9018a1a940f380d5060205f44f984a917be0bd4037404380062e045be8226806f000c5bb803700d62df201bc8c300062e040068b770f122dec5be8b250dd600d456b82d313b900360018b8116ee003450f8b490caa2df2006c00317022df400684e9044d00d60308b80801b000c5c08b770f1201c401a800d08fe13945d1400d801a2de201acb810a1624e401b400d80062ddc004895f00e22e044678b7b13e62dfc3c48277034200f45ea800d16fa2c945098399177a00d427a898f09ba0c5c01d86bd00861a94307830102fa2d7c4778631028a26ea021c1a1007a09f402188d0806b089c5c0400d80062e040388bd5007a2dec5bb88cf04f600d44f98b7f0f12009c5be86eb164a284c56285ed009a0af456b8707073214a44a684f5001a017c30f870b10ee18fc43d85350262241c3188759116900d65c08339006901c65bc831900062e041138b7c80d72e0449c87e280c3284c026405f96f601fc1ff83ce80a713844554051964e1e245a4864880972e04025804d98261cac5c08b2518261c945ef404b8f321e6a023c9f30c620ef201fc2190f121a3201bca2b145a10aa01acb8116962e044a282e6804f0b4c5be86eb164a1302006cb7f02ee13140f1400391862de4001800904ee0684006828d105e140c35289f30209004e241848501450036004800d0006009c0d089f3020a09dc35285f9002607845be8b3316ee23a401e847f039e0d3c27e886717b1009e0018b77001200340d0803d002611fc13b85c1019a0e7428b842d087221945968027052e086410f82210a9e019c45c838d132209fc01b81dd006a08d40598b7f0cf6032c1e9897b114900de5bb8b7d1666073c0ea834f09fa13e44e982d30e0e1d3c02d88a50fca1fa416c84df043a25ec02883d90db900d630785c100ba2d42013c5570aaa1d6a009c8c316f2002400980030b8209dc0d08027051a140c35289f30209009e0098027007a2df40018b77006a275c62489cf13aa17042df81091412000c13b881310c60c2c1bc8b8915a222bc5f088b9030e06fa01ac003002617042df802716ee23a45be8a090eba24dc53b402796fe165400480130b8216fc001800d04ee06844f981050d3a1a8435285f916fa2ccc30d8b79007a00fc4eb8c49139e275445c8069006e13f45578529006a009c4338186807f002400985c1000627cc08286a50bf20a34350869d16fa2ddc4208878806f00f413b81a1181626f401b81df03ae03ba01ac00d007a002400985c1000627cc08286a10d3a16fc30d8b330d4a17e41468b7716fe165413b81a10a522adc4f0802710ce10ac371874e804f0d3c5fc89de8027230c001800903422de413b81a316ee004c25f8b7f12722e24308821f044216945be822680272df40098009001a2de413b81a316ee009c1558003166627cc01a81a116fa204c4f98a0901ae0aac01e8277043e0884202848f0a460bb424b82e305a61b841a78a850ffa00fc3528104807f07e40fa803d04ee17e40eb81df00d2275c220844d0cde03fc25a892f0776074201ac75b0d4a0412009c00916f2009c00680d704ee06845bf80130b2a0bcc292848f010201343ab83b906d20f6c259830d092e00d427d833b0b02161c0b68167154207645b6845106dd00d60ed8c0a804f000c4f98027019a1a94082402780062df4599800904ee068c5bb81a10bf618445968219004e282457080cb006a2b845be8a0916f204243088221043e086413b8b2d13e616842ca85e50c5601ac27786ff0dc6249449089db13d22b04185860509ea131c0464035806a3d2c1ce8757001a00240d08611043209dc0d18b77165a032c110821f0bf20a5c4328b7913e6000c2fd8439071a26440338c1509fa13ec27c83d31716063c45e812905ea018201acb7916fa009c504803509fa13d418540358012003413b81a116f200f40018b7d1666068c5bb8b2d0c220864013815901962b845048601021238b40238d9f0bf634ac19781b90186044420e8ebb08763b3c4298015068a088410f85f913e63e6c60581cb03f6077c4e986f90cc212644568fdb05f60bac315818f1f6213bc5358a6d14ba24844ed8707158227a2013cecf1d76003400481a10c22005471680471b3e17ec695832f04ee068c0dc80c30222)))) (q (q (ReplayFast.packedGroup 6 0x40c08c801e81c71adc38740b398e62f040598451049d029e07180a71782063a0cbc0c71a3605b20c7c8c90cad06364f98ae90d4a2d7c39a8b1681db2e04239821a81972ddc06580bd13e61e1c61640cb95d22ddc41b80cb0c6a03b41b58956830f36c41d4825b182e13da0b6c16d11922d0a0c0c9f3168105fe179824882e32ddc38082fb0c2e05c20bdc7010b6a20940d2417182f62dda0adcb7710e220da088c17102be056c41b811082fb09dc0d7877b04d2226a095cb770dea04ac41b867f044629320bdc8370ce105e637a876f0be104665ff8119025d05de409816482e71a9462f407d96f2084c46984c700f905b6695832f073d05a65c0893915e5059648b849282732e0409c879917bd058e57187211702146c5928ac51676106c3cc820681eb3b3c57d80f482c32e045928a0b011a0c145c08b9917bd05763908ae314a60eaa025c8e900962c0a0acc94f07e9011e4158aef008d002e1f1800a8237046c1f141578e6602f2030c0610ac5050639786151859012e571804a81ff3e6c2008f2101fe050207acecf01ea3aec47140739d9e3004039414195ba19ac0a0415595ba05060508140820f0284083414f88b6028a087cfb1021d05363e081079626041a0a0cb1316fa3e6c3008257020f23140818107042a0c7209ac0f501fe238c5648387046e1512099ca1f174504be20f866c825b222c47d850680873b3c02141298fee2a1c38a412594121a4430a8741066d043e5be8f9b0c02043a08cc0210d6a290a07dc52101f5007610282010806007207dc29112750376149883104d501ce75d80dc80a319ac5ff807300a203ea072c40101c9044630b82fb0dea1f7a039c40100e5043e3e0811881df3ecc20080ef1f3610f408740fb95ba2c4c087401f80a2007a00dc10115ba006a00fcb13024a0c7200dcf2901f6091c00d801f1626308c087c8c504ae043c083832481f73ca41238b13118a1f1c081831d042a041c08880fb0bfe237a093c38f0cc9049646281070429046e15684910b5104467ea842e821f3f4c11541079fa610ba081cfdb046104062ed823881ff199c3d940f58a761eca077c6670f69039629d87b4814f029c35840e3980a1ac206ec3770a79019e218806680a7014c5c0401397fa004a05dc5bf0175017608d8b80801f003c02e40db958e0df206bc157170103562e0810481a311cc2ca838f0f160ee2061cb7b1666181a05dc473014902ce6e18dc5040a082a026c169009a0bea052c31112b9028e42080ba81433c842008712813f2ddc4158b7f14121ccc0384091874e14c401086b517de1522014cb81164a00a42ec408d8e5e1942040cb810f122c944208bde80f72e0459283ea80e32dfc571818c80df08f4341406b88662dfa030c1a901b5017e2bd857880a71ffc3d7405188022692026c77f17ed012e19b8b9e808f041c1b5810280870c5478a404195d21c84191403596fe2ddc2b08041027e00d2020cb77017a158419b403b95d2284c4618037958a150201acb7f11162dfc26d8b7f15de0502011c70115de18d400cc8370a7d00363168b5480132e044a68776800f282c0284003800e000c5c08939006d001e0018b8116fa284c5928009001a0a3413b8b7b0076008c0478007003200d422185a10b3a164427184270b6613a401fcb79007a2b4a01ac00317022df45098b25001a0a3401d8041004600d45bf8c4d011e2dec13b81a10bda197410c897d0b42089406483910cd100665bc800317022df45098b25001a0024146803b004600d45bf8c4d009a2dec03f801f00320ffc03c827701ae111462d823b11a605ec213878101e616842ce865d169a318409685830b8a0f842e54035811e2e042cf803f01a217b2011c00d16f601e401d827700062e040118b7915fe00f422284f50622009c1a14023804600345bd80790076000c5c08b7d14262c945bc80d7088a00d446688cb1732081c18082e9059a105454f403580762de40018b8116f611145be80231426010c5c08b7d1426012c5b48035158a304c62e872b02aa253452784d6808718ec5f08415035631f2011c1a1007600345bf8181051a14940f88b7d0b3e0bcc36c84c316f6000c5c08a13164a09dc5bc803d088a1b8416984150e0e31744e980a503960be409280228083000c5c08b7d14262c94006828d04ee068462787990f2a269c24f8b2b167d00ee5bd800317022df45098b25001a002413b81a100760c0c4618037169a253c4a68079011e0ffc0208ae100c201ac0218b79007a1114508805f13a6323c492865b098e13a410984268087000c5c08037129a2d3402188c316fa284c592800d001224c42d0824109c62e64029804680d72df40018b8114262e8a020cb7b0076013402183ff001a023c0018b81006e25345a6807f001209dc1468007003e00645be8a13164a06845bf8be3007e1dcc1788b79007a1114630805f05a61b8403580bf0c1e0c045f58145008101ae2ef810100d616cc26c85bb0286138425d855e80d7177c080812d025e04d40a185c5071211a42e6404d96f601fc0018b8116fa284c5928009001a0a3413b81a1134e26a421b8c4f0bda1bcc5a685a1011e0ffc02f83ef015e2554469403b96f6000c5c08b7d1426003400482770342230c01b894f129a2de401e8445009a2b8403584f500c200ec1e0884d045a13a418b8bec80d7) (q (ReplayFast.packedGroup 6 0x2de43658fb304ee2dec716814b02e61cdc2ef8e011bd63e6c00c404b829605cc4344013970209dc5bd8b7d16f200f442088e9017e004a021c8130095004e5bd8165027e000443c8013088e31c200cc0251e423c2c7a58ecf0d66006c0218683180631cc5e088c901ce102c4cb8f4b0f561acc00c405583a2245c22380e2803304043898018808b02f44f9814080830324313401b9e423c2c00d8b7a806700341a08b7c80332b740a640138bfa24fa006cb810b7e003424184850c1e004c1778b76802700645c0800d08e62dfc24184850c1e16fc5bc80330622139c268801309ce11cc5bf800315c6120c242860f0b7e1c8406d840504ee099a009c98f177200f40098ac305de196c04e83d7043215942ab835706aa1bbc02a403380322e04006847316fe120c242860f08fe16fc5bc800309ce1344461803311862bbc01b8b7c8067263c5dc82ef013a034c06540199702003424184850c1e16fc00c82ef16ed00665c0800d16fa2dec599847316fe120c242860f0b7e2de4001870100322dec5c0800d08e62dfc081401984ee00f427a81af00262b0c508826914820f5c10c89d315c618dc24387630efe18f43bc400d808a2de4019801901ca2de45c08033003206bc13b857f09ea00f452080d3001a16fc0208c8510e604ac4b7802f048901160208b76803300cc5c085bf00322ddc10b8744808300cc5c085bf042e1d1200cc00316f200cc0228b7f00822ba45c085bf067a03441eb86370031010600680030e4200cc02280391702230c574804116f216ac22285bf000609dc01e84f5035e1dec0be82690432087c11084c70686196c1668883148e0bec30b863709721d3439f8764808b2e0401985bf008a085c3a24045801a103a019c00d170216fc5bc8b7b125e00cc188806d170200cc022805b0b7e2ddc10b8b7f099e000c3908ae900c501b613b84f5035e02ec50884eb16fe274c5ae82d300da06bc5bc82771422274c05d8b7f0a5e01c44d1813b11d217bc17b83370db501c605d8b7f081d01b65bb82ef0d4a27bc5be8b3303fa2a6c082406396fe144c5bb85bf064e31e41d083a30306183c0e08543161d016e5be8ac514121c842ea4045806600345bc8b810b7e2df4052899a806700345c085bf000600cc5bb8217093a0e841d181c104ca0a4c147877b15861a944864033801a2dec4978b810b7e2de40018b63006609dc01e84f5035e1dec0be88f10afe2504520821f044202a43308b5d02260b4c5be8167166605ac114820f1706132a019c003001a2d8c5bd8b810b7e04643bd400d970216fc5bc800d0622016c222838f01be035c0198b7900b62e041c7800d01be2df400180e50b7e12745bb8a09008a070c31283b904f2168441b8bc302b901160018b79001a016c0728b810b7e0e3c24e8b7701be2df45048ae30e420cf406d80d1080a0ee413287b104f216841498aed00e22d5c14e863316e500ce5bf8039064e174c179879f01a2165404c8625006601144ac83710a020be408684ed00c6114422e827480b72de40068311170216fc5bd811d04ee00f427a81af017615fc4a084eb16fe274c03a81af16f20c442df84f509d62bd401e894113a602ec5bf8a4100062df4599884100da000c5bc85bf035e0c4427a84eb16fa2ccc05d8b7f007a25044e98af5042e016c16981fd153a036c2028001009501b63bd86a511d204240258b2b126e0fa44338a9d158201b40e3817a80eb2ddc10b859b093a0e9417784a107422d74352860f05a601dc0fe8a9b019e115422387d90c120d4c047883f00ea0fb208ecb79170216fc006811d014a2dfa08ec72116fa2b1450485d482072df43758ac50392000c02540db8f720f5a006cb810b7e2de4001800d071e127406d88c315d22df40818a09006d040e0068b810b7e2de42228b7f0072049c068831f006609dc4ee83c30e21036e13b803d09ea06bc2bf8a411186034c0658b7f0072034418f825481a706bc27a803d04ee11142df80bf1362122c10f8221098e03c2006cb810b7e2dec006821705de0e945c4400d81b62dec5c085bf01a6000c57488c316ee2de427a803d1282274c0d78a4104ee2df459985bf0e02032c50480bf136212641348219043e088400686610c2e016c3a782d309722712069cb7f015e173c5c4877a815f230c5bc84f5007a25044e981af148209dc2bf8b7b16fa2ccc2df80030432087c110866102ce016c0b7816b05a60b740c4820f054601b40c2817316fe16fc27a81af0cc2144408984c70b2a2ddc01e827716f62df4599800311e202a41508b8301a602bc164837f09462a4456540d3948e0b5c091811d01a5036e5c085bf0006036c10b849d07420e8c0e0826505260a3c4f988c30e422ba458b86a504ee177a06dcb7d0dd62dec599800316ee230c06d872115d201045628b810b7e05e408181730ef504665be8b330dd62b141f4804115d21c8406d88c30432040c3b786f514ca1d9c331868a82072df410c85770fc20bec43782b10daa0b045468a890bea1662072c31109ea06bc01e8a41170203e413b84450b7e13ac28480df01ae146461b80a906e60cac5c5834d08a226640a18049078101465bb85bf000609dc0d7817115ee30da010c9d31771007e6d883a9055a046c053841d07e6002c210843b00a217ac1f98db10a62014407280210d6a2b745f787c108ce) (ReplayFast.packedGroup 6 0x2bbc00084790c6a20c45bc800d088a2ddc1d88047017a008c38087370ec6263c13b803d0916188200ac4a5140900460008733002200540a58b7c80230004399801716fe000c0008b7710561ccc4248637118e1e0c5c0800d00220e3c5bc8aef1186125405f85bf07ae18345be89b50a6e027c5dc86170c72315413b89d30895005e0a58b7c802b268c5c0400d80022dec5d6400b8ef21d941d68904800300345be814b1c5a00040018db116f22e04006800b16ee2df400e8b7f0072009469582ad002e03e401e82771f66085c7018f4b0e421cdc4348d9f0a0616dc1d482831a3630ec3ea816d1bd6052406380151d76107c7cd801f00963c32012c277042e0a3c1378737029500760068b790016111400b8b7d0d9a28241858043082a250c43040179c5a00040018db1001601145bf8b77002e117c695811b055a267c20e84910ab22e041c7817f01f62de41cb859b0cd21b4401c800d042e017403c8e03127e00741418647004a2df40068340804b367c1d48549004a34ac7a58ebb01120fcc20f866b01422c4c07740179d9e002c0228b7f1f362df400180391f6600340008b8116ee085c1c7859b00ba10047908e0316f211147168f4b1b6209dc01e8033008234ac2db8491055a046c1a0814b133e15646cf8ebb0e6e10741d4843b10a6140c1418d1b0faa01a40b68deb0292031c09a801515ba005a022c00d001600045c08b77042e0e3c2cd805d16f22df403280450cd2014c07d804880a72e04005838f00022ddc2cd80450cd22de40068b7d00ca085c02e80530b6e0122029cb79001a002c001800116ee2df403c8065008a006c3688e2d1b622e040198d2b02360ab44cf841d1b3e0cfc2ac83a9042e0e3c2cd805d1c0617741328deb0af60a4444680b3018e00947d88d2b16fa01946cf8f4b1b623aec1f980ff0116107a024c079003600f413b8a09088a0c2c5f08415181626f416880f105f20d841b2820313e101160018b81001a00045bc800b16fa0194019803d04ee282457184450242230c4f9863511160c6c0228a6b14da14e4185814b10c629d45f08ac10e6e1cbc34e89bd039a10ac493829b13a607bc162899d0f7a1d2c09482d307ed0116001800d00160004090888b13e6230c7168b7d00ca367c19f8b81006634ac15685591b62046c4cf841d04c63b3c1d48a091f3610047908f4b1f62011453a8ebb0d3a214c06a8f0d0d2e02440aa40458006003400580011c5a2df40328d9f067e2e040198d2b055a15646d8811b133e10741318ecf07523e6c2008f211c063d2c6f5888d018e2bec07a8add00b62c4c05080731a360052020c0791702085c029819b0081006e504844514f2021461a40118442024a000c00316fa21040058b8116f220dc00880490d4a00e457187011412000433f89ef027603ac5a98a63152e1e1c32f81110d5100065bc8003001a2e040058b7d1082006c008804900720114504870101921a94062883700022f5c12f8055072e1ffc2ca860f02ea2b8c31a8aa306161d8c04d8be10412140202aca09166a0152000cb791702006c024800300162df44208011000200e202ac04514121c0457188370c6a0dac0708181025a1d8c0ca80b480032e041c7870115c61a9441b803d04ee111431a836b01c2060405e8763066e051439b86210002222c550860f15d6020a022c83706d60112024c00300362de45c0800d00162df4420801104ee111401e80690faa20dc02a803d04ee1114461836b02961cdc39a8ae717c210544de80491815016e0878b7e80ab006c5bc800b04ee111401e80690faa118c0018b81001a2df44208011106e00bc46189f306d60c6c02787370e6a2b9c5f089bd181603dc024c0491465013e31a8ae9106e191442286170ce62c345c740178f8201cc0834011807a09dc05f8a5f08ca1f5449f8503027a042c08b80010022005c39b8917009d006e006834116f9002e0018e2d001a002c5be801b170200cc69582ad1c0636c41a08d9f0752065a00dcb7b00362df4006804b925e10440a5872f0855010e46183c514e9006e0018f4b001a2df4716800b1b622e040198d2b02360ab44cf841d092215640128f9b0682367c7858b7b118627cc0a581050e6a1cbc34e832d024a346c75d8fb30a62006c6f58015025d00ce5bb828f017e09dc2818737029500664618172802b380c0c38b771b6201bc1d9400b96fa2dec005827716f200f4420867f13de20dc497863508222d8c02a400b96fa2dec474884102ca000c0198b81001a2df4005801500322dec4748c4710822ccc5bc813f126e24ac50a886715ce21e42238b8917c22e045bf85950b6e2f5c41b803d04ee08a43878069056e2ba44f9863513422c34021834f0ef21d8c37a87cf18cd010e57489f30c6a2684586826f069e26f43bc80a90542012417c8763054e060c108820d01d100665bf859516f623a4623884116f200f413b80bf02ca2dec09f8001126e24ac43c82f5088e1c3c08a81170be624fa00acb7d16f623a4420817680271cdc6138336801700345be8b7b11d2311c42080331702002c5bc803d04ee2dec0b2814b02e604fc0008737095a2b9c43c831317c2111c0348754801700cc0068b7b16fa23a46238b8100160054025400b800636c40098d2b055a002c08d80331b3e0ea40068b7d1a36029c716841d06b62dec4748c470086))) (q (ReplayFast.packedGroup 6 0x40668b8116fa2ddc3c882ef044d002600483fd10b100260668b8116ee21a457488c3044e149c34f40078c6a20dc3c487e5161a07fc33988750d322d14006400196f2000400380090e66287c571800b04b2004423784bf16f60dec00a8445007a09dc0d7857f002d00560a78b7c8023001c0088b7b175900465bb8007001609640008009143e2de40088aad005a233c00a8007000200240088ae3010e2df200ac03d16fa01e400d800480232de42228007001609640088b7900160c442228001004e217a008c277007a13d40d7857f002d002e004800315c600040038733118602dc24a800b002a00445be40158006001c399800915c6230c2938001016e1e445bb8015134605a200acb770012000c0038733000202dc5bc8ae31186125429380bf16f6111400a8009000e230c571881b16f9005613b803d035e18742bf848b00f203c4274831f00fa1b92008cb49023e17240ac400b8012001c0008b790a36008462240098002001c5bc8009001600441578b7c80232dfc3c880bb08da2df2005c00700160abc5be400b96f22dec22280070012096401e827709ea06bc5be801f137a005a004c0070e662ba4461800b0002001c00489390ade2c9c46180030e662ba4293879116fa284c2368677122617544d18abb16ee157411f86a2801730645be40099186000c003873315d2149c05f8b7900022dbc13b8b7f16f62df4157803b035e1a8c1db801d18ee04da003cb7d118600040088133002a00040088a1f00122de42df81af0176314c0038019035e2de427a80090b7e0054188800118a613ac01e894113a609dc4de861d01762c94001801115c6287c10b82ef04ca1a941498af900162de400485bf002a06bc139821709ea0c440008c5309d6146407c838f00be00fa005cb7b1272051c24c860905a60c0c00581fc800f2ddc3c48b61000e2d24051806b169a2dec0ad873501be0142005ca9d00150066000801115c6287c4618036802b000c0008011011a287c00488c304ee2e8c2df81af002a00040088a1f17462de401d8277035e15fc01e861d0012268c5bb800701a62dea00ac0cb042e0bbc136829303190046000801116fa089a008cb7f00122de405d8b7f001211cc2df800116f2004400c8b7d007600f427a81af05de2eec3bd8b770442087c46084c7000a02ba008c00900022de45bd8277007a06bc5be803b0c3a15fc0698b7916fe09dc0d7800300022df401d857f007a18745928a1309ea2dec461800904f600bc090831b0c6a00445bc84f500022514512802316ed0046012878b16ee210441b818d000a0c7c172400980022df4113800116fa0024008800116fa000c509800902c62de427a8bb913a600f413b861d035e01ec5bb8ae3164a2dec00a83110072277432d8303011e00a41698c8f043207f4314877f153a129c2f882930306308413280f3045e16742d980ad06e500565be80090002284c592808d02722cac0b181210636222c0b08bd9122e064c5608927058a0efa004c00116fa089c5bc800116fa284c00489390796142c2de81af16f213d401e82770002006401d8069177618742bf804080132dfc5be800916f6005400f801c802b2de45bd8445035e00f413b8b7f00022df45928a1300120054179803316fe0bcc2cf807916f20c4401e82770002277432d802715fe023c1ac842480672ddc3c48bbd073200cc01c4015835e2de427a803d04ee00045be8b2514260024001802f02422ba446189f30c6a09ec55e802516ee02043508014808313a4078401d96f209dc0d7857f007a187422280bf091613d40008b251426000c574801d0f12020432a8bbd07321cd431983fb0082069a00ecb79088a09dc01e80bf091613d400e80f08083082417c4039862200f464989dd004e0f02019c07f0ed603f2012c4f516fa00ec5dc89d304ee06bc2bf803d0c3a0bd45748b7b142601e4011894d02620cdc44b846b10ee1cf414f83830cb6139426e87d3098d008e0d782771712177c2748254803f00ec000400980022de40048277007a2df44f78b91128a2dec5888b2715b2284c4bf8b9917ca1eb44338b5f12e608a2004c00116f211140048b7d15b2284c3ca87991656007c5bc803d00020c4427a81af172227bc5af89dd004e001200fc63b17c2105456282d1059a00f413b8b9113de2cfc5af896f08ca30ec53c8bdd1815002600088c3172204844448b9916fa25141db80090bda287448b401d96ee0a3c03c809717d6131a00bc1cf062202543874015906e324437a853f11ca1d8a008c939141630342868176801b2cf4362400584ee0032000c00500020abc5be400d937a09545204005800a000c000873310621a8c5bc800d088a2e040768b77017618d44f9847915d2230c42282bf0ce61ada002c00516fe2b8c000873316f20034222801704ee00f4008800116fe000c0ab401196ee01e4008825916fa282441a801b187600b40f280148023000c5bf8ae300021ccc41886a3005e00444f9818a802f01945be400596fe2de400b8311000209645c085bf001a1114001800515c61a8c28288510f1e2e9c5be400584ee00f407c81af0afe187400282170bba09c42bd8283052200fa002cae301621ccc4188b770762252417d82bf187600145ce401780062b8c000873310621a8c5c0802f002e055c4f981910316085c05c40178006) (q (ReplayFast.packedGroup 4 0x324400584df1876091401580ab02a2015c02c815280170d744d9851f0185001e0028001073a2de400080cd1186001c0068b7715d2002c3bd86c716ee000c57480010d262dfc5ad400b80020334461800500062ba413b821f044226441c680c113fa20dc31a802f108a137c0ff804e800f001400080cd001621a410f8277002208840038459071a2de2005c00b02962df2005c0070002033400282770022002c5bc4007801a2ddc00380170e6a005200bc0070006003431a8b77106e1e240028ae91186236443a8bc6802b20dc1b58c4a802315ac03040078006003401a863516ee20dc3c4800515d209dc00080cd08e606bc5d9855b118627cc47f890305ea0acc003872115562a741b580cb00260cdc018829d14aa2df44e986e91282075426688950099001e31a8ae911fe240c1598b77106e1e244258645108a0b5430b81ff0486001c43a86730d322c84583828705c22ae2006c001019a001410b88c310d20bbc5748c1916f9002e21c831901b1002615281ef066d00160028b7b00122e1c5be4005800a2e041138b7c800b2de401e8001170203340d784f507260c64013800480132ddc5be8b7900122e045098001019a00f440a85d100762e8c5bd81af09ea0012004c0030c6a2e045be8b2516ee2ba400080cd10d203743b081830012) (ReplayFast.packedGroup 3 0x16ea2dc400080030b822e042e1822716f9000e000800500060aac5bc4005970200245c08005000e2d342118b7c800b00045b281ad03520e6c002400996ee1e240048b7b08da2df2004c001019a000c1c58b78800f000c0008b79061e10e41b14005800203340018b79061e10e440c40038006001c000873311862ba42938459000a2de45d08319055e2df2003c00500020e745bc8b7d00020334001800710d20014110821f13220304090800d16ee09dc39b826906d60cdc154829d0026003c31a838d13fa0024461802f15d222ec033803d0a061c84005800302be1bd43b182890ef20b1c5f08c0a8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008009000000080009000000000000010008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008009000000080009000000000000010008000000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008009000000080009000000000000010008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 100, 156, 159, 175, 204, 207, 219, 235, 250] 0x400080008009000000080009000000000000010008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
