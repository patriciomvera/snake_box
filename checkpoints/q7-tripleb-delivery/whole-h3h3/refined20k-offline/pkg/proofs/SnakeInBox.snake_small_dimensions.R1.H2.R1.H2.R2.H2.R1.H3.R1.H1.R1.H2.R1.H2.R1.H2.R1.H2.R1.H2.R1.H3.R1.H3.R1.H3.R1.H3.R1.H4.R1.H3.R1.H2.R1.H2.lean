import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdb5af24a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1288a0)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb215c2a853)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc157b2f4)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf21dc39857) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdd5b3364)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19426845)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122894)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x124898)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x15629451883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xeedd63aa)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1942a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe6dc6250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12781e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x20238440861)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6a054)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xed5d3254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394568a5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdf5b724c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be35c678c7)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd95ab248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10f195) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe65c5250)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee1cc2b853)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12a8a4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1be36c4f89b)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12689c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbe15c27847)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd159b244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x129822)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa25449815) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120890)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd85a9248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12b8a6)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc05792f0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcf597242)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe25bd24e)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x7506a)) (.fork (leaf 0x14227448821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xee5d5254)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde1ac2784b)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xea5cd252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f80e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe05b9370)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xea1cc2a853)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22644b889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x87)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12a824)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11e80c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12681c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0xea1942a845)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x610a212422843084)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12b826)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c4f897)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc638a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12789e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeddd4254)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3945a8a5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe9dcc252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3545a895)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b23542c855)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xecdd2254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f636c5d89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdedb624c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee19c2b847)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd8daa248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c71867)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x122814)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c738c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1de39c578a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdfdb836e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe618c29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1a233c2884f)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c668cb)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf25dd256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c23144dd8eda24b448044db9006201c1b344d988c6135e17c82f7066513561c888e913d50afe4f48835057e20e2269c2f505e60cca21fc801087d134616982d906dd133e71d8e4a87d30fa467144cd87d23382265c3e919bd13261f48cdc87630ec460644c78762302a262c3b11811130e1d88c0689830ec460243c187822ffa25fc3c117f912f61e08bfa89770f045fc44b987822fda1e2c3c517c112de1e28bde896b0f145ee44b3878a2f6a258c3c517b112b60058bd089570f9c5bc44a587ce2dda251c3e716e912661f38b72892b0f445ab43d987b22d1a247c3d916890f6e1ed8b38880f0f6c59b43cd9652101c1e68b1a889f101c58b424f849e1dc44f5444b91322b0c44e4449902e10fe4628896887b19e454186768877184433b44398bba177c4fd44378ed624b43cd443586fa14cc4068526885b03cc4f3441999e21e2467943e999b2000466d43e18dda1bbc37886f306f21ff43ff89fa8073279c077803901e90f5e039806a87ab0abc02982b6879f2d3c5a880818a7e02044f443c597aa0dfc5eb43c197e618745fa43b997c628dc5f243b198020e1460140e397822efc5c98a2e81b72ea406d8baa8017002c5dd8ba91756058400583e507ce2eec0718b6916f22e2c00583e707a22eec0718bbd17422e8c5c98b8716ee10645b3416196fa28b45bf40e397562ea45af8a2516c1002e21680e307ce2dec1f28b6d07c22d741ec8b4d02c20ee41e083c5079e0ec40058e491c8e2b72005c00b15d50ec61d88af8879f0f5458143c5879e2c421e0c3c516410ee61dc8b3082c30f5c59f40e387ce0f941e883d907b62e3c5c88b7d16fe2de45b48b6b16be2d845ac8b471672038c1e683c116322c6c58a8b0902c22c1a071cb2916462c9407183e8885b0f9c1f283d1174a2e9c5c9841117162de45b5841996ae2d3c50e8b5088232e4c5be8a2b16fd101e2038b0506f62c1a203c3c116110fa62dc89e687cf2dbc1c08b7087cb0f441f08b5a87a30f941f383d1079a0f045958b2d164a2c6458d8b151612057c58343e787b62cea1f2c3d916910f861f083db07ae2cf21f0c3d916950f6e599800316690f665a0837d16850f5e1dc83d1165d0ee61e283b9163d0f161e783c5161d0f3e1ea83cf16010f561ea83d71c8e391456d43d780162ba21eac3b115ed0f461dc83cd16390ee61e283b916190f161e783c515fd0f3e1e783d11c8a390c56c43d180162b9a1e7c3b115e90f361dc83c116150ee61e283b915f90f161e283cd1c86390456b43cd80162b921e2c3b115e50f061dc8afb07820f1471f8e3d15a50f160058ae087830ec457743b987720f047208e3f15a90f060058ae287732bc41d8c9e115d9002e4ee8ade8013002453c800a875f002453b800a874f002453a800a873f0024539800a87370024534800a800f0024526800a800b00145058006870b0014504800687030014503800680070014502800680030004501800286ff0004500800286fb00044ff800286f700044fe800286f3278c4ef89f686df27844ee89f486cf277c4f189f2866727744f089f08663002c4ed8008864f002c4ec8008862f002c4eb8008861f002c4ea8008861b273400542e79396002a171c9b300150b7e4d8800a85bb1e5c00342cb8f2a001a15fc793000d0aee3c88006856b1e3c00342a98f1a001a13ec78b000d09ee3ad800284f31d6400142778eae000a13ac755000509ce3a8800a84e31d3c005426f8c5a001a136c629000d09ae313800684d3189400342678c46001a130c621000d096630f800684a717c400142518ade001a124c56d000d08de2b58006846b15a400342338ace001a118c565000d08be2b180068457158400342298abe001a106c55d000d08262928002840b148c00142038a3e000a0f6c519000d07a628b800683b3144c00341d78a22001a0d3c50f000d064e28680068313142c00341778a12001a0bac4dd0005058e26d800282c31364001415f89ae000a0aec00709aa00120adc00709a600120acc00709a200120abc007099e00120aac007099a00120a9c007099600120a8c003099200020a5c003098e0002097c003098a0002093c00309860002092c00309820002091c003097e0002090c009096e002a08fc009096a002a08ec4b10011046e25680088233129400441178872002208ac4370011044e1bf800882230df4004410f86f60022086c27d0009039e13d800481c309e400240df84ee001206ec2750009034e139800481a309c400240cf84de0012066c26d0009032e11b8000819308d400040c18466000205dc22f000102d60b180048167058400240a982be0012053c15d000902960ac80048147055400240a1824e000204fc125000102760908000813702a40024099814e001204bc0a5000901a6051800480cf02840024065813e0012031c09d0009018604d800480bf025c002405d80ca000202dc0630001016602f800480af0174002405580b60012029c0590009014602b8004809f0154002404780a6001201cc051000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17dc70749b98bee38324dbc4a317690f3e1e78b529217242c5b149b58076016415849b3827a02d40f249b19a6a0b6c69b46f599221bd464948639aee218c6bc49af99221bec64945c18b8203c24cec8b50f1a22643d2836681a70abc06982b0932f1eac44c49938d2606c41bc8989800a0dba4c2ccc30e8e330242fcc9d1922292c64947eb9a6a1fac69b462790e627ea2dbc7430e25165600082ed11f112b62c58712894b0adc50782b2892b10ac1fcc40114b60fe2216c9eb049612241da441190be216c4fd43e793d6092c23e83b487cb10cc0b4840487a3189c4f743c58c3619ba1e0c141042e05ea1dcc9eb0716102c1da43b186f613821a3c80d10120d9a07cc9e7085a288c07c40db868e0d0c4fc40d791362b1444b400b877226141d883c107b22fc41e284a5092a002c1e883e507ce2f445df8bd316fa104406b8b7f17822d442ca40d796ae2dac06d8b7f16fa2f045df8b5f16c2035c2db89e681b72de45b38b77171a2e8406d8bb6892b12545c384ad01c62e72252c4ad01c612945d08bb900162f4a4c2c16f18350ee66168c2b130a0ee460e498587b22fb425f84c7096f05bc60c43d9896e26142518bb907b212945d14985979e128c5d98ba917562f345e08a31177d128e1ec8b9f173a10441edc3cd17050f661e6849517110f36251898513120f641ed897f079926261e78b54930b242c5b2497f9646141c592497b999a001c667497599fa001467f49679a121eac685496192c2279c6ce83771b3525866cd88d51b39107e6f3841f1bd117de2fb8e0b090a38222fbc9eb0bee382c2408e088bef17dc4f7495b9c560ebc71644ab9c66002471a44a5892a2e34255890b07ca2da224ac4a512b60f3c24a495b92162d9a0b7cc0f182205bc4f6493d80f627a445749378aba0d9c3d38896921b186c39e86e6842332441088c9292172d7c04a8b6091ff2efc5e085ed0bce0de247ecd2f1a7e350469a8d371a52297c692455f8c361cf42af485389ce16b2316c8530c5916664f7897312ea20742cc48fb86f20e041b748f984be0a3411c48f78de21bbc28a47f58fea27ea47ac7d50fbe13ec3f983790fde27ea3f9c7ed0fe60de215dc9eb05ba0aec48048ef8ce60964474c1ed06f123664f58903156e2412419c83313d1096633782590ce5235e17582e106dd234e3a586150cdd22b66bb8d790d7221ec4f448a593de25ac563897289031204447c48513d511a623489ee9117279c2c588878e86170a068c33501a20cea242c985090a27ba442c9e70b8e20ac440c5d306f1039e15b83d513d60ef41da80e7014e0dba43fc0cf06dd21ae4f6841502d60fea434ca1f03c9215e0b4813903360602424c1f30272079a423c9eb081a0e341da484387460e84199483d8812104c4fc483593d220e455b883a9057279c2e382290b8520a626882b0904f20d44f4481388fa0e2c237481191fe27aa3fec1f506dd17ae4a4866e874b0e941c5839713d6178c4a489228bd317a42f589fa8bc724bc4958929125a0de42f185e513f51f866e989311ba91f7628583370f6f21dc43e83788f33227c54b88a08f2f078450c81e4881f103c4f6429185220ffa3cac9ed080229741fd462385de188a3c9c8c1119627ea2f9c49f0be5135626a83fa8f2314c42d6455d903e15723c7c7a306cd1e3640e87a3113116ee39785ba8bef382470585f7131227a23c5c73f0d561c622ddc6310ae61d0c2dd47018e0227ea3c1cc4718b91dc664881f919251da646688a28ea318643a840f781ee279a3adc6310e391d664f6839708521d223abc83d13d1158e3c389490ac51d564f6839708561d22358c74b0aa61ac42ed47538c2a1b7a3a8c9a10a2e1d3e48f8abb1245180630085fa8e930fe44f647399bee0e7c6fc4657916a195a398c78512351b661c5846c8d971e7c44f46b99aee0d2c6bc446785de119a35bc2ef08d103ce4f38a2101e5156e4b78ab112e9025604a855b13cd1a966a88d628d3336941cd8da68c873854321467f872e118a33cca6308d519661c584648caf15d43cf889f0c9f2b2c2c946458afe270c38c43a7874e387a321c3a71c3918b640b889c8c5724ac49489fa8c5326744c989fa8c4f11b452384628c4b1bbc37445718ae2149a311c47d08cd1886241861f837211a2305c69f0bf5181624184688b8b26ac2e245f98afe270c44e45f79c12122c70545f58fbe2a0c3ee45f3837211ba2f8c86b13f50e9e70c83a71c3517be30d891a8b7316e44f345e1916a164a2efc6b50d660d9a2eec51712d5176e4d085c58c361b7a2ddc71715621c722dcc5c3151e17122ccc6b10d5e0d9a2c9c5750adf233444d456d846e09a41bc456b8cde2a8c33845698fca1f9c4fd456784920de22b2c77f0fa9158e3eb8abf0fa9143628689e88ac3190c327843c8abf1aac4d086de8abb20741b345458d5627ba2a1c46713dd15061428281066514fe1bc85150ef21f72284c2890a1114964c3896c8a47185c337452186920d141b7451f8a3e27e40d6819d0ce1147e0d081b30ce1147600489bd128a26744e9451b8fb22aec3ee451993de25cc565896e8a2f23ac47683668a2b1fa43f183788a27267c4f74511870e11ba287c8bf118e27ea285c85d0a15143615f88390a1721841bc4509850e0cca278c679153e19ca26ec38b074a27ac4c884dc89d703ec07e836e89bf) (ReplayFast.packedGroup 6 0x29ce4f78483037a11a2534c9e9090601d418d46218c4227ba531c9ef093e118c52bc1c1037e0cca529c9ef08fe06ec232473b8e761c8438c4a4d8336067c290422384461c6251dc41b027e28e60bc8a3b02f528de0c18a318336067c1b74a2f80fa0c6a516c24b08360aba245c47d08dd1216242848b13d528ae10b8a25826205ea26ac8dd09aa102c4f54a21806605cc2fd4a1d8b06170a473c8e511ce0d9a37bc5690dee145213dc8b106c627a213ac27504f6246a50ccd7f1b021ae46b58d551ab5285e4f488ab104d284631887270e35283e31d85910e25264e10781dc92c3102c14183fe8977345c693448f891e12ea47dcc95194d23d664a8caa91c731b464048d598da321a260c4c118b905be0b78c388ea3308461c473982de30ca34ccc21186515062a088f5192d15062a088e3190515062a088d518dd1506260873918bd130625c84c1189112e60b784b918690f5e1be801309a60f5a0b7c4b102de308a016c00f001a0dec025854100590bae17587f10fee0b8447d460b8d1606a44c945f78c7223841bf86170c06182a267c12f024a1d421e6c3cd12c1101e1e68baf080e1a645e344b1879a12c42678bb0883f107c2fb4a0b9b9e376a504cdb71b89281e6db8dc2940b36342644a039aea3612500cd731b0927fe6ba8d8293fb35cc6c149f79aa235924facd531ac527ce6988d4293e334cc6a149e59a6635124f1c4191a410fa665883e8937332cc1f44985991e32824bfcc8d194125ee6478ca292eb319463c400b801631524b3c00b18a525865d784b0879b25841e68b8492c32e045cd44ab9c4612aa263ce21095512fe7118e26896f388471340b1816230f2227c0b11875002e058800b187d0f662278c248163258425b84c7097e02c41ec8bee92c3113c614495b889e309a255ce2509550e9e70b83a68bef38142fb490b9c0626e220fcde3083d132e6f084ca8993366426444c59b2e131220cccef0831130e67684c2897b33ac25e44bb99d212ea1f4ccbf07d112ce65e84b2893332ec24c448f9972123a47acc7f11c731ac46acc5b0e733114260cc31097305bc60f44b1978a101a0b7c69902de130425c8be7178612c20b7c16f18251a665d684cf97022e5a1e7cb15079d133658983ce89571334255895b1c6112ae2558e38899b133c266895b1c5d13362558e36883f13346fa841f1bd9133639c8dfc8997132c6f9841f1bd5132e39c8dfa899313244b08da289931a646d644c5898a25846d044c58d3236aa20cc4c50992106467d44c992ea341a262c9671a25130e26184c5083233e2262c9751a09130e4b38d10897b12f4261841919ed130e4ba8d02897b259c68744bb897612f420c8cf4897b25d468044bb92ce34321f4c3e90976261466544bb92f6335a259c4cd0966261466444b392f6335224cc4cb09322614663449992f6334a247c4c9091e2614662448f92f63342227c44f098a02c45f584bc889f05bc60b4407880e130c25d84b317d1101e0b78c14879f126448583cf091e101c227897e87230e4447189ea90ff37bc4a58df08feb364c6c887f51b220d8c6c947f5916227a21bbc8d506ee279a3f9c6ed0de21bcc37788f50ef60de427d87d90fe61fd211cc001056e0f5443f823889b327bc24d84d88ebb27bc24f84d882530dfc0b881490251189e6bb8d79115a189a296c0010f4e1e043ae452786fa14b4293453586fa14d4293406b86fa01c403548f98e8612b2434c00111f102361be80ad011a01aa424c9c3095917ae02485070bd51b660f9813910d22122311c9ef08fa1b62300c62313dd17a61bf86008bc724a449585e90bc50e260008241071208e246dc39b10e2236a3c8c5770f2115c61be857085170a2c22444df93de0bec26f4437800a10da1fcc3f913d927862c786a10869277e19f8a23067127762d78a850b69274e44c8a95114127460be8a3302fd03ce07980f681570e04055446b88d627ba231c46313dd11b623689ee86370c6c4f4495380021d72480c39f12a51e6e48089ea895f00143cd43af875e12ba41dc83b13d120de41b89e88a3b232c28e49b7800208e241cc83913d10ed61da89ea92e70dfc0944319863227a218ec31d13d10c7e18f89e886470c8c4f4438387360e0a190c32113d118be1c2862e92e30df403545fb86f600b213fc00504fd0ef61de89ea87670ecc4f543b7876e27aa1ddc3bb13d5100620089ec87f70fec4f643ff87fe27b21fec3fd13d908b61bf85fa800f001c1164403880627b2481c90313d5241648289ea920f241c4f5496f875e27424b6c96f13dd25ae4b989ee801300244e945cd92d627ba2e5c97113dd17264b689ee81e303c44f340ef81de279a232c46513dd171e2e489e68b870df4293458d8b9a279a25ac5c313cd128e2e589e687b7171c4f340b1896a02c45e480e3177e2f045e585d917562ebc5cc83db16fa16045bf416196fa16345bf40b1936e128c5d58ba902c2128c5d489b701620f6c5cd8b810932242c1e7848f080e25fc2278b1314222c520b0cb93173205841ed40b196fa02c45bf49db8e2a2a9c38c49d9915e15fc22549d7851a0a3c19949d593de268435588a4939f1ca429e85b0939b225c560889c939731043428c42871f0e3c19940f581ea279a270c37b0f42140c27049c98cfa10ea4dec87110f227ea4bfc97f164d128e2518bb28bef))) (q (q (ReplayFast.packedGroup 6 0xec156805917ae1cd4397817c97af1aac5014bd597a61482396c7270e5a05f21eac301060e0adc1ea80e106de2f4e2bf86ab014705ac09589730146276c394873503c92f466928d3b1a7a1fac68a84ba962316145884bcf934217325e6c9e701f6022407a4bcb9882310c0d481b183620dba5e4c3731103024c19a45d18ba22202544c17b014a05f2251c9e707b62a242514bc78f3e22d444d4bc5848a0ada5e1c50507b52ef607f810113f12eee176826314f10436086836e95ff1d0c57f465993de11f432c4a7393d6102c21645dd93de26842ee4a6193de29cc1d18a61108529ce4f7848308d611b40dd84d294c3134c539431993d2298418c4ba193d201f45d0848914c3298418d4bb993d20bbc5c6c48306352c86466858b112d2a161c28378940b27a45428836940715fc4e189da90ff15cc38e47f590fe1fd45c68d411a9e34ec50149e390fe2c824adc7f514091336266895a891f2cbc24744bd965e12f2261cb2f0985113e59789e287b3133422743cf899a0f620b7c3cf099a05ba058c4cd01611ce61e784cd0e7115061e784cd0a82329a260c4cd079e130225cc4cd079e12e2258c4cd079e12c2071c4cd079e038a4bac00b12e9107e43f841e899721fc2654a09971a2822503cb8d140d13163fa84c489931fd46c784c8976f2e346da4bb58aee15ec1b3405182f601440c04bb393ce055c27c888497630de4556877b12412ebe35386a90e7a186c13a836715c205d41e24ab3906e2acc41c4bad93422d6e4c08b5a974f0d3c06e836e947700f410b8a3a974b34d41758d3696d722bc5b54ba38a0a25243ea43559922083c649434f869e0d544fc4ba193d201f42448318973f27bc35589a30b99187e4f7849f0c3d2e764d0861b0dcd2e6e5e085d9177d2a96355878b0e7e2a943894b9987f629b41fe4b9784f6227a5cac2d505ae27e2127c24f062a0204413407f80fa01fc4134b91915622625c7c9ed082a05a41ff4aa9827e2aa25acc48916b12aa601e841b0309259e3708aa90dbd1e8639f86a907991e763ce87a106cd002e266896700162d4c617400b889e002a5c6c9ed1b5e0e446d844cd97c605045f243cf899a01041e74b8b8b0a154c2e14b89939630725c3c031081a2e1609f817a970725944af891a8a7727a429d883390fa20ca5c0c0950ab20ce25bdc37711920cfa2c4c58909fe0ec212ec25d068a277a5b2cb6512452de602488cd13cd2dde2c2858906cd2dd60258b73806217ea5b8c5c7031212d25b7c5d303b216ca2eac5d50bae27ea5b6c9e9049e2dae29e8826950b2a143ab4b6993ce0de427d8884927f279c2e8854d0b8d10162158404917b154c2b8440f927e103c4f5436386c622f44f44b67806a17ea042c08500d92d9615a891a96c710341fd4b6181660dba5afc67d0c1e10f2501cd4d1ac235bc5014b5d881a27aa5adc8dd12d91d7e3af895296b301f45a2440799221bfc64943cd8aa61b7a071c3cd01c6101a5abc07914612d5668c8d2896a731040d18c4296a335dc1ac8d7883270f1430d8192969f31043498c42969b31a46384b4b8f120cfa5a4c60f0dce09b433b4b4784560de25a2c13f03bd2d0e23f846e968308343744b3f99221c0c64947b79aee1edc6bc420d845e083441c423384a208cc41c4b3d827e0eea11ac757046a209a043c08701552ae63ec8ab90fb52c9e620868b1885064e0c986769407280c50c8a051b16281c2628b269677025419a4b358dda2cd259cc50513cd2c063778b00966f08b41b34b358de627ea599cd5f166335bc6bf406d80da25c2597cce5049a339a596c37d06652cae2148402965314541bc87798ef21f7a593ca0b1b6a2c84592cdbf1647372c6eb4b21883e132c1d3890b096e190c2634b1f8de20de258ecc71190929ae53589ec963714ec41f4b1993ce23444f385590a0a12d2135c81104d6241a272c4e5076109be30786ef0dcd098613782610dcd2c5e4f6840d0f29153e4f385d10a9e171a58ac48308c92c4e4f4876f1322209a588c5550b852bf630d855913561b7a447c72f15f91236246888e961f27a429d8aca961b07a40ec85ae958f27ac5568ac691df23bc19a4b0b8e4e1d6a584c94b07f90936127824d13d122de45488b70c552c1e4a584330fa92c1620a803d055d2c0e1b38ae107612c0630986e695ff1c9c57ec6310e3d2bee4a583fc890b11f42424a3582fa28d40c14af9946205f257bc94b08521f5257ac39115bd1bf64f7849f07a11bde28a86fd0ded2bce31e871295e327bc24f862095df26044f78481037211a2576c713154a1c62575c54d0ba2173a574c94907892b9e20a813f15ce05b40bd4ae7882a04fc1208add02f52b9627483b095c7086c38c4ae18c7618e41b34adf8c7a0fea56ec16b066523be04a809309691dce3b0877312a509f63ea87d904fa23ba56dc6370c6a0d9a56cc13102ca25ca56bc3850a412b564f4853313222b2a569c6350bd12b2e4f4876f142d1896309862495930de428a877b0fbd2b1e4f58907120a1dac30483789583237c4708366957f1d944a94abb8a9a1bc455bc6e915421b9253fc8df14fd2ab6496892f06f12a8e3b2852c952b067c547c03b13a1121624285c894ff1d9c2964a6b87f628fc201438f871a0e3a1d9c9eb027e106c125842d14d60eca53cc23f136d29de13189b694eb27bc24186ad08d1) (ReplayFast.packedGroup 6 0x1b2a0fbc1f703e227e2603c369180d236e30c822c8bcb179446d4a09996e086c65a40b1941202c45218c36816302c46274a439882310c5218c2e998735246a382f1101e27a22bdc57b15c9330603e821703be291652281dc997f1cf431e8712997b1e942724b1593de134c58a4b2b872e2caa448c71b11221c72482c16d16b50f5e60483d68b0727ac3cd8ab5120906862c1858706cd02ae0d0819d13f1025e29885c280cb0dbc0f9807b00bf019404b805f015532ee6af8dd7197335bc6e58d7f098a3002659cc1d0ea2312c6268b53196330bc34c483993d222c441c4c0d85de30fc60689e89957269c0044c87935a126c48d4b2f827206a40c048658a0a2cba2f8c8650be131b602083b098a301f40ef4bb785e2202c4f44a058eda2812597c74b0789292e40b88c9112d287e648820b192526164f48321143e0c8a4bdc487075d23be4f7847f186520be4c2897b1922324c6448a4b18f916be455880b114508c62d782310b5920864e3871682c3279c5d4816101c51326410824d105e2f6c3d588988987127c47744bd8992130a24cc49909790f661ec8c4e941302c462844c3976e282220cc4c3165e10646914c458986347a346c4c31a39189e35c89e90f6e1a443468626976705546364ab18eee31123c6cab10f19021e0108086962320042998b10975b22ec643496192c227b2517c9e9091228ba43fc74310fd2dd60aa8bb29553085c5544b5b815e2dd217fcb5b13dd03065d689ee8177030405d82ff067d319e350853314392a8e46f8aa294430a2451043d7801a0f5a5ddc04918cd0e6614383991775329e40c8b1099471fc446b87f715090e361c682ed048621a2559cab313d129fe34d852b0a92170a2a3c6a10a8e14ac50e4957901229fa240c9c70902255c2344751899a1d42650c2ed0681281e34d8a06993f270c5ee4c97930e172a4d1c9a30b95045608a89f8992b1a8c2e44c8f93de210c2324c878a7a321a646c843136d321e3b78991107d320e2bf888f8e7a1aac4474c8193da142463fc40b07f513166c584c498f314143374c6d98da27aa20ec41d075d31be40289ee98db2ab4304879a8ae314c42b846758d0219d250ac393072a0cca503c533183d03d64f380f5142a03da4adc95b140d31ae68a8d1898cf02bc0b38b7285d30b9417489f8898312e4260878316a630ba62fc415172a06ba030c8af1139017e02f806103c531763d387a918a5316e3978aae98ab314c389409780d2026c0f1406580ca025c0f14a7b8b6229ec2d94c538d521a9c1b34c498042007c00c81f3010d04165e08bbf020a2e6c4f34c4784362abe38b8aaf0e290ba669a82e91a6d3116560876112a50b9669b82e51a69297e69a8a5f1a6d30fe40782ef13d130f661e880f187130f64e382ef13b227a261ac9ed082a30d261dc717155e1c5261cc2ef13d11e3e3d2878e986b18f41ff4c3393de1194532846a9863233428287d88ef323143bc4c2d8e6e1c9438c4a9193ce233425a4a138306284c0c046e58e262a4438d46e38dca2a743714c2b8af214bc34d8c1e98530bbc4f4880f13b10386070836e984f077c03381e4984b31f437a8c8519312dae0498a4b03dd2c965db8b24833f00dc0cf81849527228454988968ffb2dac4f4408789d6021a0f9c1f30ff9308e241846e954f18444a48671154e19d233ec67d0c1e19da610c81510320d9a60fc8190aae170a60dcc91192626bc38289fa983300cc1574c1793860d9c2ef858f0e25217e64f885f18fa321260ac2ef093e204a5c8c80b172129de1cc8a768c67140c3198c1389ce0ec2608c407167e0de2607c80b181b22bc44c41af8566293c15841ab835606bc4fc4c0b811e25c2604c0ad015e0cca603c35d13f126d606989b506dd301613d889c980735fc6eb8d8b1b961314600cbb71b7d2ffe0498a5492df05ac5f5493b8e5624ec4b7478d8f1a22643d285de97fb09141b74bfb949e0c7a5fbc53906f12586219896097e316442c7836688af03bc51480f0860f16445f840a3814615fa180c78913bd028e5fb8301138e111c22d8bfd06fe2fdc2ae89c7088e115c22e83070d56028c4ec8bfb13d12ff61bf855d0896276413d832294ab0cec52a833897f705ac20a824506de0f544ed4135826604d43cd4a1b93d20c8c50d831c96971e145a54bf984f6112a5fbc9c70d562f5a067c0cf13bd2fc6093812317e12a7e13d889895332a644f5491f924a2a7c48f4bf581260cea180c30113d2202c4e389d8841b27a4106852697e71ca429e85ac97d710545f54bf18e4e2b6c38a4a998f362a644834bef8d5626844bb4bed80060d4c1b743078e7a0c1a5f5c03d02f520a614188288abf0254049855e97d30dcc5e48335012a157a5f3c9eb0496039a5f2c78512a52f8e4c18976926f112446287a9126d0c06180844708ba2f8a2b1c8c50ac52f8e5f186a30e52280a5f1c13103be086c3558a0297c304c45efc21703bd2f762bf88b511312f6e1b08b04957f1e8c55f4bd9835606bc06d421f843e077a5e9c747060f1aac5764301882a271c223845708ba2f4c4e38301060e1cbc0b583d4860f0dfc1838a0297a72f4c2904bd78e7a283a5eaca0f06cd284646e899f12ed0f5610d83d48e6b1cf450843d582620142183c6b512d215fc4ce4301938e111c22b845d07aa0fdc1808307138e111c22b845d17aa)) (q (ReplayFast.packedGroup 6 0x45f84cbd89ea32f2633c3670aab155463345b78e8616dc555871680a7014c4f54b418de22d02484c76d121136ae22b89e681e713ac07947458e8a00223bbc13712e51d7e3bb875e9b3f0afc1bc48bd917a367a6d4c61504591fc63bd87f10fad369e67d8cf29b371aa46cd4da587022ab25f6caa117d9368e4f58379155a099c46c4da1919a227a6cfcbed16d1075e0eb85b09b3b364c3384d9b8aae025a153c2a713a1366610d871c9b2f142c29c88349b2b140c1d84b138a7a2c4a6bacb5106de0d4e6bb83531af131b60dd8d88968f2d244868b65168e1b7a5f6c15702b636325b4c93f16d12a9e6bb8d7916a22fb43db48bd82aa05646c641458a6222f2095c1450255254e3b3878112a5217663689d08d171a2c553450d90ba1432419c53910650ad615a8d749b271a2c34983789b23086c3978d589503056c0ac85d10b1a2a0449f4d8f9922082c6494a8b8ba22dd427c8a8b0b19363655689250e9e1dec30983789b17324464c4d89826225ca6c2c6130e9d315e09f8c5687072774020820f070616c2119c2bf04660de26c1c2eb0565010e017804290ab21542e24d7d82820602312c5530c4935ee15489209aeb1f6c54087de9a9f1e244db493392660de2684c7f106f1330e40088c5113d0b0e01a85fb05860aca3f7c6f10dde2cd43f7837898f7140c636490b89ae21a205cc0b91609190e4858642822b0abc1598111022911de3c387d688e311c423b89f898cb1dfc2fa4c57891a26041da4b7d84361c5253ecc571a1127d66618a7d13e9130662b8b7d09810fa66618a7d07d11fd66618a7d0fe9278e53e89e293ef330c4fb46a599861a920b7cb7d02dd1ce65be87388a832df462b854089732df425c40e396fa038a3c1cc570f0525d662b89748017315c0058c6518f50e9e53e83a68c8729f43214d4d99863532631cc5718c5318662b8c6086c7330c6a7419d842606740c042b79ae60d8c15b4d73917613cc2d64b1391762c4a6b6c13f08fe0efa6aec53d0e52273c0eb85ac939f1ca44e78d5d13b935a64f78471092211b2689c7871249010e02185fa949327bc2368a4908c90d8e1b18d129acb18444978abc9ac71ab44ed4b1f8dde2c7a6aec04107070d8c1574053827e11fc1da404f80a6013c1c14d598272284c0f2c0a903c9354e67d8b0a9aa327bc1e881bb09ad352e64d8c6911c5352610389f891eb23d424c4d47919a2caa64ac9ef130632525e1c41b02f50eb624683ad0ede241a04cc9e7119a2f0a02bc09900ae03826a2c5531a45336e4158cda825704ac4b942ad88360ab264bc9ef1016325a62cca5f1a4929f670889ad1c251c7e57087430e3d121623e89ef091a121456885ca841f16c453e85b48417083c105836e98af315c3568c589a8727b420a8a6a9a730e4456f4d338d5a23ba02ac05506dd34c601d82d9035d34ae01d88289a4f30046e54d238f4e1ea41b34d0d82b6055c556893313d6102c6864c1986c23062690c9eb04960ee256ec16d15b923ee47d848e9a3f00bc0d74d1793d6092c68b4d1d885e036a68bc47d0779344e02085ac8c6715f43d486329a2325243bd87a90a061f6a54cc9eb125a2a62687c77b0fb5289e19e8a27067d343623e824b07160ef2685c52105de0c92684cb7d179604142604b3d871611fc59e4ba186c22e82683c13b02fd2dfe1b38c2112a504a609b8128896312c45becb7d0b022dfa666cc73190a333235bc49f0d6d3416455834713a5340e3468d2c9a0311f41c58659149211b259ec9eb081a2cf267fc49f05de120c2a18a710c4133f6048833499f71a7c350836699f30e2c47744b18962038c5cd8baa99ef27a4455875699eb10541fe4abd92422af44914afd8e962bf25d0c9e904962e82572c5b30b6229ec020821b02f52a161a98877150922062818ae4894312844404ae58afa2b92679c72913b533c635189da91af34d446b8d3699df126464c8ca899db34d4675cca31a6d33a601d8bd913a1339e16482c5056512ce45784b2997704cc1da4a098a0e012c3ed4069863601a419144b38a7a20fa24cca0909310fa6504882f19160fa464e844f195a27cc25986a50d1a27f4696895b1a7e282c6a78cbb13c5123e504848e99cb282425949b9941226e2671ca0907d10c864f4836f0a4209141904a85950a0dba670c40b13d9337e176825784ae26da66ec36113d12d5e191831f048a2d5a66dc8cd04f90ebe23c83ae99b3135c2a142f185e2203c4f44b258c7223e24b6c40d07fd018e19f80630669195e4668656900b27bc4c3880512d927d668c8d2f11fa27946a789f51abe27f46b7895b1afe282c2628b2513c514964f7880b0a49335e4f789c3102e1732035c1bd05f2023c0354cd590c6359a5a6cc9d10be1bd45a64391872227b2669c4ff0af519d627e867499a3105c20588d8999f1cf462983670c2a1ba23fbcd350fee34da666c7711931332e4f6841515bd2c6658c874b13cd332623d83ae998f1ea428187d4959b246c566891c965722ac3cf87988e6b1a5c39e8735152e2c2a3acc9ed165628f43ac478d8f1a1acc5f8468189fa1a043394cc584f622ac5824cb7938604940918591126d143628689e895ff00141bc40bf93861a8c57f40bd817a02fc1574bf79386177c508450d97ee1432624c6ab197d281603b8c4890bb27a442e8a04996b270c5f74c4f918a) (ReplayFast.packedGroup 6 0xb8668a8c1d079e02c46348c7518e2322c42f8a8f0d1a002c417844f1ace0fa469a8d3710fa0b8470b4e2993ce35145484e2781c62eac43289f50c72348a712c415129610cc3e48ce7006a210c1be873d078a18e46914df1893e33f25d7ce231296186c70943e9983a0f3c0588c6918ea31c4645885f151e1a34696800b105e113c4f986a50fea0fa46948b5106a634645e58df08c0b0bbc3024a0d98fa36e46268c71169a32142278a8513e63184352868d13fa34b44ad8d3f141a3812596cb2d11ba260465a4b2d9bce27b43d58d43082a0fec0b6886b15be388c4a584d707a21bf44d68baf0e7a0f1430d819302ea2b345a38789158226dc5964e2393da1eac6f3841514da0fec0b6886b1176270c4ec48bb8936354426c44e191762ed4413853106ce13a42704e218dd22a341374c25984a25c2343c6870d1227ea537c8bb09d22fca1e1c3c70786118a247ca6f08c9041e47d840706aa123c5e08bbf11fe041c0028d8e9c3f038c5d58e1d8e5221fa70dc0e30d31386669f8c629c2f37246f8c9710f0636ea542cdf1150a32643c180051bd5078e241807d03c5385604a834b14a935861a5833a831b17dc6b0418b91ba32d207cc8c51655033e04780f680af279c0be8a890156062c0c6849101f213ac02b80ce9c2726ac3c38acc9c171e245664de7938e27626ddcc6918e223546f84d9b842e076c5f54d6192ae2fc26afcd711afd06b662081ad18852a1e4558cf7150e20ea6a4c17518a5001e0d280068aef15dc6cd4ce59922324c1088d48891f307447d848f167e338e6f38c4096af31046c98c42956327a41b08b568a9b15344f343d7802600541eb49b9824e052c5584419937210624fbcce30831113e4dc844e897f338c22743a7874e12fa25bc3a7096d0d8e1b189f6995f0d8c6b04c6386c6357a1ecc3d918c502c60588c6298c332bc6724c4d989a31825fbc81717ed340670589ee99ff36ec4f7446788ce27ba4a9c8df12a5334e68089ee910333fc4f7440f8f4a22021d6c40f07591ade35b89ee976718ec66940bf8b1602fa59ec1591765021e00f80868d37203434d4b13962627a245ccb3d13d5179645c85e480d702b40354cdf847a337a569c6a711c218645694ccd999a300a708c82b0a29383e35485570e7a171227ac4f907b5139627a84e4966711fc23245418bc62ab429c820e84ab0ccc12a89b680df020c037416582ce0594199448f8a82123a4d2c7330e4a18aa153c9ab0e7a2cca152c2a5054d1d164d287449c1b1cf434b8712856f0b1415b8ce69bfb326447a450b8a162ab46fe83789517279c0ab8a8a9c1711f42698a4880cb1b6424180649c1311f46194b4588fe2d12703c9fd1ade256c6bf84c51c0b371c4f58db90fc22c8a701c78311a937f63be876d095d37ee4d585590e962cce30d8966941b0d8c59984c482ff0604506817e9a9b32441f44cb39966318269ecd3d1a9937e62b9873f1bdd37de39e86e4999309946644bad8a2a30c22dcc9df067e2e041bb85b894cf2c4c5338bac9a972f040838bbe82170dcc67541098212042a51acd2f1a95204651a81830282204222bc45713cd0ad63bd82b512492e6e5c98c1d13ce2ea45cd84c088af024c11384569beb00d41594de982ba055c0ad8bb09a1325c443e44ad8e7e12b253ecb93183a37a43c1800514f91fde69a8d370fee34226f9c78117452f4627d84a282c7058c2d641d783ae16b252fcd4d14be2f426f8cc030ee232621abc45d088e077a1a8cd771af20d441ab89f8978700f45e1416182c212c45ad8b9285bb065c61742b585ba0ad2656c38506dd2a3e6568ce4835706ac5478d749bdf1a5c39487189bdb1cf462986e481c301640704c4b989631826f5cb4f182137a65c98c1d0f06130459388fe978b0b4c5e24ceb85f233aa1acc08906b20cda233c48308cd379e3058c4299fb0be467e4d6d883635b234dc5330d3534ee69d8d4c9bcb15242934de391562fc42254de188722ab254fca9f055d0b2616282c9094932a664c8ca89bbb1a643c14b8b837606f4199469b8d362e2a21ac69b086906ae6bb8d791aea0d5c1a881aa99d7023c19a4ca99a52126665484991a3127d635481448c27184c49786090dde18ba43ecd2d13ca1a9468a8d671a3227d46948d771af21fd443e8d351a5a27943528d151ace34644fa8d2916a233ac3fa4ddb943e101c4f14dd9838a074c23449e39ace2e945538d3f13fa0d8c4ad8d5f141635bc4f141e183c228cc0f14dd58f0631ca6e9c0d103e531e63a18c789ba31e0c4714273925209cc5564a85980632643c1835517952a066bb8d7916a22a122a6c54d1501373e68d8d28950b21f45424d5b9a7635346ad4dcd955a24826e5cd8f000a30426e4cc4118862f2c1c08d929b8b359c6448b4d195a33943468c85193227c46968ca91a7e12641b18d1913ee352e69487f4980731cc6a549e39806278a6e1c03502f5370624c8c731952352e63e8c25190a352a6dfc98112ed25c6654849880df01bc4b8410b821627e26dec25f136d36ee248847508d1332603184d0942b086466443b593d611fc09f841b142a0ed2600c9eb0836014a591ca0b18022c8c4f142738a7220d412489bd04e616c26dbc789066936d64f78a1511dd2d7e39e8b5e9b6713f43394db1809202bc5104daf83420d9c280c5010761242e48583329b5b)))) (q (q (ReplayFast.packedGroup 6 0x10544a5857f115e044c1c88a6d07d6044429e8729139e357408e89910d2e2fb43df8b1f03721b3c4408566823b27b408983eb0afe0444394853d082a0adc69288af17e601041578d5d139e264453687e1071636e46e383ed072230745c984b10ea2031c6ef8d151296379c1e780b1001631f434b86f517da1efc4bf8b1f1c021b3c65281410c1212fc0bd85d106f223fc10c81d50426072c5d582490972130441a8c4d18e60bf463b8d87198611a46e2811d09220ba2088c9ed0226061c08889e31a4a29b43f08391172612c46ef894b1bce2fb43df80919b0e32940dc88811aaa38043b8838b1b7229b46e38c1d0ea202446178699189a0b82088c9ed082a044c1c88a6d0f7e074401a8ce71a4a0fac15782b302220fb44e880c712a60dec6298c7d030e0e2c6dc88af0afe377c4a58de71b0e1e6446688cb1182279c5d5818f06ee380460e83cf016231a463a8c89001620bc3f08dc7172612c43a88d15185e1cf430d8699189a29f45a688e31b76113c630868d054a3554181835f10fa04742488c870f96147a43ec2ef06020cec4908095134a025c43e48919bca364a43ecae10e391efe4c08cb483a338044f680c7115e044c1c88a6d12a6061c421857f03a234941be8c1d079e02c46348c7518fa3224005882f0fc20e2c6dc8dc707da2e4c25887511bbe105468a894b1bce361c3cc8899119623044dd87bf16a6312c6528c71169a12fc5478c85031e2b8439e861b0d1a376c4e88d5518f6298462989ad112226943a747bf95c21cf430d83c5032610f43e58921190e298413941d186fa252c2198ae10e7a0f143e98798830f22bc2bf80c71985044e457857f018e27b46ef84151bce344c1f988991386044c5f9804107d2010420a81db0a11044e2bf88af1132270c70082830f3223345d588c51ace34946c383f3051230745c984b10ea234541e780b1001631a463a882f022622ec1e58c6c8227371c3f089530226004c0dd8c6d1b6a30cc6dc848308ea11ec6aa87bf026230741e780b118ea10540058b53028610c40ce8187189606ac1748a1318e232940e88d4c8f7f30bc34c8c4d14fa31c46dd8c8b10be3184227868d10fa32944b8411393ce0a0c6928d87050e0a2468a850909ae0df404781bd14c611944778c7d08f636e41e8811d0fc2371c70083771296389457087890f7e2d1c19e8d3716a610940cb8199189603c46528c71022612fc7134d139a26379c4f6841507f605b4435894b09ae388c4db87890afe135c71289c318910fa60dd8e2a83b706f461981db07d138ae0988c3307d307540bd42a5854a287c1f44e2799ca3712712c3d1135a186c5664e23818e254c2bf88af1bce27b4435841507f605b426b8d4315be252c199837d168e270c44c4b4787a21bf44d6873d078a186c0c985031582314c5a34d139bce27b4435841507f605b426b8a771bce27b420a83fb10d605b419981bd168327644e184d88acf20d430485668f77186c5b244c7933e344a25bc4b7098d05d630d8e12818f2d044f6817507da1eec4c887ab0a7a1ca47118b0517b6031c3fe8beb0ece05043d48cfb0d9e17dc69186d513c1388e3dd87ab13da1054457857f1aba1ca429e817514da0e444c8894b0d2e2fb458f86cf0c12180c1bc8a7f1a452fb65f68de8968327b40ba861b0e7a1eec34b83ed13221eac20a894b0a7a1ca42bf88af1c4600f45828bdb01721ff415f8b410ece031c38e817d15c2063c6c9837d0ce2389442144dd98e61e0c1e084dd16ad38962838b729c4722bc2bf87bb0e5214f44f6817514da186c2fb8697072226443d58415129635746918de914fe2c7c1bc86090d9d385e30c8d2293c7127c20a8ce7059e0b344f141758f7605d44c8818a9bb31a8c3948a0299fb184448e4b2d8d2e09d639e871c82eb05d46f389ed0f5610541fd816d10d606e43ae41759bce27b43d58d430e7a1eec34b841515be0fec0b6886b129622ec26b83d10bee186c1e289ad04ea259c373817506ce1afc101871c8f7b1df456647bb965a0e443de87ba975f0e145d849e399fa23d601a88428f7b260465a47bb93da2cb46f387bd012227b459683ed082a1ef454a8b531bce388c5d78e251a4a0e2c6dc8391183a0f3c0588c6918ea377c4a5818f0c36274401a803d10862e4c2588751189631c46528d8704fd024624f81b907da0e8c20a8197031e06544e880351086135c048861f03de07446ec8a12854b34b44f286a510fa278c20388f484ff345463e8c89169a2a3c3468c1d079e02c4005882f089e321420a89d1006a38043f08dc71bb635542418a6100ea26b4643874f0f121eec4988d371b8a287c6c785211a160a9413f4ddb9a5a2794352887d12e2376c64c47bd9bce27b47118b2d175e3894692838b1b720e446ef894b0f7a06e44408d550ee230741e78c2f186e38043f08dc70c36389c6f48699189a32946c382e08f7b379c4f68e23165a2ebc71283ed07160e446348ddf1296361c68a8c1d079e02c463a8c7d191230bc61b8e270d3231345a68c71190a2a14630868d001620bc2278d251a5a27946b38e011b721f846e38e171a5a186c39e8e010fc2371c20a8d15194a25c468c88fd1a520d8c3fa8d370f7a1eec3388921190e24bc5308ba5006a06a44e84e179aaa21f4652897087d334b44f286a510fa23d447187831882310c59381a913c5) (q (ReplayFast.packedGroup 6 0xeb639e8697075917162a984b48b671e1c4688ba28af7141441545678a0615ea2a0cadd07f50f763c48845067d06960d2836e833305545454107919a1cfc55d8106832f162c3b441078a2a2b2427d851a81df24e4494890680af015c4f681071bce22ac3cf80f516560ddc2bf8aa302d2063c0ca8197033208b41be86a9012e0254077854107ba159c421454182d231b42a04567804a27422a0c5091a8508b639e861b0afe2b842078ac106ce314c1168d99028210540c0451f93ce1d0c4668cda89e70c2c23744e98a2a34441bc44e1988a34b226ec03713a102360e0808c875f13f43ed422184420eba1d6c60f0dde38821c1c4d718150da6421890a85c315a42fa42c990c22c6a0c3c515165213f455c410793da061c30d8107042e015c4a5873d05920e441d083a307d60fb41ee8aa3165637a446689e7181201ac421837b006217ec62983c102fa141c1ac86710b1e2242164c0571656233408389ed1296061c4f3806b1bce044410b841505920fcc170435d8e7a18ec27f83c486b32b8459b430395c20d9c0a0822c85fb2d6c035833285931cf41fd8adf02da05ac17e42c39382233c65542bf951a1ba2152c16b1b11061e4f68de700ae041c59588cd13ce01ac10b89d9138610540c383f305c109ce5608abf06cd09461c8838b167a0a92117cae1168d04464c0818a820f0afc083805711561e642bf8a6f14ce2c4c5ee89c306ee252c62782ef0222015c58982ef13da379c536849b07a104462fb861b15460d9c4f08095067a044419d410780ae0afc5ee89c31376270445587990afe27b43b7894b1bce09cc08381b911022a8c128839107d60fb41ee82c910761cf430d822f0585094655181b911021bf4042825105f22b2c2988ae1081e0d9c1bf850885d326e41bc425184a210541fd425182da05ac3ae422f849216cc1c184f30e4a1c344e889bd0d2a19da083c27300ae0afc5ee89bb1382270c45587990afe27b44a58de70e7a186c083839107d60fb41ee88c115460b24161815305d20924128822f07061c2437442e9906a0bbc174874f124226b43e58a7515d2379457042e9934a1502161c2c90c361cf4161870d15c21e441078d7309de178c4e88bb112421f2c34542c38c360b0a164c61b0e7a14e42988ae105872ba40c987cb1b99084e63e8c69185e30745c984b10d32084a083c05711560afc1818c1d079e02c46178c37172612c434c8c4d18ee31a46388c8b10be002c4178c7d190a2a14630841913da252c02b88ab0afe0afc3cc8bdd04e60b0c6b3873d0fc2371c4e18e011b0e377c6f387eb01ea2eac53e88e305d234944f98359037a06ec6528971020e311468d88fd06c60b246dc840d190214240b68adf05f90d6660e83cf016230bc61b84b10d32313463b8c6918e2322c42f800b105e318420c87eb13e61f846e389c31c0230cc47784831b7235543528ca505910c0e07a89e685fb135c57487cb1c490ba639e8a5d0fa6332c57442c39c1e1cf44d5861b159a1df43c2885115c2171437081930cee314c384826d09d208c41bc427380ae22ac2bf89ed189e0afc5ee89c314da379c24d83d105de03d44f389bb13821e641bb876f12961cf41398a6d09360b0c6a84273810a30cc5658757046a14c41e48aa30c360d6457084e10cee064c1bf88e10d4e09cc3058b41045a36641d6816d1af90b8628482a114490b2660e83cf016230bc61b84b10d32313463b8c6918e2322c42f8c6112e2041c6228d1b14690b0e1448186857f1e7c02b42b789060bbc2f942a59af60de2109ca7d11c6041a106c49f17e904464d68e0a81eb15d46d040c78a622b2a042c48d130230ca02bc9ed00ae0fcc0888085007a031c20a8de7145603d20eaccb717ed03d61f983eb0a1203d44e18b2100d6279a07ac03d082a076a05ecae103aa0d9a048c21b1659015e4f68111007a031c20a8b05094a33141ae83690f320ddc46288cd13ce02441d083a307da302410684311b62210c26b808f00ae02f407a420d818e27b40488a6d12a61f841c58db91b8e0fb460e8111198a1e644668bab01c61d444628415059234945ed8d55010a26446c3803d1bbe379c1e780b1185e06342fb8699153e31344e18c771c02084c1bd836719f62784299820d057e13745ab8c8b10be1e0c15286d507821ca436742a59a2a30741e780b1001631dc417844f180631843468ca51a11084e4f3806b108502464f68111018e33143cc88cd1bce02420eac5030e7a0f12067c9e7015a033a0e8ca8906dd02e63b38be48123279c0358091082a252c1fd886b02da135c19989b70f1238944c0818a8123105453683fb10d605b426b8a7706650216088803d018e27b420a88af010a0fcc3cc8a2b119a07442844085915e15fc60e83cf0162002c6348c75105e044410b803d018e27b46ef84151a2a252c6f38b0517b6129454f80b9172e35546c389c31c02061c3f081d507160fb44e88a8900b2024420a84a5007a0fb410b8a89074602e416184d1108606f426b80848123349466188cd1ace279c5d58d7500d6038c42187511b6217ec61785070d321a2c6268ba505d631c45048c8b0ef6024450641d59bce27b4063857f022200f420a8a9f1386061c4a583fb10d605b471184d71a9e38920e8c06b13cd061e20a8a6d07f621ac0b688ba823b1a5c58f86ce822717f4116411193da) (ReplayFast.packedGroup 6 0x1fe624f8bc887c31fec3fc83e090d30e84434409b93d22fec18e406793d2026c5fd8066957f31c46458b4c9547007c00c80890a420cea0bac94902e92a7e29e88af0b61019e04d806706392a6612583249523279c3a585750a0a2a42546c03d02f92a2e5708df6950b1a842e14a7793da05a4212840988120ff2114c229156d29160388a448df31be437b45278452149a53ac54b0b8529be4f4880d15a929b64f786ab179d299e10d813f02f529764f7899f19ad294e2908a1a93c70cec1bb87d492c3085c5c349598a42293468345db8bb627b24aac95512b21d3a0f2c44b11421e9c5f84185827207940c249518d5a2bb21f4c28307d11fee59a87fb07c10fa64b089e307d20e444ea43e987d210cc4a84a45827e2f7a51fc1370f2d274e455878f13a525861f4838b02d22582037c06f066503e640080f891b7145c46d406f9716302403741158e5e045251ac0af0bf5264e03b8992941b27ac3b68a9887d327ac50689e307d128960dc8c7c8223202c0884a158d4a27f2509c53114f51c5640089d883e71ab438a414783e6051a506c433141a29c45c74a0d886620ea504cb8b1629281e482833291b327ac303892f11b1278e14189c7086620ea4e7c80111921efa05cc8df0171087e10d821e937b2e2c59949b997161dda292c9ef0d46270c29249a993de1a8c13cc98704f1268e1ed882b10bd017e0f9805f06dd25b64f786ab1345087e522821e83f707ec5ca49538b1e281a4a8c16912d910fe691843e89b7136c633449982e612620a3c14703dd1cde39b871a929b377c2654921931633da273cd2315b60d9c2738dae92171ab438e405f80ee017a467c49713f122560dc849f0a85217e494892b1bc120ee0b48cf4904b06ec0de89d68feb1c9c67d87148f7f22ac3c7889e87cb10541f245c98ea2272c6254129837211fc094849f19b112660b8833285cb0e2c20142798b962b442e441158afe1c52060c2e5018222544068115138e09e462e8ae10e7a1c4a1cdcce50736306a1f4c9ef11ba275213fcc9918c1082e37f8aff0415030608a89c705ca03044f68a3f07be2024406857f031e2b8413f8dec86072494550892085ff2b842b342e59bce045608a89ec84ff31ec4e8411d82aa182408e422d984e0dba0edcd6b1a361efa08ac4150229046e4f3873f16d102ae05589d0822b030451f822d152a345417f86cf10163804562880d101220046c3842b107627ac3f08db9086634946e3894b16a631f460e83cf0162002c6ef885f172615fc2588751189631dc644882f169a113c0ed839104fe20ec4f5894b018210ac63e82ff0d9e36e43f08d87045a217c0ed839117da0fac2bf8ac51016203c2188a3f13221ca429e8bf31aba04740208141055e06740bd811b022a072c67f427f98d231c46428ca5151e1a340c7861b15c2376c4e88d55008200d44128483108616b40de827f00ea086c63d81df18a60c0a0edcd15183a0f3c058800b16a62e4c2588751189631dc4178c89169a113c2bf8ddf147e2a54400880b1c022b1440784331a4a10ac6e3843112960f441fd84910f560b945f9804107d2076c28442e598d231c464284991a6a0b9414a829313a228540554499893223346528a8f1b8a1a346c78ddb000a3554608882509f62dbc3ec4499983a0f3c058800b16a612c43a88c4b18ee20bc6448b4d089e27cc6b38bab194a2a3c6e2868d080e363c69680051a7e23fc1b184c109321fd242fc0c1147e00f40c789d0845b030417f86cf101a202441d89eb147e063c116483b85fe0e2c23f86cf101e030451f880b08ca294c0de8c80820f1e7c34b810685ff27b44f7880b13de268435582ff13d610344e1883a90a327bc4e18c968f7334fc1b1456d8fd634521f6c0e31756164a0b1cac502c60d1a117c2791a91082634c874c8183253411780c10d4e082440480bc854b1dbc3dc426787162c5a117c9ed054a186c4a6873d018220344048ae10cee064c1e2880b13de2b1440780bd0a0608bc20a8ae1129a186c1c883ed0716236c4f5814104ce2fb45d886730afe14e4572856d10a108be11789c70dc908be4f7822f180121461148cce8ce7085c5f545db87163202207c61b0326098636f82610dcd0fbe4d0861b0bb62e740c9826184560982152c0c110a2217c46789ed0d4e23f435689c7101e1cf44a8842914da0fc41ef83ef1002202462e887d17e20d1c06b8c4706f6140c24d8a7706ee19bc33982590c3a2cbc152833319d61e242078c7b1b061f6a47ec63b068d233e42f873d018220244068ae1138e1b92465cb3f06aa338a3f7c7ed0fdd21f639e89e70b1614144698e290a3d024639e821b01222a5c38d485f90be0304428880f09360f4453689ec90bf202c06048518182202c4f744999a52333424c4285850a37d2398c63b15c2145c398474d98d231f46268b1d1509002646389a90e9a0022402c9ef0d3a2012422c217170903064f686cf13de1aac06089eb081a270c41d426192462d941308378907727bc35580c113d626844ea85cb0722315a3e5cb3915211efe6948d5a8ed3279c5d58212895730440018d8e874f0e9c2554757811203da370c51719691b56394857f16591b3e02b89eb071610340294693838206fc640460f81c62eac2f9c8af01e9178e3498670875f14541d745d193ce1d0c3cf89e70b16233461885051c21))) (q (q (ReplayFast.packedGroup 6 0x156059805490c3154443088588e9327b44eb874896cb26ac3c3891c8b8f279c2ac88c90e7e162c2e34b618c2a1cf458f82be96b705a43394967935a186c4b34b5998420a8a12ec49b05de09725a6c5150be9101620a850908092d1e3f4851a9683377c5978e04926f105401e80d28c3b270c2c88125024624da247c9ef091e11a20a7c61d029e1b7a59cc50910d92cde4d6849b0c321d3a566c9ad09362b32599c73d0eb52cbe4f6842b072e1002291c5051292148a2d7c8cd0b5d2ca62ae89ee9637085c5ac48cf8922233a582c1bf0382275a202c16908092bfe59989ee907320e412682ae95cb00d45444acb87220e2c4f58981101632d2520c36709fe2c0a409c0391025221e092888687b30f6462080b1079e30745208c4284a30e5c12842ff82460bfa563c12515c904a609489ee91b7049446d4ab18e5236424dec9bd13dd0ebe0aa83ae823b057408e48bb917627ba25ac4b513d11be619886f894cf270c5c8494795fe27b2482c72f14cd0a8e46f82a2912b22544f745678c76159a47ec63911f920ee41d89ec87cb0a0c1f24869882a27b2110c3650441181630289ee81df03bc4f54745928e1d1233cc9ef0cf2118a2adc55b13dd01ce17a807280db02b403643d787ae27b215fc2bf0dcd1c0e17b886884171c0c1054807851e24122bbc8070aed155640385548b931724659407b80f6026a555c01d00322f2a543c023003e2f2a53ac03d145526164f48245068a2612527cdd303dd28f654389e8945f36dc5d14051877601440c04a1b955a0de43be891e885b27ac09f842c8a5314a453a442d883610b2201c9ed0e9228f42014a078bfa160a4c6c9eb11ba260c563498b9282240209dc13b13d125ee24c87548c832504208463f931626344fd45ad8c7e19042d6496d8f56338453548f38f56350a3facadb0fe908ee11d8256848727ac24489eb04862b2a443c61715ca23cc49141df882625ea0dbc075036e077a2c3c9e709fe161c44343ab8d46260c4b5405180a22d821d4c9e9049628ba09dc23f063504360a08cc080d30eac09d83a9143601a408649658c2a36a43258676835f10540d7495d8b16233406b49458e2e2aac38944b580f60e261a4831e84c7098c1c44103896a040c2e748b993de270c40b896d159e2e7a447c9ed02e20e8c1fc486d93da102c1c58a6a811b3234199407380e60232165c9c3140d0b0e39f894505850aa615482cb0fad219e3d580f48acb01ec0f0445d891a120c4b5445b802e004426b849f0669111e1bb889a86af1e7c5d6433990ce21b44fd42a38eca2f92127c7890f0e0ce20c2c9ef0d3a268428c40e191ba27aa06fc9491599032e326867a81470ddc462833a81070d545e54067918a159202ec6a317c5016e2848d1f066500e601c89c70afe1aac4ed40399bb2019c45c8a7113d6103402980df027e111c22e821b184e26cc1b780e10196376403389eb081a04fc10d8357117229c402980df08ba111c61389b306de028c4f4880b010209344e38add07ee0fc402d805d0afe22bc413889d12ba0ddc579808300710386028872e80731d1c01c40a384361cbc03a8add00a1019e6ec845b088e117425384a9138e10542bf8b0501c21eac60789e90146078404d818500ce0d143978d9119d20dba0c2c9c70afe1aac4ed40a380ea01ec051850881c303842bf89c70d56276a070c45d088e37640c280e1160a105422d84a7095229c43978d91049e1054405805707fd093e4f4809b19d214820c2c9c7030a281c4f4418581c22ac420a80cb138e01d403d80a3066600d4157827b165103865828ab11bb2032c223845d138e038412789e900ea293c03d80a30666105401a807b0afe1aac447873d13a22b8c0c289b481c32c142bf84151bb2116c223845d138e078458d82a3140e026c03386ab12ca15fc070888f13a12c6e58d86ab007611742238dd903c215fc22d89c7140e27a4033824512ca0dba594c6ab0afe112c40e881f1515093e4058981115e093a58dcab1082a06bc08889e8960b15fc4e38c4895ab105400c801b1a5524f613d89e90a42026c191893d17f9020e04188f895631e7c4e38bdd138e25a440f881d15152936035884689bb13741b74a11842e3142296c51706ce15742964a07901627624afca4d1561211e4eb8a068eaf03740668b7a87af10cc1418b8e810718f41ff406d810601b2100c9eb081a07f665d89ea81cf279c07d8756811f023c1eb40cb850e271c538844708b62b5406581fd0d4600044db878904c6039c40f89491706185c39e8bd481cf0804034857f089622d420a80e71306062a100c27b08961644100474193061472100c6a300022fc42c788ed108d07f656a823f13d1021e04381fd040227e228ec817142108e63a0851c81972b544f4823f088e2b544f4895f00f6000422d845d14e2271c58280cb163609ec45a8415055e08e4020857f12ca1ad435985df1a46140c5814b1b8afe0004225881f12d22a2a582c45b14e20a1c4db496593b6086c3978cbf1ab1257e56a89e908b6111c53889c712be08fc4f4495f863609ec00b80150a1226dc3c4857f089625944af839916092c5657088f8960b252430d891a95ab2b54120811113d52bfe2158b8e908f17dc5728141108d2b9630b835895ab111c0888acb93d604fc4234ac5848a342a2d7c79f0b5d1fee4e389c31491) (ReplayFast.packedGroup 6 0x252428288cd13da24d420a80ed01d601241598c2f0fe208dc20a833f172508de2588cb30d32322c3c18a87164e3724175847701a100a60e58029126a27b2083c625020d073e0d1867a82cf27b460e8bab01c632cc6458167039605b411b8c2f0d321e0c5558b4f016e073c339423782ce279c6d881ca82cf072c4f682891756038c6598c1d1916072c22a8a7d0d3230bc0b3886907fa063c01a89d083972e2c1d089ec81b319a432d8c2f1886081a05bcc69037231c46528c7d190a25c46e58c98814303245c589ed01b21eac06480a1016e038c2588bab17522e4c6048415067d02de4f6816d01b21eac228845f08aa32cc6458ca512e208dc01881b9039600c44f6816d0f5602dc20a8c1d0ea20ff40b0817d191a1d320e5cb730a0e072c0b68031082a05820e5c1cb042e0a3c4f380cd01ba1d5c1b5433f82da11543a58b7301d603b4018838b13d60e5c228845f07221ab40dc821715fa034419f436b9702222a147cc7d183a1d446598c690e9a31c434c8c85185e082464c423793da2e6c11b8c1d0ea227b40b687ab08aa009420a83fd037205843a68c8d13a108de0dc816d039600d420a8160839705b43d58c1d0ea21d3434c8c2f00922d9a0b0c1cb039e05ea06cc0d9072e27b206cc0c902c22ea40718cb31716322c60e875113ce0364228845f194a25c411b845f08a2279c5d480e319662e6c0dc816700621ab457e828f06d610544f6436b98fa0dac63489d118e228c46428355193108de61786990f063104621823713ce15cc3a18021051e182c3ab854e846f37245e5845108be0e4435689ed071627ac49682370d5a06e457e423780c61e240dc874d0606196c70e420999220d540e28a3682c3082464580d902c22eac0648b8b08a2117c1c889ed071627ac144894902ea2fb41478236867f010c30d85fb02fa2a24283804906de2bec1c08bed1b390a3e06680dd067d08de0718c1d1b921e0c34c8c2f17762e4c26081051a9632b447f416181922e2c22a8237051e03242c5800d0e7a0e4460e89490a0a23344f6838b15ba27ac0b08bed15d62d5c3c1869918a230ba11bc0c91716003439e861b08a2117c1c886ad0b662524282823701922e2c14489ec846f162c46689ed18622e8c1c58add0f120c044f584c3066a018c06e809501ca173c55b804303d208dc5d7836e851f0a3c4f6436b839e072c51c42099966038c5d588cd13da32cc25880e3175615cc06480a1172630243a580d908a2117c1c88c1d079e0e2c4f58209006205b44038ba30b6625242828bed0f120c040318aeb16ae0cd406e8c4b01d630dc5b98c2f042e0f8c57c420981922e2a103cc371895036606480d901c62eac5d48b8b01d203b449a89ec81b303241bb824d0d5a32cc64581bd171632941bd89710e7a036410b8031040e03640648b8b037206f44f68add0411081e4f389ed15ba186c1038ba3129214143c08211025e18e42918b6f0cf6060e0d181828423279c0d085c506cd081e35689e7037227b41c589eb042e1cf41bb845507220dc41b588250b16081c0e78abb02f632d420b8902840f27b463e8c1d0ea232cc634874d18e21a646428c2f193210cc6488c9304220ff4103883c996b2ab45ba4209842e30743a88db117d630bc0e7820899630f8c0bd40d9983a03245c58b93173632c406c893513d932c65cd8c1d009203b46178bab0d3229f2655c347165532566528a8e991b063c6584903920627aa645c1b9194a3702509c8af0af2284a60cc287136d2dfe1448c1892d7260c46e896a8b73277c2dc89e68eeb2e4c26047618eea1d845bf4c7f915e330a344cc89193918466208c430d1e1a544fd414582460d1c0a243458c222504344867a834b0d145ec81a498f7210c15b4c6d93d20bbc241809a98cf22bc4f4850914f1315e12680c098ab0d844f4827b101622724fac80d13e931464f68433050620ea030c80b00c124fe49f8c23955a0c0a4d1c9a313cd217e24d8c228cff19fc4f744f593ce2ab442f84f49837097c53c496b935a127c4b54c0f8cf2118c4f4880f16552da64068144968f24b44978b6889f713ec5a34a4b9386292a107c729041d1f7e36c841515aa2f141b741a7834e1f7a605c379163e15443754c0393de127433c4487890e10725fec75d0c1b052456c41138c1a044a5acc3670f1e2d6206cc0e901b22eac5df84c0953727a403e84830275241e4f786b314b9240e4838a9b120506663a18198978704fc5e14bfb93d2148404d451f8a0a147a107c537041d2fd64a5840097cb38244f7451188fa14425f1c361007a28b22b7c79f0add0146613805097bf31fc4f64bd59296100a5e7c28319952f2604a809312bf279c3a1858b0f951e7669188c50fa9159e1b3879d0acd20ae20a82831a610e264f4807907110f6e41583db03d20de2467c95f02f9124624b8491119e20f41104bad8f562c825d0cccb11f1066e20a819b13a12e7e5d48db117252e7601a8ae5136a05f25cbc415071e04fc6e14365938e162c57641df86ca077a5cac7a700cd2e465d089e8970f0bbc2908340970b09046de4511893614425c1c73d18a92dee1a38de28cff126c33f4b6f86ce050409f835911c227aa4c5cb8b07420f4249ac16d05122d9a115c6e704561b7a172c9ed08160b923ffc9ef11ba3252348c93519f9158e3ff86911315012e283804b0ac5)) (q (ReplayFast.packedGroup 6 0xdfc30b83330cf62dbc018818287af29d4199439f8a0a23345754339803a2b12186c0d5047e3022117c30d102a17242588b930b4a16ac2cb839f119208bc40089e9102a17242588b9311260ce2117c89b15c212c45c987431192165c2cf86e50ab208bc2e743398b52165c394870d0e1229042c48339090627bc4e188f886732bf403e821f0c2a2dba186c9ed119217242588b930b2e16ac2d280e317520f3c44f889d0f56271c186840709622e4c2d585971192227418689c70b4a038c5d485f90e1227046208c430d2a1a3c4f68afd07ae17c419c8a0519c5101e6258c37185e05a44798bbb07221c942fc8709138227bc3aa838b108627ac57e807313d220d442d84110c3626944a08abc87af27bc0dc8cf9110220d44f5439f91922064653870911390e7661789cb040d0e1e55f8a8e86eb200440d89e909060d0a1b8c9c711390d0e2348a710a850cee4f68c5114e20f5a171c421084e27e203dc52100f60dba147c9ad08d108f6392873313f5072e00b801113de0e7426c41c586e2295a05bc7871292331a02ec8dd00b9027e4f482f514d1012e23f838708d500b64f289f118b234b2012cc1d005a279c5d480e319661d446458b9b0e86009463481b918e2329463e8c8512e21d3464c8699185e15cc4f681690096007405b809f16e900960168025038a18f44f387430ae6072a0e2c9e70e5215cc596409f919a279a016c02d1756038c6598c1d1916027c4f68169038a027c39e89ed02d215fc01281ca838b31a40dc8c71194a31f464289711932324420381c5047a307400e8d4b00961dd211ec0b702ae23fc2608b5b1725072e4f681c7039503ae64e8a251911027e0168bab01c632cc6458c2f183a1a644f6857f0f062d3c55580b7051e1ca4012809f13d6071c075420993561ef460541678a420dcc0b3409f805a2eac0718cb31916027c4a48c2f0e7a307434c8a7d13da1e0c5a78aab016e0a3c0d68a871886310401286ad0bee08f40ba89490366186c29082ef02ce0dd41b68a230922093c06f89a1041211b211ec23d13d222bc4ab8991017a048c4068b6d00ad08f60e38402841311cc23c89f882cf186c1068167012a0cec0a2833c82cf2adc4b386f11546182a0a2c789159903ae4f6840d15be2cb205dc9ad1219028628289490c720bec570404f964a14144a482fb1629012e10b8d8f006e0822017c9e9047a012a016c1bd03761d2c0128c1d0d5a059c4e386e5194a37e431c897103721414050816708b61ab43a589c70dca18e44f6814513d237e40dc861b0f42269c2a986e905c62bf463e8573046e1ccc25384a918d232944b8863d08b21114226859f0ba617545c9839f096232cc63880b7190a007464c802d01d63394017836d06862e2c05d804e88b7154c2b9874b119a173a050cae1067e2e4c2588cb30ea2322c3a680a10d3230bc1eb82fb919a1e0469187d482cf00940dc816709861d2c2b987291215059e652897112921d2c0b386ad109231a463e861b08b61d2c0b386ad109209b44d683d105de30fc4f488af05f6171222dcc930dce1ba464c89ad0b7a32141e883c518e20bbc61f88f31966183c4f442fb91e603d2136c9ed0e96186c36f822b0b7a16fc1e2867b02d2116c479826d18622e8c3bd88e882cf1ab460e863d0c720bec5c984b10ea21d3434c8c2f08b6166c5708781119a059a2cdc61b0d621e844d683d105de05144f442fb93da1ab430d82fb149a201c0008ae10d621e844d68d5085f715cc3a5861b0a0a23340b3878115c2154c35887a10b9e26b42cd83d105f628722e2c94910c9130e2b9874b004a18f44f685090395116e4f684330e910dc61b9809304be116a0b3cba30f56332a04fc167013e27b40b681690c7a0dc42618bab0e7a009435688491175130e6178c1d01c632cc34c8c8b0f062aac5a786d5016d0f8e258869886e31cf431e86ad138e1b9218ec50511a6233418e85050e962bac13e416782ce06f40dd850913d9059e0b380250d5a038c5d584b113da2e4c19f89c7082a0fea1b5c55911a2173a19fc8cd0a0a1cfc2b98719164a16ac2cf889b063b35142e7431b93da105459742eb8e5214f44c8811c82cf009460e8cb31916059c61786990f062aac5a780b705d6071c4f642eb8e7a15fc0e5428f8e7a271c08742378d5a271c38c41cb93da10541fd89c71bdd071e14382891715070e3f387e50df21c0437b4167804a27b421580e913da0a244f682871715043e2bf8dee81db15fc67940eb992233940e3831b021e0c7206ccc1d079e32cc06c8e1e81d327b420a83fe81cb15fc4628bc681a327b420a83fe814319a432d8c2f18863772014c9e9068e2c4a012c029039600945d480e31966322c4f6816d173600c420a816080af0d1c02b404b8046007452989e8805727ac3b5892d120500a60e580251752038c6598c8b173600c40b3858b0e8631a40dc8c71194a27b463e897102da32140168c99003a001420380b709f22334442402582ce072c228845f0d5a00a401580af004a03a40728ca5172625c4258804b039600a401289ed082a00ac0b0404b805a06e457e80d0805b32cc63481b918e231f41478c850386362a014c45f08a2072c0b3802913da05b401a8935005a03b407588cd00961e7c5174029839600440068035005200b456e89ec8053072c0b38029006a0284228845f183a) (ReplayFast.packedGroup 6 0x2b1a327c9c3190504b60b8812c80df15d4037441191c2104213ec27d13d90fb60b583ec84cf099c4f6404b809627ba1d5c3ab13dd18361408b848a230bbc2884593931e24ea10eccf913dd077e10e81de875f054c1d7434393de127c0e082f9068510261a189ee876b00441da411391c2044a17fc1b50c1902e640180b8820f1cd40838c1d079e02c463b8ca50c9e27dc5478dd913de1bd4075865b0c8a27b407a8d15138e1e7c4f78cf9110227ac4f489570bee29bc17f8366820f19144e38dd913de03d468a8a970f3e1cd465980e308122eac25d888d013a1d0c4a48df319f6164c083880d093e18844f4440981c62eac45a84088a3f147c4f341978f3e22ac1a3819685471e8c40a82a28c8b15fc394869713b518666528a8e830b23740c24387905e0e1a203c407081116ee54789f6870f0e1c4fb40f581ea329425f40f58b7630741e780b10c9e32cc0718bab00c21d2c005882f18ea31a430c803d0ae61a5c4f68b2d0b12105431d863902c2191407a888113d116ee33480b1099a038c5d585bb0e5e18c43a185730e3a141431989490d4e1aa417d8c528cd3002c3348c75105e329425f468f81c6133233ac9e906c2091418c46698e6a31a207ac69b115e0d1c69180f48b7702c41ec83cf099a30bc60e80e3175616ec19d89ee8cb731f437a86888caf03ec03c80d48bff1a5c09786350bfe236a327c00b18ee20ba176c2ed1835189627580d48c3331f4005897f105e1bd46348c748c1f1cf43a945fb8c721d0c2914277882a09da2f8c63d162d17564a4868113920de22e7c07d090617260dd8be08b7f00540068b8b148900de508821702720dbc27580368b7b04146a5898911fd02d605a879687a727ac5fa892712360f4c1de45af929202f200ec02300391696241847f13d21d9c4f5459b83722d0a2cbc039138e26a226fc80b09bd164e5708e1c8b1318f443f45858f56227a0a1c58b138616ba096c12d02860e8c4b941d1848a10540e8425b84b627ba2a1c71b152e1c72292c9eb130623744c68379156a2cf20d3c1a70fa9061e3cf818689b31a5c39f8aba8987297c69d44bb987e12465db89ee88f3186c06f446b89060d0c01c839708dd11a669d8d3d18b212ea136c26d13d10ea64f483610751116e4f4826d171504ee66e813a88b3279c2c285530f9511365f88b82876b27ac00a83b4888b27ac0de8b8b076b09041da402782da009c65844418ed612bc43b834b13d1109e28a851b129213f4564442193da05a45974411925e281a204c8cd0d95101e3d787b30fb10fb61d18d8887bf0a2428488431b110f5e2bf8c5a87630e3c58b439f8afe2fca1bfc9ef0a4a2b44428434f8d022a7433a434d97822efc08285e719d90cfe2c08712863b35dc4398d7886230bbc42f430d93da0a0c3ac425b872e300a00ec01d04b62e1a178c24706dd06ce0d9834e855f11fc44a427d88461022061c9e901861b3a136c36115350186030872f183908be2ae85dc83070e4421640d1955a2b0459b40c981fa00de01b80d481870934413409d8f4a2eca037c74b073d018e2ef8b1480c31cbc2e484b1172616ac03189ef00de27b43d58657119a165c0718ba9079e086c01e809d09622e4c32b803d0b5601bc3d487ab119a165c0718ba9043627b420a80610a0a2334061406199c603ec4e1844b18aa0184178855d055e0e244f4837f06220c3204ec415189630dc6178169147205f4544818f171e0ff404e89c50896315403082f1055e26d41c489e90622032407d807798120352037c64f01e9018e11785c9079e1cbc0c18c2f186e312c4f68063030601dc13e88cd0a0a12c45c985ab01c62ea43d580f505e203446718a5b051201ac136806e84fb233428284b11726165c20a827d018612c45c98b57063a271c62e833e863b27b420a84b11726038c5d4821b00d62b741fd8bc307fa0e441cb89eb12962fb213ec077119a14142588b930b56164c06889c70a0a27b42588b9301c62ea43a1870d04fa01ac4a5827795ba0ff2136cadd14e903462588b930b2e030e3a58aea80ef27b4000801705ee0e8403b87ab04d901de4f68001119a14142588b930b2e167c2d5841500ee271c1b883ed0e86173c1028c5d162901de4f683a10806252c2cb859f15be1d0c18e4063988631040d981ad150e2aac0c189ed09622e4c2cb859f01c62ea41b98063050627b2031c505119a01dc17b83a104be1c0c3a58aeb0b9e338c04a8063067a125c5d385c5094e104c56f407789622e4c4f680e31752201c03b806b10862b740684089867a277c04a89ad0dbd01de4f6842f09622e4c0718ba9100e06b403b84b11726038c5d483a3149901de04484a700ee0fc41ef8bcb0e52096c5268b8b1456030c5f084750882110c4fc834d13bd02262588b9301c62ea44f6886b149901de0718ba9011212c45c98807094e12a41a78729187a29345c5807714aa11045f0418393da060c1d082f7002e00042588b9302d2086c13687ab11e603440c783df151909b63a1850509622e4c2cf8597119a173c0718ba900d616a42d580f50b2608144b189c70e1a1c2458186fd07a226b430c894904da1b9a0c1c4b11726038c5d4806b13da05a419d818302d210542588b9301c62ea43d58bbb07ad060e4a487430a0a167c2cb88cd0b9e16a42d5821b01ea164c5d1820504ee1c343848b030762))))) (q (q (q (ReplayFast.packedGroup 6 0x49409383f2829f23740a747b3901625da3d7c38b072e37344f547a58ee233ba15cc24b05711e8e1bb8b2a8f430e4452e45b790c6359c6b543758f02069a0d9c58b0b6d004e03e8b8c801f27b4009800f02d60dd20d6cc41188606b40d98bca8f171eac1bb88968cd3196c6348abe809b141c026419f842e04fc2068169033d0cf60978125158219a219bc33714ca0cf2023c0b3008e0dba300c2ef0716204c30045a5938e225a18bc9c3062d0f4e3188b5e82a323ac3c08039024e052c0a889490f160e5c2bf855d0a5a270c12685a51342186c3708c49124e23c45ae83d28f2f1cf4104478b8f0223ac4a485ee80a7103402945ef934217ba3c1c9a108f11dd6407880b08c5015637b8dd1020a338a023c055008e03da3b5c169082a2a523b3c5af0d4e2a2a2b2c7b90ebe0d8a05dca4908ca11b435680ba873b12c41ce8c1c83eb07d42b24761985e1d823a8ce190ea21d7e62c8d2885a7162c52542b385a6091c15947598f1e1d7c1b346eb93de06e410e469193d20d1c41a4645923a1a4449944b18962312c6268a4307c512764d6849d124916262bf8cf08af30de455689088a6b23ec5e58dd087ef380c677870303c31dc41db414f9302202c5f7411987220fdc4a388dd13de053c4e389ed11be23845f883f70232246448785af0e7a02f410281e115e62b8c225827b13b227a41778483096a09ec20a839908d622d45ce442b93de126c233873d12a1053e1fb8919121e237c46e839108562b041bd89ed13de22ec009801712f6053a215c3f711ba27bc1c8837d085606ec45d8011064d10ae1be83f711ba0e440e583268407046421582030246237c29a89c71b4d14d6215837d07ee23744f783910a6a0bdc1934535872223744f7849b07a110ae47088df0b5e27b421583f7072205a407443f791ba27bc4f683f713d20a24143846a87ef23744f783910a6a126c1e889ed02322464470890f11be271c1fb8579040a0d1c1e185ae8af3271c4ec453591ba27bc24d88dd13da0a2429a83910af2354446e839113da0a2414385350af227bc26b82f915ba0fe41e583ec8af327bc3d589c718190f0e1e18bd68a8327b4215888e829f048c570814e8a6b238446f8bf08a3f3544042404d809a19ba250c72f0eb511ae177849b171611aa1f9cbb50e5e214a1e3c9ef0936119a0f0c6311042194433b414d8c7616da08cc95f11ba27bc0f0811913da0e440a681cb0cfe0fe417c8adc829f140c39e866e829b23744f7849b03c2237c47089ed1232244c48789c7029e053439e83c687930d1c4ec43c7921e18f446f88e117e202f4389414d91be243c4708913123227b40f088dd13de126c4e3814f017a237c48788e1122624644f681e111ba27bc24d89c7029e04641c88bf1066216bc39e837d0e2630d4284814d1b11053e39e816907860cc40a786eb044e2daa1e1c73d17e21aa46298c5d15c2140c5578b030cf60104326841503462742065c0cb16050b8e56d83d683ff271c06b41f98fde2c7a0f2c8c5103221620f0c6ad11ba27bc48c891303720cc208cc8dd13de046448989190d5a06e4198411993da10ac46e83c31232244c470890f11be147c4f78bf10232110c25d82ef0e7a27a44f083f30d521bac29a81f903c104664f78bf112be271c25383c907960f1c2048119118a20640f286a913b6170c2d1411993be1cf408c83f30e7a1284049836d05c608940f786a903fe1baa28fcac115c2140c39e866e87e71aa436f43df918a206444b4187918a061a1e1c3c31232244c46e89ef0d5a1cf428f43c3878615e41bb83c9078e23744f78391119a279c4628ceb03960c9a1e1c8dd122624644f789ed050e0a242a083cb07e60f0c17c8287051215041ef457993da0f2c46e89ef122e246448983910af21eac1f9828705122bdc2818ac106fa14242a0813112e515e64f683910852243c46e83c7122e331c560837d13de0f4417b83268a831ab452b83308a3f06e436f40978af2025a1dbcc7d1ba10c9e19389ec86631cf436f4327882a150218bc58b0f150c3e1dd8a51076d08262bf86ab0e25059e4df8327062e0c3c198862900b9041e5c5821c81b3279c2c5851e805319146ec80f5138e27bc68a810713da1d9c6178735183a0f3c61b876b0ec2312c5d58ba91882310c5558a87164e2d3c403809d00c21d0c4f682830eb21a5c30d86d501b21624665863904ce0e8c4f582090052134c0b3476b8e6a30741e78645138e37644f789ed01ea345465285bb03721dac2fb86d50c7a18ec6cd86b700511dae6ec89ef0c8a041c4e389eb04ce18f436a4767820e19144e38c5081c7038c6258c4d1486386a3b0c68f186e31341ce8c1d1c351d5e3748dd5139630721c3c975070d16ee00586f9105e196c2dd475382a2221a068c12f01a105be347816e8ea33504631474d9a8232ba1b1cd4106c51d2669f8cae805b3114016471b988a34ba346c68d00591c2664d8c608e07326c4b843d987b231d2380c3d918ed02c60588c748df302c463b400b8162002a260c4c111a91bde26088e28dd3130463944b189621d42266c4b10999038e07187508113289c04446cb8ec20d9a03dc07b13d10ec600a8c6684ef09dc4f64375876227b217dc37513dd06960a882fa823f047c0d240bd8d521a9c05e46b1967227b234cc98b13dd1a5634f8b6083430684520466982a2) (q (ReplayFast.packedGroup 6 0xc6e426884f06610c1e2c5873f15d9080e4f6804f0e8227bc19d804f0e8227bc0b48415060e080c1cb81a306360f7c2fb89ab0d2e1e1c462873d0c362f5c4a489270d96069c4978c0a86371eac4a3430782ea013a174c3070b162c443fa41fd83fa27aa15dc361064108864f58aad0c121452108c7d715861f6a0b1c9e7119a0842051c221187101c63bd87e3086d013e02780a300e21c9c18b40718576058c03842bb809e270c18d4163809e058c02780a30b16270c18d880b119a1f620b1c11113d5028e174804f0d46028c4f689e71b62270c0b183070bfe21642ae89eb08160aec2bf838b02d22f4c5ef840102a20a1c3c587f506fa14245c889e1012a36ac0c889b882c7028c4f68169082a013c17489e71386058c51d80a282c727ac0b183aa8637013c15d80a285d3271c4f6804f0072028c15dc3ab13d626843518c9717210aa624c84948443203c6a3404f8e6a013a107c6970e7e0d920d1c9c7165d013e4f7804f13da05a420a89e905de233c05140eb9376152a05dc413044101c605189e913da05a420a82ef119d013e4f6816913de028c17482bb009e093403882bb014627b40b4831a80e320ec36784bb01d5013e15d804f014602ec10789ef05d219b40d187ab11e61ea434989eb13da0e844dd89c1119a162c4c8873f1102180c3cd89a31776295c03841a3814627b40b480bb041e105415489ef13d60ba433688cd0a36068c4f6816901460c6c15d41a396121f543bd89ed119a162c0b4866d082a1cfc0d1431b882a366c53a83430a110aee05189ed02d202ec1078415055227bc4f582e90cda23342c5873f057609343b680c107fa1eac0d1851a857702ec34d873f009e26ec4e080a313da05a4107841513de27ac174866d119a162c4c882bb0f56348c34986030f36058c4d142bb81761cfc34b804f1376270415488cd13da05a4174866d082a0aec1c8840117ea2c1c3f98911122a1b9a15dc0bb055223344f68169041e27ac336851b0146105401e899106360f0415d431b855202ec46689ef13da05a410789eb05d219b428d8991167a1cfc05184150b16058c1ed41a3807a058c4e883db0346184a027c0bb041e0aa4466858b01ae1ea402742e98552083c05d89c712ba1ea4027c9eb12ae33ec34d804e85530cec4f74295938e1e7c4ae420f9476028a05dc0bb0146279c4f6816913de10540b141c793de0bbc311416380d629d42c940eb9b36187a05dc57f138e1a5c67940a3814627bc6ec40a38e6a02ec4f585f7183a238c4a48dd90afe1ca465286970daa276c31d86670cba184c0e3829513d6197430989c70cce377c39e861b0d2e2e4c4f681691c02252469280eb05de17dc4a4857f0e5222bc54f899112ae058c0eb8ae113c2149c04a83790eda1dec2598acd0696028c15440eb9aae03ac2bf8729116a1e7c0eb88f10fde083a075c31b1b0e1fbc075429593d222bc54f899111b5071e29b852f06ce348c3c087d50fb622344418b0d05d103ae266800b09621be44178d15097e196c547868d1a061a944438e19069a13643fb40bb93da10341c5816911c637642bf8729194a1a5c4ed89c70802063c14a89ed07161bd45c98c1d096234942668d670d720bbc23e8be519a602ec01280eb0b761bc4377802d09c21fdc3dc89fd038d0a564f488af073e01044e8429386ce2b6c60941c785de10540b4838b04960e54436865907f2361c06081c71a6a0a54149832291c7376419d89ee83f707ec26848ad9ace28646b7875f8e921d7c3a6431d915a0c7447145ed978217b45df48cf93d2120c46748f18a2a343c1bc48e98f26109a471c6870c4d233e10b88ce91b7075c348824902c6367a46bcd2509c2222a045c08b0692295246ac2ad13d5234e12789e2852b34d4459829512b1130e68d8d2909851cde3908736919f27a401e88ce8dff324c37f8c9091a3054c0aa87f69167006400d88d6911738642b6871a875727bc4d083aa910f36e46b386b91c0d220634d895706cd071e4f486b91ace27b420a8e011aae38646b78d7f098a12f45a081c7104d164e4f68db10b25116e4f481bb09a6116a40dc34b013512be43784ae8b27210c40d454b9166164a295c54b0a562a12075c6f901d632523a8c4c51c022c8a202c39708090e0e4f682830ea101c642183a3015a01c41c1487f8626015a156c03d06c2092c5f18a590559023e047884690e7308443943df8b1e0f7a43bc9ad04551d661a38758871f00d41c7420f8d2e083a439ca7f06cd08a61158378841f1bc4114820e90d3380c3d2486593562c0242fcb35057d216e35189ee8ea31d444f6466d8cce19b22a4c6f10a922ada42cc55d1306062a336c66d0e521a5c2a1485381c62e7c25847418d46270c3a048519a761d3238dcd190e3520f64f5844515fd20d66ea8e0282ef06240bb4751886620ea2f2c5e50c551c6e38d8750869b34545d580e30ea2386468c834d0dd2309224ac9ed072e1252413c9ed07162d8a349c3911a850e561c58693182907f61ca81fc904327bc24d839708d91826304858282ef05dc2da481b8a12350a1d5c9ef11ba0eaa409cb3d1761200e5848a7107fd0c8e4f4824b08fa0c8a3f7c1b9110105760aa815902ba1492066c0cd01ba0cda0e9c1d303dd1f9e28483268fb327b401c838b12da225a157c2af13dd1ef61998add12c1041e08389ee87e7) (ReplayFast.packedGroup 6 0x171430d843d12920fdc3f08dc703c227bc2bf89ed00b6169c1c8838b1b72255c629840f135a361c365805b03c20fdc4f682371b0e34946348b9305d231c463e8c85099a02c455f873d1292064c30d85a7072237a4608827f13de15fc2e289e70baa30745d58c2f07c601546fe84e100161064309820315d2140c4ab8c53081e269c1c58db9087a1f846e38d67121632946ef873304260c7468d84c30c851b2e3028d551bbe041222fc1bb08be142419346438ebe190a2eac73d15d2140c4ab8c530ba9169e39e8ae90a0625240c9861b1c4a169c3bd87811222314c114cb490451169e39e8ae90a0625242d38e24846f016c0f083f713da15fc2e2873d15d2140c6ef839f1aaa08dc6dc861b087a1f846e3895718a6361c08245d595a617542d785e7868e3792082cd6703c2016c6348b9305d231c426680b1157e30bc65286e509420e1c54789bb13823074309831d07c61a94321810511ad169e1e88781135a314c207456b8afe31fa28cc9c70e29132e6928a8f1a06222c70c8cef0dfe2e921fbc1e100b60ec21eac9ed0c7618e41e489c706b90ec64f6835d138e2764404880d0ecd0d764f5840b13de0e2c10e81bd037614241fd83b515b908de4f7849f037211fc10e8409138e30a20f0c05b059506de13f81e10e1106062fd85ae820b2eac1fb834317822efc08285e719c5058e3728af513a905164a4861b0ad502ce47387b280b727b402d89e70a0a1d0c4a485fb06ba04840b1405b9aae2e4c2668c6901620ba46528387157e2a3c30986a513d214644f78483036e15fc2d38dc712921f8402d86ad037a06ec284873d02ea186c2508d671bbe009435c82ef13fa105446b8b31028a271c5388237197e2b8c6c384c5097a282c2e083a70b26132c6eb8d271b72092c482813f1ada00ec01a8181171602cc66f807a828b27bc1778509076205b456e8a611086051453c43b18d72377c4f788271b72361c321405b8b4e25244f4851913de15fc24181b70d96271c538839f05de119c4d6861b0bc611e43c48781082a02f43b3833113b632fc1be82051562112c45a893d076200ec1ea805b00b22742365c5a7129227a428c89ef0afe120c1cf82ef186618141c889ad0e7a186c6438781017a098420784a1090a18f4570841513a20df401a8c8e8b4f27a428c89ef0afe120c1cb82ef073220841e38b8b138e12a425386ad0e7a168c4a889db197e097410d8415006a2b944e8817b00f607345ec8c6c8b47271c462857f0e7a168c462857f18ba1aa4353889b152620546108ae11b2a169c55745a3941e1b944ed8639184216941b88d230b46307a2f1c63107ad146628c89ec80ab2e4c02a8dd08a33270c2bf81b70e7a1aac6168a0f0dca18e42ae8519036e270c39e86ab141e1b9431c855d13d210542bf8af30d3a0e6401c846b05120e5228cc5190472186c0c58955116e112a28cc7830f02268446e89490d56270c34e8519103e149c2d7435584fe0d542f1469d91ba29b22f1c27f0e122cfc6718dd080ab2c9c37b805502b623fa2dac8dd1292279c3a589a1117907a60f485b486870e742f1886917120d0a32ec39706210ece47f86f6836f27a44f58489036e27bc09f8d2113d906de35581b6871f1e0428b89490bdd06de4f489eb091206dc4f7813f04960ee44f641b78cba27b44f489eb09120ecc216813f04860e3c501821b036e2b745cb465d8e5e280a2f1c7a5073915960b685da871f25241c8840b13421cf430d85ef081e09843c0863d0c622b84242837d071e274227ec61b129214143a5856a86af01bc1ab448589fa178a1cecc7d190a33bc46583f685d313341ce42d3807a317a145c9870d3a26843d9420f900226ac10741f983f21de2107c787118a2182094c74902521d7a101c7b90aca04a63f58c6a80f301e40278801041e080c4f581291475083e4f789c3135104a602784851192162c03c88010252271c2d287a70f5233ec1744129840627ac03c89ed090a083c1c5896d009e0b4c43682890251083e027880107d2083c1c5896d02d2013c2ac873f0d2e23242058b2113820a2c55b4485809e01e4400848513de270c4d4448580f2013c40089d913da279c6d8820313d601e40278485138e21b41438106890b254c40089870c3a1b82224c47d15310bee4e38b16851726ec4e38bf50fe501e632e804f0406112440b89e9138627ac351848504960d844f682fb081615fc1458be700f20c62224c57f0cba013c4e1879f0891188e4e38ddf0c4519764f789e905de080c1d489ea8cb335ac4688d5a82df2d4c0b7464393fa2cc44ad87508c4712dc26585928c2734944f9856d0d1918266b88d808c0735bc50045ff9ade3602005c00b105d107e6ff841e8b8737fc32145c19c02107a2c9ce010c85152e1bb87470b81020604085c28a6f270c4f74527825e1d4a28fca5511a513061c887ae897f20f44f740d1824a0342259ca0913dd104e4a588028823260428f43b1802e0ec21f6c6970e6d014e02989ea85f70e2c3d04013802627a20d2c81705f504860a581a4823f048408f40bb894e02ea1cfc7ef13dd025e4068096861f0c3c4f54395973227b2096c1bb02590d0e1a184c086cb10444f542ed83760fb2140c28105d90d3631e8afa868712c43744293976a0a4a0b7c16f18950c8e35289fe8573106c15c42218fd20882190c69710bd))) (q (q (ReplayFast.packedGroup 6 0x10842da40419866120c4f488af1a861004433818f0eea27440688041034117be25b88d70bde164a15ac9ed07ca279c2ba88cd082a05a45fa88f31342237421082b506aa046a301c60313d20bbc24189eb13da016c141861307220e5c147461385de120c15b8ccb08ca0c445ea88dd05b10a3e4f3874b0aea23344a485b5051e22f2301c9eb0bfb255c0c0429793ce1d2c2ba88cd052e26b445e45ef997217722b6c7d30f92227a1a8c4c5059f349c2ee4297859a0b3c59d8a9083c327a420087750185076e40f85ae80b71cf44a4805a83572cc42ff81e103b506766cc817a828f06ac1a881390339027e4f4848300ea2fec54a8297013d006e011801b0372089c24f8093028d0ede41a87a5076e1c0a1f7c9ad134218121b1cd670d720d8c4d883ee803b0074032821b187507a64638744817302e426d41d98cbe24020bbc1770fae07640f440b7918a02da1b1cd2506c60fbc2b68b54868734946e7834287270e4c17b860c86eb0dd41bc45e98c2221e45ab41cf839e19ba261cb310b8213142f484b6868721442b68342861f18f4187427f98a6130a0dbc27f119606da2f4cd270bba164a0b7cc6902dd121e177882084c70bdc13143c3824a049c1e1435f86be0864243430f93860c3a176c9ef024a0bb21c7c12702960e3a2eecdd7129917066ef85c0883f377c20f44698d4a180a1f7c7b913f90d8e1b189fc868711a43a6416f82de0d0a1d2c69707dd0ba655982e886930e944f3411f8692047a0b7c16f0ead175654783870c25174e18986ce8b9725e44ca89768b4f30842d345b995ba03a22d8c9c70bc5169e4628d23112d15f64f488af100215fc0eb850c8acf271c087454f9a4615aa082c10513d1130e26183668527348c149454d93da105456e839485d320e441b416f82de0ba229ac88515ae16e214ecb9305390d5e593835688ab18f436a429d80de0a72219cd670d722cc21ffc82508660ff422a83fe89f725244f7861b0e7a05b431e869915d21f3c5664237929227bc30d89570afe1d9c4068de5046e130471243b396d20eca0c0c73d13ce11640c044c38c2a17a222fc9ef08be1732259c69d13dd124e3368b0688e701c4255445f959e172a133c51704cd08be11789ee830b27bc4c1818487630ec44f3443b8c36252433d441b8be22cb21fbc5510de21b8a1f7c9ab0c361cf460543d795e2196a1eac47309261022087c73d021d0f2e35c8d5e877320cc4f443b395820276466879f09f6255c04e861b0a0a25240378c5311e22da41ac85fd0acd0d564978d8484c324e42b142478e7a186c4a4826083e7255c2d74165928208f20b1c9e71192153a028c05102c627ac1aa89ef088a00d41da81bd02ca106c2bf890503761ab435889c713b504f64f5813f08fe309c09e8c0080a3058c0f9835513de15fc4f5841b027e11fc4f6838b077205a4539821d048e01444f489c707aa311a0f9c35513de0ecc39781bd037627ac0b1857f13da1ac41c589c703e618dc31a83c9085a27a21d9c35513d627b41d9835513de27ac4f6838b085a27a21d9c21d138e0f5c4ec86370c6a0d1a1aac9eb076615fc4f6839107160d521d9c42d059627a2171c80905c50e962b983a48763174c5e843a58e7e15321cec36718a6185415f429d97561bda04fc29d013d0c3e35584ac85e335ac4598d5a830731a45d580e318e232144f38b93030633bc38180051b1e352c37b407b85de01ea0c1c0e318e22e4c6428cef0e061bfc1d9413d85e227ac09e89b3061d058e0b1818313da27bc538842d076227a20c1c18313d90b66355873d07dd060e16589e902c600e42bf818306a900ee16c803a86bb0494091857d13390bb609786af0bb9099e176836682c727b40b1805506ba27ac12189ef0716099c007816d09650d764f6805513d60d741c585f113861e5a1aec57f06ba0e441aa435d938627ac02a857f18922c5a1aac9c30d561cf45368a0f0e2618e42ae405193d604fc028416393da058c1ae42ed8f0a17ba0b1c9ed13d601540b1838b0afe17c4355873d13861c4a0b1c9ed13d610344f486ab0e7a202c4e188af0afe265c0b142b9869a1cc211bc7cd0f8a228a109c747009900ee01d82b884071edc18e843a82531ae409489e883c331a45a883530a6a04a637f8a1f154d04166cb837880b7279c43e8459014101564f6841507ee01540ba81e113de0e5c02d85190afe22bc46288010b0a0e54435816d117501560f089ef00b627b402a863d0c7218ec20a810502520e5c1ca83f9051222ec1e582ec8253016c0f089ef13da015431c863b020a30bc5c98631183a0f8c6ef863d1ace0fdc6928c6905d231c426680b1157e002c6e387e1042631f464283550832184c6c383c912ae1c445708ca506fa2da43b4839d1a36130c2708203025222b430184c5097a282c2e086231bae349c6dc838b043a06ec64042138c3607844f7805b13da015431c863b020a15fc31e863107ee06e41cf83c9115e0d1c4ab870d0e2226ec4e08ae10a62025c0eb85b10dba0e941fc8085018504164e383c880ab016c02a89c713b22034404876680ab078402a89ed13de0e5c24d83d105f20bdc1938add0a120fe41e582ec80ab07844f7857f13da0fdc02d8dc70fc21cf430d85c515d210f4281805505de0bdc17c8d551b0e255c6298ddf08be08746dc810480ab08dc39e8ae90a06) (ReplayFast.packedGroup 6 0xe7c4108c3307220262084c01b13d2010404489ea81331cf430d894901be103c3c080bc812f18f41fe408993da1cf430d83ef129202241c8839712361e0405e809713da25241cb861b0722246c3c482ef08a62fa46ec8054812f0e7c12381e1081d02264a483ef090627b41888613056e30cc1c7828311ba270c16c8ae100aa207c02e401b915e27ac4f68957011215fc084839107420e8c1cb801b15a61cbc0c4809907de051c1be8531101a1aa46f280970a122ab46c684990e9e104c36d8cd10b5a1c7204cc9eb00362b4c04c895703121cbc4f68109072e0e442bf80ab129602244f689eb12ae006c5698109074620ec284837d0c660d9a0abc9ed082a05a4584414793d6255c56981890e5e15fc457829306ce057c1f9823110620642094c72f0afe18cc6298b32815727ac5568bed1b1a0de4550860711b21954324862f0da21b4c38e401b93da04241d18089082a05a400d82f909ae142401a883b031e274200dcca517261334044804f18d202c460e84b1157e2a3c1c185d513da1dac08483971b8e0e8c1c88d2513d604443f08db91ace33fc00d86b907de0e7c302835518fa125c6c38b1d025227b44f58111073e31f41af848302d210543b58383009e31a40ab809d143e12ac2908245018220ec2848075064a0d6c14f80aa8253372c67784e106c6256c50585c1096e164c2ee8d27098a2cc41a188fb0c3625243dd8bb111fe0a7200dcca517261334044804f18d202c460e84b1157e2a3c1c185d516a627b43b58109072e371c1d1839113d604442bf895700821f846dc8d671aaa07dc6aa808907062e4c266804f18d202c46528c1d09622afc2ea89ed02d22d4c20a876b02120e5c6e38d2513d6044402087e11b72359c46885ed0342049435381cb08d2006c21284311b0e256c50585c1096e164c2ee8d27098a051c598401b9726307425889ed02d21dac4f587e11b72359c41d8d8712b6282c2e084b70b26177469384c5166217fc0948d751ad6006c0cd8d5b18fa0a8458e8d15195106864f5857f12ae08dc4f58957011215fc4f68109074606840b4841506fa210c01a818f13a108de691836709c613dc58141f79b962a0450a81950432361c09286a712b6282c2e084b70b26177469384c51662235c6778b1d18fa252431c801b17da044c47f8ba5039507be2e085ee813b17b44688b93183a12c458e86b9099a02c455f8a8f0baa34944f581110fc236e46b38cef09c20d8c4ad8a0b0b8212dc2c985dd1a4e1314598834310a223ec5aa86f71a2a02745d54195972613340278c69016230742588abf0baa359c50a8a8f16a627b43b583971b8e01044f587e11b7210942188d8712b6282c2e084b70b26177469384c51662235c1db8cef07c62c7416e8c7d032a127c30f8bc903de293c23d836d03ed08664f68169082a20ec3d5850906fa0d9c30d89490e7a140c57081cf10b9072e5c984cd016212c455f8a8f1a4a235c70c83b71a0612e468a83b31755051e6ba81470432215a0d0c9ed10761eac284837d06ce138c27b8b02821302244f6810905f20bdc24c83f91a8614240ca8ad8821302244f581a10222118c24b89ed15a630cc23d847512ae010420a81691a86100408482930a060d9a0c8c9eb141a0d541bc410993da109414382890e5e15fc457837d1426203435480970f220ccc0848585012a191c56c871d0322152a0c4c72f0afe22bc276879113ba062414941a193d6044461984831aaa11ec0448383194a2e4c266804f18d202c43f08db91ace27b460e841502d210846a184b10802371c6c38289157e1754212843117fa051c63e80c1142a2c7414d829912b634540cd8a0b0996130a068cc530bce0d9a04cc57f115e14e41f98a7b04921a42044c9eb12ae01044f6861b129215fc08880bd0e7a1284044848305de0fbc1cf8821186608ac1c8840f03c23632044c9ed0afe255c4a480bd0e7a128420a861b01120be417b880f15ba075c0ab815b0eda1dec26080850f2a1ff402a4089822215fc4ab8949017a1cf425080990c3627b4044863d15e6064c33786d50e3a26ec4e080550e4a1f3c3e087d31c4a0e4426085e5060502264f6857f12ae252405e873d0942105408888af01120e44470808507f21bf43ca81a0811304442bf8957129202f439e84a1013227b420a861b115e2fb4068805505060dcc3ca83fd059a02243fc80c1049a072c11b8247135a0cd40858481012a210c1dc8097156e0dec1bc826906b1078631e81ca83af27b420a873d12ae252405e857f0c3622bc06880550f2a15b442183c50ce200d4570889113a1072e4f684150e7a252430d8193090a2b844e8837d11e902664f6867f0396026417c8adc834316bc0608055101a2db2068c57f12ae22bc29e87290bee0bac0eb85af06f2203453f409993da1054457830d09360e5c02a80850a7a0782020c9ed013227a44f380410e5e0c5c2418c3307220bbc410828f13d502664f3804113d6255c56989f509cd01064f589ed00820e441cb80d10c0627b46288041072e0e4404c40d193d2120c177828e8133279c466857513d61cfc5a3834913ea0b0c4ab83b10c361f2c4a48505013202846f4874f176210ec2eb834513321b5c6d18687047a0b9c38f406f90ae01ea020c60313da0f944f38575119a0ec420a816911e627ac3a58df300de116402089ed082a)) (q (ReplayFast.packedGroup 6 0x323c0ca84a905a62ef40438225042a001a0e5c9ef0126127c0e58a5483b7270c2c440d993da01e44a481c91bb227bc0ed89c7152e334c0f789e7093e07841c883a303e61eac28480d906fa02820f9c95f012a279c46685050e8627ac4c88949007a2f6c0d7824d06121fc459e824f07b608420f7c1c91bb2076c4e389ef082a01cc0f0884316fe0c4c0dc86b683c3076c4e38dd9082a07243fd831317b62dfc1438a6283b725240ed8dd9039215fc39489db1ac61a7c3508d2313de10fc06b8377093e072c10641db93ce162c282814d0242369a0ebc50917b507365d68ba083970c2c2044007882a20a40fd8006817f162c3a1828306c21a8c4e180bf109233c431e821b007a2b540e88bda839327b44f4839f075227ac03c85f702f506ae34f86a10b4d068656e81d0833b1edc3138db281e700f40e8400593ce0de447880050a0e03ca0cac3d513dd00d601a89ec82f726844e183ab00ba05440ed4147828e05540bd4191919a101a0c5c1f9163d06063c08180831323144a483ad1c1e0a9c30d8b651a4616bc2a88d0d06e905ee6b38d5513d22cc42ff82f1150105de28489b482bf0a1c13140c18182279a0a3cd550e362d546aa89e9166217fc32c87b6823f25242e8411b92921e7c075861b0d2e1cf44d68acd121a08ac137877b0de61bb41bc84270f2624a413041178aaa273a089c9e7119a15ea084c5f703e5039e46184f481bf22ac299883e81b71d2c1e640c181ce084c5e640ab985e1d8410383571755027e6af85b70c11027630e8516813327bc40582788113006c46287871c26385c0d3407b803623143c381a702ee14bc691406f803627bc4cf88051856145a01ac38b17bd006e00d89ef138600d402886ab0e7a12cc37286390c761572027cd55035627a2020c9ef13861ffa01ac01b13de376200dc01b138e178c4f6801b008210543b5807b13d20bbc241857f094e12a453889c7009e1ab40de81bb0a121cf401a8ae3047601ba027c07b13d227b400d8041009e00e41cf82ef0906014453889c7078e119c4d684790f02042203dc9ed00360104027816900a2255c4e389d911fa037a020c9ed003615fc25384a914e2271c02089e90b62159c02a8415050200d402089e913da006c01c839f0afe29c41e38467135a01ea01ac73d13d20bbc24186ad171632fc5718ae5006a27440bd81cd18da2f645fd407b8ace0154028861b138e252423c87810f9a1f143b380bd0b4a081419840418036159c4e3805113b225244ab880d017a2a2a00dc04113da006c205838b00f61ab40de81bb0a122b7c2bf872f04e901ee4f6801b0c9e0872020c01b008201ec0de81bb0d6101ee020801b13da0e2c10e82cb13d210b4177848b135a01ec15a404193da006c205838b013227a42168089037a06ec02085090afe1cf404f408993da006c1c5809913d20bbc216847f043a144404488dd051d02664f6801b071602740de81bb013214240288ccb0da902764f6801b043a202c1c58dd900a202140c5401b803615fc356809d0e5e2cca04ec09d13d20bbc06d801b148e06f44f6876b082a05a40558843006a066c5fd81cd039228e2055c01b01b627b40dd81bd0a12350a04ec01b13d6044406d857f13da06ec0de8509148e255c08b8487013a2b4c0c480c10722210c1bd80d10e5e055c05540c18036036c4f681bb037a14246a1409d803606e44f5811113da291c08b84871b8e0bbc06d804f18d231f465281bb037a14243b5841502d2055c34981130236114442180351b0e0ffc41d819b0182148412283011b1e0dbc181809d1b49046e4f681bb037a14246a1411393d6006c0dc811113da291c08b8487037606f428480db0d26055c5f6876b05de255c2bf86ad13ce233439f89f51a8620ec1d88b47127e046c228884301821e241bd824d0a6a0d9c3e1811304a61e6c41185f2822f27ac4ab8d550252006c0dc89eb02222e4c26680db009e31a40588ca5037606f43f08db91ace27b460e876b004a10540b484050962371c3348387151e00b408b8843006a361c0cd8d75142a256c50583ff03dd045e00d80db13da06ec0de85091a85036e4f6801b037606f4284857f0e7a1ab42508415013e291c4f58949013227a4177835f0082121c1c883a108a2210c13b8add006a05844e88055022e0a5c21782cd13be047c06d409f8d5a11844e18af307f502664a489ed0afe1ab439e84a1082a186c0de811112ae01041c883a1072e210c5f68add06f600d40eb880d06b22b840a0819c808327b420a81bb037a14241938ccb07f60bdc36a84fb00a9006e020801b13d20fbc4f589ed01320e5c23c87810251026600d89e9090630cc02086ab13861cbc2bf89da8083026462889ed0082006c4f4848305de0fbc04c89eb00f60e7c4a4861b0c0a2b343c08c330746042439e857f02d2051c1f585090432027c353863915621c720a3c041013227b400d89e9090627ac1f7807b1866329417788210c360e443a789290c0a125c1af86b91aae26ec4e0883b14ee0e6c0ca410992921cf430d857f13da05a420a876b0786037c6298ae10dbe2b8c1028857127a112a06fc9490c3627b41e18dec80f727b439e861b0afe10543b589e905de120c35589c30abe2b8c42b893d00f6148412e80df0f120c0419b845311e6111a04cc01b13d20fbc177848313d627b4084864f0c62) (ReplayFast.packedGroup 6 0x40603886390c7603fc00389eb02020d1c3b789910f46255c5708a6f01be0bbc1a5820c820327a408089c3073d04064f480710c7218ec080855d073d0406003879f17b901c608089c300e2271c37541018e7a25142bf4071800e040403c89eb0bee042c07f873d026a2a5c03841358e7a04044f5818d128901c64e389eb14de1e3c4c8876f1156024c24f894912ae0d9c1bd84e50a0609640388b0f0a7612ec28f407191e22ab428a837906e61dec03884410fba083416682c705f2210c201410b800e04043cf8091073d040624f89e905de04044e389c30c41040639e89450afd03a64e180e881ff001c07f80f913d103fe24f80ff0e820e7a07fc9eb03721802074c9c701d101a62fb8b58807727ac206847d07160d84141824b07ce345c01d81fd09a601a2074c7fb14c6165412f83051941003e0078d00812315fc533404188520e5c12d8b050805001e04889ef000e1a8c1bf4007800e2e444f54007812227bc0038bb70081033e457844a8123159c4f68735082a00f400382f905ee2b7406780790c361cd404889ed000e12ec20a82f905ee2b7405c86cf049a252c177803d0e7a26440c6810914fe14cc41b89d1090a2ab4128832714561422067c84513d503062bf88af0daa161466540b993da0fe41fe82891085024600382ef13d100a64f6825b0a9a0a2452b4007800e1a5c060800713da0a0c03c84150052279c05c89c7019e01e401485fd0121033e4f5838b15be1712060c37f030a23544f440b98052279c04880790e7a1cd44f6858b082a00f434b8af30bfa21144f54091800e27b41418415007a27a40d7810f138e0b1422a83fc811727b41d1886a8053001c01489c713da0a0c36a863d19960e841d182fc810f10cc04540298e6a27b420a803d010e27ac014863d108900a64f6808713d60e2c0038735007a105414182b30e7a00a405c861b0d2e0cfc256854301220dcc30680cf01d201e44a583f10182069c33b40e980d616e2067c9ed071618341b9828305ca35a45ea8327084610bc02680cf01fe04045de8471180e1072043c69717ae27b400382830052105401e85f7068e042c31e813514e2021c07441358c7a27b456f83a107460bf2085c0290e7a06344a24087858a063404382b081731a5c4e1857f00720a2c57984d48053001c4f688070506105401e89e9035e2f6c11f8029000e27a415689eb021e271c18681748053043c4e380290c7a2b7c1fe83a310860af40478451021500a639e86970a861ca2003c567000e1cd44f589ed007a102c014863d108900a600380290d2e0dfc4f589ed07161cf406980b9050e0a244de40b980f21cf434b802906fe034c003805b15d2141c4f589ed071602e425f411d9292186c39e8697057e062c06cc9c103d1034e4e182088053001c1d489ea800f159c0698567023a01e400389ed0bee1a5c0148735082a00f4084873d0a920df40c6817b1322252430d81190732036456e81950a1227444e3848504461324556813517d504764f68079000e1cd420a803d0052042440686970e7a1524299837d06fe17dc0bd89911292186c0c4863d13a212140d882890e52210c08e83f906f2174c3bd8acd08d906c61b08415007a25245168bdb15ea093440941898d2e1cf42a1872881a701e400389ed0d2e00a41bf87350212105401e880d0e7a1524299837d1322252430d86d50c7a27442428aad01a629d428440d38c7a27b420a82e919960ff462b8250805301e402d85670daa01e42fb89ed000e05ec0c287351b0e27a40c481b1007a0d846ab8029185e3294069828908b6120c0358c8e81a7371c35c8d67183a0f3c4f684150fc2252430d8d250d2e345451680d315ea36e46f48dc9040e1c041eb8a8f0d1a340c50a895b1416170404b85930bba349c262843311ae386401288d107de091a0d8c9e913da0e6406c828908d5069e3968a89036106260c285f71292186c39e869710ca062405b88c51c1e1e1c4d5811918420d9c69181a70ee6302a04cc4c51416349c2e08098832b27b44f783970e6a1ca4596863d0c7618e41fc887f1041051e46288010f3103664f6810f138e270c06c839713dd036666586d4800f001c4f640bf9ac636b452b40b9806605b451a40998bba164c04bc4b7138e0e9a003c09913de001c1c582ae800f02644f7849f00f202e44e381c9017e001c143828914ae298c20483f51b35001e03c81c913d6001c4068108800f01e40e48099017227ac00380970246042204bc9ef017e10544e389eb12ae17dc4c8836719f614cc39e8729115e150c0618096817f27ac4ab818d0c6202fc3d485031b2a194c39e84f0817f1cf46a940b9839227ac03c80b9101a042205cc1c913b102660e486a31386202c2cb809901720e2c24f859a8173072408889ea81172d546b38146810f22c4225400793da03640e4828317b60c4c04389ef000e1ab424f8408800f001c4f38e1d01b20a0c5ed81c9055a00f40d78007010e27bc04589c713ce1d0c18987fb049a27ac4c88391167a27044dd858b061217dc16d84150c7a18ec1a683fd068e0af41608a271192136c05c878511120b2428584f516e2127404a83408117279c2c58cf2810f001c4f380d9055a27ac35189c312d61d0404580be800f0364141803d035e0b5c16a81c917b60c541848313047e0d84403872903b627bc03980bb14ae)))) (q (q (ReplayFast.packedGroup 6 0x271c18681750035002650d801a800f27bc35189c301d900164f6800513d21a5c003802b13ce1a6c00489c70081002603c802b13ce00244f5803b071617c42e24041819a06ca01dc0790056016a007c217001d00ae004873513d60e2c10b805300d6003e01e8ae6801301e4002800714de04244f440058082043c4e189c700f2002402d800507160bec1c6816d020d00160038005021e2a5c4dd89c10012279c26c861b0e7a1a5c01589ad121a036c376800f007501064f5838b085900ee36186bf0d822cb42c188df15c100ae08789c70e6a270c01e84150c0a29840b681608013043c54b89c3138e001434b800700120e2c0e389ad121a046c35f841a801336e40048807021e270c4e38a610506022c01583a108a2023a015cbcf0da9002608789c3138e001439a80070236002401286048013361c0048d670d72001c3f58d2500f2001439a8c1d079e32944a480ab0b7627cc177810f152e046c0158d57142a256c61787010cb62a3c3f089c30076235c1cb84331b8e026201dc007000a046c4e189c705de0f42015c8ab02121dbc4c884350a66203441f80950f463582007c9e701ce18aa004c079000a1cf434b8007075a186c1538e0f057e01044f680051bf6279c00488071c1e00ac003800f13d60e2c31e86390f1e18ec61082fb0d2e1cf442a88a1115600ea020c9e911562004020863915c21e3c3b18799108228f2020c9e9100222ac37680d90e7a1a5c2a1872b0d761af41198ab30c82064a015c0050e7a1a5c30d82bf0d7e150a007c73d0d2e186c15f8e0f054e03641d680eb0bee0a8c03483e10f1e2b845f884e5074a1df4425843680130014003879f075a1cf4004802b0c7618e40078c210a560f7c62781871376270445389430cc60c82015c009118a1e7c1d6873d0d2e150c70687210e5627040158a831286015c0158943150623143cf83ad0d2e0104272853f07ee266c42682e080832064462879f0d2e010461087e50c2a011a02bcc4f114e2cd44fd899b07ee1b8c29f8557197a0102023c31b0be90026462879f0e7a1a5c54b858f0b22003c1f685430e5600244a789430082229c3f288a10bea3084427884d0c1d01061d6873d0d2e2cd44fd839d13361dfc1fb8b4c805723143cf83ad0d2e061c0a9815b07ee1a544cd8569157217d4281877f10e5003e462879f0e7a1a5c570877f0bea23dc15f86630cc2019a004c5910b1e2a5c462879f075a1a5c0c3800907ee1544378899b199e15a4632400593da1a5c023800513ce162c3a18007161600ac455804107161034007805d138e25145928af30e32015c47e878f052214cc36680c280bb00144f3804700820174375400f80ba1d0c2c5838b05de11f400787fb128a23f46f34041805600144f3858b000e27ac2fb804114de1e3c0488007000a279c023802b00c602fc020849f01be0e4405180708123271c02b407193d6279c2c585f714de1e3c02b89c1012222344048070812327ac3b78991167a03bc4f3858b0bee29bc3c78057138203ac4558743147a285c11a87bf06ee03a431d84e50a862ab404840e993ce1d641b3827306f21e245a584f9066a21ec04a84390b19037e37e82f905ee2b7420a879480af0534682404193d6001c00289e7008e00ac05f85f7093e26443b782ef0082271c0744041817e0bbc4f58007000a279c023802b00c617dc24f89910ede1d0c2c58b0b008203fc1c883a1074603a44e080f701be015c39089eb13221dbc07785f701d622ac2c580df0f7e0ddc461862b13f6024441f834b07ba0b7c48f40578f7e150c1bb863b15c209cc3c48b4b1be20c244eb805704ed03fe177849f0cf211b40df81c1160a0c4c201836906f621fa07bc2ef093e22341a3837b0b0e295c04a86b706162952074c58b029a34141a3878f01bf278470a80de819b2c9447e89d2817f001c01589eb000a279c2c585f7022d018e015800513ce00e44e18acb10160732015c00513ce011c4f4802b071611f402e82ef112900ae4f4802b073d003e58b816d001d01761c58743007217c4424402b93d617dc00380eb000a279c2c589c3130623740a6873b0aba01740b389cd118618a431589390ac603bc01585250eca151c03140918d921b142c1407193d617dc07589e70b161d0c57083670a8613fc36386cd1346160a023c007000a279c0388143052a1bac0234071808e27a424f81b90c01011e00289e70e86162c0898505119a001c3cf89eb008e264403883910442146a038c00513ce001c051804702860a5437e404793d20014003811f02ba0e7a002c00700e218e400286a10f1e18ec3878711008e22ac1a38898808f0014351839f13d1001603886310c7a024400280ff00e2201c31c863b000e27ac05f8347008e29bc570878104e502fe002880706e6024c24f89e900e60bbc42180e901d9024610b8bc2808f071424f807305de072c4218bff007213ca002c0710c6218e431d863d000e04041c5840d02160d1c00289c7104e100414d86ce800b01c431e863102022584003879f00f22524038863b021618e40808631032e04d45bd8781075e22ac1a3844b0e1616044ab80ff0f4610341c5863d012602fc048844309ae04cc100812b077605fc06684eb008e03dc1c085070d160012048c0070f3e042c080809107160aba09ac0070f3e0244375410b8202127c4f481b90c01) (q (ReplayFast.packedGroup 6 0x27ba04ac8eb13dd020640f89ee80f300243ae4067901627ba032c98313dd011e0048464808b23b44f7403b87460bfa01ccadd1551002600489ec806b04ec01e802b98121892004c0090056279c01c803b006a04444f4403b93d6162c4e18aa5147500e601a89e90222014201ac02b13ce00d400d857f1386205c46485c7113a167418b4035801201f401a84830056279c39f86ab00720c3c4e1809506c20bbc25a8bb915da1dac07940398056162c4f34035822200d402886ab0056279c0de81bb0102018a01ac9eb00a2002403c8b1a8027004c18f402b859627a401c802b0d5600240b4857f138601f403582ef090636c41b080df18da210c199845b0712261409680a708de0324275808117a60ca4196804501e100ae16589e905de002424186ab003601442bf89c302a208e44628cb701d2205c0238c2d06ce17e445b84ce801300244f58051042e00ac39e80d2805718f43188bc2801300d40158009072e1aac39e89c3141e268401c8415007610544e180390afe31241ca8289050e11aa01dc9e9101600ec059837d0b1e31240448066801300244e1857f18921cf435589a111ba186c01a8217005600f420a817d048e2524242403580121cf44d080390036015414184150c36383c18682b901a500ae355873d0afe270c576401d8c3618c439e894907a60d3c2b0843d0c9615e2004c0e70012054400289c3006a23742bf8039003a006c015881f101625a458a89e913b6279c241807d00e6087c63d861b02820dec1ac402b8d56039c2bf80350012054400e801b1386112c4ed85aa803b25244e188dd102e02dc0ea80d9098e112c2ef89791252276c454823c8013270c01a80eb01ba006c40b8283000a06e44e1803511ba15fc01c848303ea10540458009000600741be812302961ad45fb85cb13b625f410d86d900ca1344122802b0e4a006c06c88171386273464f87b1117e143c4d2856280570a14269884304a9007607380dd0036036440b899f138600d446e857f003a0a8c4e688b506ba2d643c68bf7117e172c4ed81650a4d00762bf89c3003a037420a80390036039c14186390c760d34133401d8012055400e86b313b62df401540eb829e27a2004c0dd050600e420a801b102e039c4cf803511ba15fc07686390c760d346b2800901d6099a076c0e70afe00d406e801b01b2205c4cf89c311ba03b406e8415000a120c0dc81f50036205c14189c30afe1ad4359899d105600741c2836f17f22f12076c5cb0a3a276c3728b7d12fa09c401589cd193e1ec43d688bf0a1e26944a081d9124503ae35a85288057037400280e70afe00d40dc848303ea006c06c8817133e0a0c4e188dd0fbe09ec60288bf134a18b448f401d800a0374073857f006a06e44e1801b102e2674415899f11ba00ac24f809306e6007206ec28301d6037401c8283082a2b2c56f40eb800a037410b81b901d6078c0f8803903be01f431e827d082a31b468e83fc81d7270c4f4814f006903764e1857f01d500d602880ef01da27ac1c581b908fe01ac00280350a121ddc0f580dc806b27ac01c80ed006903be07689eb071600e44f382b713d2270c4ae87ab006903b624f89eb071600e42cd82f705f22b72075c6ab0e7a1c4a002c005000d03a601c81690929039e0dc839700720c444f482ca81c331e431e882681bf0bdc54d40dd836a28fa059c9810165036e4d683d100d6210a02fc9490d5a02f410e895713d500ee4728dbe804303542ec401f842e05a442b84dc8033006400f802100bd00ae2bf8051005600ea064c2bb13d101be03780c910ea1842066c9e909a609b2064c06f0bd1030e47385988027037400940c18d5a2cca00ac9c71386004400a89ef1086350c20a8adf076a100c4a58017000222ec26b86fd1c4a0f443bd861b017a26b439e8193045102fe03e8483007a0d8432b80c903a2342a02ac00700a902d64f7881f0d6a1732055cabf0ba902a64f786ab1342202c4e1845e814f105453a40a591ce207c22f407980f2001a04cc48901c2117204ac21b0e31023e052808e810702c455f86890106081a048c36716ee1402047c0a903b9022653a85088103270c183407b8c6218f43394071882a00f40bc406f90de21c45ab4069842e00f420a8a75151205dc4e8406799962e0a031c9eb04861ef202ec47f0b7d015e05380b480a3001c0284047803626ac3c389e90afe206435485570102206c0f2404182b2056c082403b80760022014c01b0f0e001c028869302ae022461140078afe006c00389e90082006c00389e9100223144f688af06e200a44f5838b018101064f7861d00dd00a600d800713d214f44c8872905d615f2003c57f0052271c003801b016e015a014c0291bb227ba014c0071292006c394805d1bb2011c0208dd9003617dc61581750b5e00040144047808e27aa02ece0f165a043c31c89bb00f6348c08e402993da096c0e0802880831ca4003894900361e1c02e87291bb2001c4a4801b016e23143c389ed008227ac2fb8c2100f619b43ea8b950f3a23cc67d852b09821994335854280bb383c59686390cce1e7202bc1ab01d9011e4f682ef19a501064f6838b003623144b689ed10da0a241c5801b0f0e3404249888e800f001c087403b8036279c3a181628057006c4f385730331001e0158a970e52001c4e389ed13d60e2c20d402b800e) (ReplayFast.packedGroup 6 0xf3c0588035005e2ea40718e1b157e027201ac01b13d2023c00280bb0b9e0bbc03e8483042e31a405e80250212125c4f48c1d079e006c04d83610cea06b401a82071752386c65283b6817b006c00289e90b9e01f42418d57042e1c6c68a879f0bc2005c01e83610cea053a056c00518d230741e780b11752038c55f8ca5151d027658e8154805f00144f4811118fa006c2e782ef090630741e78c6900d6211c01780830c31023e002807d0906085c09c808f00e101d60b4801b13d201f401e819b0ed62fea01fc01b042e186c39e89ed129201644f48d57090604441778433007e25240028c69183a0f3c058861b001a00043c088df159a37a408480251716329446b8a8f157e214c04e403f80ea049409185910c761ea46ca85030b5e00fc0e78169082a05f203ac005090631a460e83cf0162186c39e89ed18a601d40978a8a80eb0d9c5f88ca50e3216ac22582050dbe26b4084802511ae2a3c55f80e300c22eaa02ec34713b1016600d80590b2218ec3d48d95155e16a202cc00d12ae1cf462983c90c7215fc389404f898a34543f5804e80af18ec31c8347019d014e3e387d101ad00e63e487d301ad00461f48760801f003c4f387430b1600444a880ad0071004600789e70b161d0c00d800500ba004401c88ab0add00e65c8801a801f006c03589ed071611fc0068b91081600e4029800f147605343de813f077e142400082f702be26dc3c4894912621cf405e8303141e23845bd405393da006c03d873d0e5e1c5c2bf4039803601ac39e8057007227b400d807b172201ac006805306f62b4c4ab844c80af00442bf40538e7a27b4284838b08fe003419984d7000209044db878915a6252430d8bf1159a25440844039803627b40a685e2802327b42068005027e006c10b838b08fe003c5e18071029a35b456e816d15e6142426b82570d5a129402c8056801b00144f58051001a01744f6838b00a500364f689eb00ea18c4006805113ce1cf4035861b087a1a141da8038801b18c400889c7001a27a447c8c5d12b900464f580f7037a00441c98106802327ac07b81bd0376142403a810b0e7a18c4205838b08fe01444a4834f10fa041c00882f70482057c4db80db077a1e2430d80df0c8901d6028807513ce001406e8db1019901d600689e913d6162c46680ef138e07fc3d3807481df03dc43681bd03761422064c827002a2b72006c0f3001a271c078400d93d627b41c58a73026e092c028836100fa03244f589ed001a05b42ed40c989a603bc064844906563062079c9eb05de0ea402840dd842e014204fc09f079627a2056c0ad138e27b41c580dc81e302dc17189d881bf0e2c06f8877016502d62e48846813b31f461786690d1237ac10340458a6e011405b809c808b144c637855b01e6011405a80f11a4620b40a3407b827e01ea07ec06b029103364f5838b019a111409e40d592ae2b0409a403387420a1c6a185188043035422d803313d201f41b08db11442279c2838b790b16128c10b802081ab116c01989e900fa0d840de8017148e1ab406a8505037627a439e807d06c2291c01182ef00b62ba403d8139146600d206ac73d13ce15fc10b80d50cae128407e81a10631018e39e89e9037a06ec28480170d5a12842d180630a9a05d20aec1dd148e079a0adcd751661056638d832280af015c116415788d23354191415598d206da06ac07d06c20352066c051033e27aa05bc58f0d521cf457640ad93ce25743d38074812702dc17b806b0fcd01260dc88cd13ce089c0ab804900d6024c42180ac80eb25743d48074812f371c4f58db90fc2025a043cd671a4a235c0438469019904b610181550339019629b885b00ca046c052812c802727a42e784d300260cca0abc377119a115a0a9c73d0cfa064c068837882a33294677414f8056279a0a6c217026225ba034cadd00d10526014801a82871cfc62e854282771cfc485410793da27ac07b81070376159208bc2a913d903a60028077068e15c2036c84300d901de01e821713d2005c03e83610b9e01da056c49f01a602dc26b81710292074c4b9407598a60c1a036c015064d014e00780528053014401480550a320c340ba4029915e051c3d589ed0a3200a41cb87550a8205cc07440298a320e0c45781470f56146410785770051004e0de806d015a01d42418013006d03364ad80cc812f282c04b40cd9416033204bc2cf012d03361a880968047008c19c40178022005c0664097812e045c20f4009872e002421540298052015206dc11b0012036a09ac63104fd030e08d80c313dd022652d80888123348c04840d197e20342020c15300810266241809913dd018e03180508267068c29b412d8236166205ac5370169001e0038182808b01144834127824a049c09185ae825730bc39c816e812f025c2e180090b25029605289ee823b27bc4e1873d0d562f5c1768c1680bf002402f411b934227ba04ec09d13dd045e00485c082270024243411180120e7a087c009078d042e00486ea820f0024083410980121022025c009009504160048c0e8203002460140ff8012123a07bc009043903ce30e89ee81e314b44f740ef801226f2076c0090c0903ae0048e2481d3002445d40e78012119a06fc0091a65037600488ee81b3002464740d3801230ca064c00914c102de00486fc816700241e840a7903a))) (q (q (ReplayFast.packedGroup 6 0x22ac0118cef1922324c37f8b3f135e1c140e1802b084e13bc3c98939054900ae4f4879f003a003c4a48001138e00342748bb115920e44560888d010a031a011c01b00d6085c6dc8d671b0e235c0ab814d082a14244ad8015012e0ccc6048add098a2b94021815a8043141439e8001152e186c00d8217129227b405a803d082a0644016880d0141007e24183ef01a60e443a7401d803a186c39e8001152e06ec4f6801b001a02d4010801715a603043188c0913ce11644a48505024219ec3268090803b000400d8217037606f452389ed138e007403e801f005e0e844218add006214241b0841504ee008c572817d0056063c02d402f803e000400d89ed037606f44e38509002a002a00fc001152e1ab439e84a0803b000454b873d0d5a007401284a0803b003c006895700022a5c00e802f003e20345708d55000a31a41e780b1157e325465280ab0e7a27044dd81bb037a25244f689c71ace361c46b81570a1200fc00281bd0376003c4f685090072279c0008a97003a00bc00f84bb1aaa31a41e780b1157e325465280ab129200343f08dc7138e006c6c380ef1b6236e4421808701d629ac68a87890556023201fc12d1662131406484bd012d00e6007800d12ae000454b801d005e007c4068ae1112622346aa800518d20f3c0588abf192a06e463e8b1d194a02ac30d873d138226ec0dd81bd1292271c6b38d870a0a30c45d18c790cf61dec0f6831d1822285467788d71662131425e86b1012d00be39e80e3175601844fa80a11215007e39e8001152e1ab400f80250941007e0028c69003a0f3c0588abf192a32940558d55001e186c00081bb037a25244f6800d0fc2371c4e38d87005e007c5d58d470a1234540438db90d62038200fc00518d21a3c0588ca501562afc64a800f001a255c00089ed138e386c61780ef11ae055c4f6801b1ace361c6dc895b012e13145988b5106a604a420a801e805f355446b8157000a06e463e8ca51a4a003400787e11b8e359c6c3802f000206ec0de89ed138e1424064402f9b72256c043804f012d007630d873d00022a5c0dd81bd129227b400d8c1d018218c428486510cf6005428385051716279c0578934801f00044e3801b0936003c4f3806b003a27b41cb80b305ee002a00ec9ed0036003c4f3849b0002271c1cb80b305ee18c44e08a9705de27a4006811900d625244ab8117007200bc3568b8b01820dec383872312ca186c0688153087a2ab400e876d0ef61a0c31f87ed095d00be24d800f13ce27b400d8001138e0e5c05982f7129201ac08b80390002271c24d804b13da0e5c05982ef13d2003408c8085141a006c00789e700d60bdc25d8a97022e255c017805f15a637942d740398c621cf4340402f87a60de2007c9ed072e126c00089c701660bbc17b82f9022e27a40938008801727b40a687e6801317ec006895706ce1d0c0008a970a0a23344f689c70036116402f8553020603a2000c9490036002410b800113da002c214861b072e1cf41418415007a30d400789e70a0a00b633781cf02d205f2007c00113da002c21483970506002461a801b029a252410b82650c36126c39e8373100e013426b82d119920cec09c80570ced002639e800b13da186c318857f000200244f483e90072014c337400b8002126c4f683970e7a003430d89490afe003c005863b0c7202d402e400f80221c4c35686a701ce27a44ab8b830b5e05a41e1400b93da00041cb801b001a18c400780110b02164406a89e90042043a000c9ed0036003430d800b0c622b4c00089490022003c2c0859117e203543c089e9159a120c17780210211003e31880111292186c39e89ed001a2544557802d0a06003c5c1402d801a2b4c69189490c62186c39e89ed0cf619346ca8b03001f03543c089e9159a120c1778108800300b4005803f001a002c569873d005e2fc4000800f006a27b2007c00f13d100be0058631005a186c39e802f155d00fe27e89e6805f194421e402d801627b41f489e9005e162c016402f801627b41f489e9001a2b4c4f3802d17e2000401a402d801a2b4c31880111a46252417784830c361cf44f68951155e042456687810f9e032a008c1230296163c5c1400f93da0fa40068ad312ae05145f880388017003c6dc8d87005e256c00580b500b1002e0058011067600fc2bf40118016004404e8d548023002c00889ed082a006c6b3800d142a2d441a9801f0bf900465d4801b0022279c2c588ab0add004668a80f500221a32005cc1d079e001463480b1001627b400d8d67001a27a46ab848300fa044417786b918fa285400b83610cea026c03a8035096a2f2c1a58c2f175202b410380831c36345458e81b7083200b42398150815b001460e83cf18d202c40058ba901c62afc22780ad0d1902d600d800513d2173c177807d090627b400b83610cea01d425a805b1812008401b401f9462007a017cd87005e13140078096802327b40028c69183a0f3c0588011157e32945474057835201c201fc9ed003601ac0a688470002015c5c18125024616ba017c03f005e00344ab873d067615fc4ec8039101a2b84574409d93da006c04e873d0b1625743d483c90676015c291409d93ce01ac403803510860a0201ac01b000a01f4241806b016900be4f689e909060bbc219802f00ea30ba017c00513d2044463e8c69183a) (ReplayFast.packedGroup 6 0x24005800513da15fc10b801d1a2a03d43468007000200346c3800f10c6200445789d9000627b40de80230055000e00a8361018a35540208b450e3605646768db912b6000c0358d2500462d540098096802b002c4f680010afe003c40089d9002a007428c808b181222bc01e8415001a24dc1588017000a27b400e848300fa00dc0de802100d1005e0208ca300d627b400a808b18120004462833304ee007c49a894b0a0e11da009cd5b013e1312007c9ed003a000400289e900ee120c03e8361145224dc0318036801700144f680010f560a1c144856b13d20d840094009800a15fc00080fb00ee00243d58c7e8013001407d8077000220044f68009000a03ec03b80010afe1cbc2bb8b330d4e153a004c009002a2762004c009000a03ec03b85190001002600489ed072e01ac0054007800200340028c690052279c5d5800f183a0094071800713d2200400b8ca50032001c4f4814913da00a44f380170076000400389e9006636c407e8332803330bc70d83b7150e2d3c5938027042e22bc020850d19c6123400c4027972616f40954017800e27a40148bab001e3074071800513da1054000800d18fa32940138e1b185e14642108174800f00a45d5800f183a038c0028007185e386c00b80291756003c60e8007185e386c4f38005003a120c071802513da31a40fa8ca5076e2a1c5938bcb0b7a09140958b930b9e01cc0eb401798fa32940134007994a27b40b484150002001c0188017026620044ec40178052279c4f6800506c236c400b8012800f003c0148c1d000e00bc63e4031800205d4006400f93da003c0b48415000200342f1813302e9003e0148bab0ec21cf44e58001001e271c54b84a10d5a1aa4353803113da0004006865d02e900c62a789e88053162c014402d93d201f4177802c805300a400085590e8623244f6800d0a0a257c1b581750b4601ac2cf85a1072e126c01a813b034a00c2014c02f000200a44f4848313da003457e81750b460bbc3568397008d00d6318863d0112332a018c585113e332c0a1402f93da00340008175072e06e401485a3020227a2016c9ed000227a46368483065e042200ec01d005700040ba800c803b001400e89e9090627b41cb8415005600b44e38421061a03fc02a82f305ea01f42e487e6805b0394000402b93da00040de81bb0a120394011c9c7002a1532010c6310d5a1cf42a1872e803b03e4000400f985e32940028c69076e386c2f18c1c801300040ba800c800701ac00f4001803a003c4f6800100120084011803513ce0bbc00d807d0906271c39e8a97001a0a0c20a833b000627b400080090042008c01a833b0bfa0032001c08f17f625242e288cd0302000c69c893e8047007400489ed003600344f4814d0676008c03585fc804f31a458e8151076e32446498aab169e082a011c9e9003600044f680090042003442385fc80430a3400a401d803a13f400089ed0012006c4f3806b003f0a0c4e3880700d9007619d8009803a252400089c7001a186c00489570f0227a456680ec80130024010801b003e279c0358001003a27b44e380230012003424189e912ae04a2011c0d31b62210a010c61b0e7a25243188677028a140c62986510a85007e4a48505024200242c5800d15a6186c3a586310cf618c43a586510ca61d6c3548090801300044e3800f13da007407b8db9129200343f08dc70036085c652801f1a2a00f420a8021001e27b400f8415003600f4002814d1a2a00044e38ca518d230741e780b1003a03dc6dc8949001a1f846e38d870ee204444f48d5512ae008c00689ed022227a44ab8415003600f410b89490a0a1d0c01389ed022227a400d8001138e053403580930a12210c5dd837b0011009e30d845915c200b2011c9e7175601ac04980e307220e844218abf01562b741bd8db1151e021c1e08c2f19de386c5f68c53106a0cf40688b56804331f430d873d016a0084282802d0c7a18ec050817d00120df40c780b88043105400d803d000a05346348c1d079e02c410b8d8713ce2eac03580e30a122afc0558b1d002a2a3c604833315ba36c457280bf02fa010c6aa84851b9633bc043401f803600044e389ed042e00744a4800d003e044424f89e90ede00ac1bd803102da00845d588cd0a0a028c3a1810519562bbc1c886390c2e073c0168417102100864f6802b02da006c018837b0002271c00f8021001a04444f48957042e007430d873d18a6008c40684df068e2b8419e85eb0282009c51a4023803600044e3800f13da3294002801f0ee2007407b802118d230741e780b101c602ac08889e91aaa2afc547802319de00343b789c113762cac4608049185e386c41a806f12421842015c005003600044e389ed003e0084035811113d222ac006876f093e085c00e884300f210443ba816b1b1204c403f81eb02b9008600689ed022227a43b78957093e1e7c00089c7003a03dc4a489e7023e23340518c311a8e0414577880d072209ac1b28ae10f6a36ba00fc01b042e00844f3806b00561cf400089bb001e186c3cf801d129227b44e3801b001a001424182ef03c603b41f7801f01b22b34494892f12560dec3c08c530dce08ac37d88e880573554652800518d230741e780b100422eac0718abf151e31f458e80ab13ce00044e089bb001e186c3cf89c713da007407b800d13d2)) (q (ReplayFast.packedGroup 4 0x1400680230042002c000800f15c2001c10b873d13da00940138013091a04d46d4861502821b9c115843d1326182c038400d800e002400189eb000a008c014802113d2002c0078ae1001a00240028bd6801b009c0068012800f002400189eb000a001a006c01b004636a422e810c800f2f5c015400380222e4400d40018012008c002800113d60084007800b002e00a44f6801913d2026403a8adb0229000600d80090046001451d801d0006001c00a800d016e2b6c000811c803b006c51d802d1722006a008c01b000a001c4f6807b001200740088bd7003d006e0288019003500b60008044805700040324029800202a2013c0010149009600080c28047000408d40218002117a00fc001045d007600082ec8033000445c40178002124200ac0011149004e0008b28801f0004053400d80020252005c001010100260008544800f00040334005800214da001cb910035000600189e70002162c58c400393da000c0b48003000200340ba85a30929000e0028007000605244f4400793da000424185a30225001600081750019000e00280030b1600b44f6800100c50016002800313da000400389c7061a16cc2fd8d230f560df4011400780022004001858b119222744574005800205d40064003994a00146348c2f07b22eac3b08abf151e) (ReplayFast.packedGroup 0 0x2800917ae006c00189eb0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008008000088080002000000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008008000088080002000000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008008000088080002000000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 157, 175, 183, 187, 207, 219, 231, 234] 0x48008008000088080002000000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
