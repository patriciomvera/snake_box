import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1e22c457831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121cb)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x139842))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1962ac45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x16a2b452825) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb155b2b4)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x13224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11e88c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1111e9)) (.fork (leaf 0x1021f43683d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2344580d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822c457891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1121ef)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758e3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x18624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102159) (leaf 0xc157b2f4)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1121d1)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1021f43a85d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13a2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb4561234)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1340e80d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2944682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x72064)) (.fork (leaf 0x1c22844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbd5732e4)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x108a0f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394628a5)) (.fork (leaf 0xf21dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f23c)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6604c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba56d236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d1cb)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb6565234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbf57723a)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1e22c457891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11018f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1101ef)) (.fork (leaf 0x16224447889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc32855) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x1d21c434867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a804)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d452825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc4581300)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469853)) (.fork (leaf 0x1d21e434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6d05a)) (.fork (leaf 0x1822844e891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1d439863) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xda19426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822c457831) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb0d5a2b2)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1101e9)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb4d62234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea19431845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc357f2fc)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbbd702de)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22dc197435794fe2a5a1a9c68d16aa1a3a1a8ca6315850d3e59983d6869b1c5c4ed433983ce0922197c8b502d10446088812702f90cb61ea8ab2865719cc5aa867086530f64559430386062ac2193caaf064a2c8419a432586722aba174c2e905c6058a191c13909ee06ba190c1890f361b0c35f431f8f36290c513431d83121b0c38a86be86370eb41d4816a85bf23c416f430d86d20dac0b143038296232c16fc8f502f90b76439898712b10b6e1b3836502c5052e55888c70296232a16cc35706a6058a12dcab305da096a16bc33f068a05aa16acf711f0108ee11d8dac85a708ec6d542d1847636a2167c23b1b4d0b3611d8da4835706ac65f42cb835632f2162c1ab19750ade0d58cb8856b06ac65b41d583aa32c2159c1d5195d0ab60ea8cac8553075465542a783aa32a20f0c1e119250a760f08c9085370784647429983c2323214bc1e119150a560058c82852708746164291843a30aa146c21d18510a2e10e8c2685130394605420184022fea143c20117f1085e10b8bec845b085c5f541db97ba08b40ed8bce850b08b45e5428387e62aca140c2b310ea2ad2134ca430c4e1f1a131caa3011a098620b80f084bf22cc559840b07a9096e1f483d684b30d840b1425385920cc2123c7690d921d0a122c0f5154509066df8dc1047b0b2c557423b9b4200046d14239992a1b4464b4027954603c401380f6846b01245574229927224ec0b44219954a1d0c5a3874083ff300c60281f98c522aa2048c63b01222aaa0f0cc87031232220eacca5194e04f20e9cc9515fe325a0d6ccc1198605d20d5ccb3033e32d2075cc7318e22be462340e998b603a462e400b801631b462d8c5d01da002c0f6821d18da03ac60e8c2d187e002c10e80e518da03ac6378c5318aa311c61d8c2b046a306a076cc3115ea30ca075cc5d18b6304c5738c14801708e4075821d185e07b461082191822080460080ed035a074c0ea81e10356002c7bf8f7d1721002e0058b9e835706ac5d641e183f22eda0eac1e11789074e0ea8bd4835b06b45f240ed83fe2fca075c21d03da03941008217188631146188c33185a307460f8c13182a30345fd8bed01d6076c0e98bcd179e2f245de80ed177503ae5ee8bd717b203ac1144239843a07b40728c5718b2311c1178c3f185a307c11acc0b18062b84602422f988e30c45788c32845b08b45dc817f177508b60e98bbc84531a2c551421d9846066c61241ed81ca086460740e5843a08a40f681db03a62f7c5f08bd9179a2f3c5e48bbd01ca2eea114c21717dd08761008bfc8433086410b81ff17e108661008bfe842f2f9c0018be884032fd40c38bf683ff06b40f68be2835b07540d68bd283ab07840ea8bc283c307e40f08bb483f307e40ff8f7d1ef62e3a0ffc00b173907e60d58baa83db06b40ed8bd0835b07540d68bc083ab07840ea8bb283c307840f68f7b1ef22e320f6c00b173507860d58ba883b706b40e98bbe835b07540d68bb083ab07540ed8f791eee2e2a0edc00b173107560d58ba683a706b45d781d303aa3dd47b98b8683ab002c5ca41d383562e8a0d6c1ad03a63ddc7ba8b8883a7002c5cb41ad974a06ae54f8ba080172a6c5c9400980122d1400541a980122d0c00541a780122d0400541a380122cfc00541a180122ce4005400780122c5c0054005800a2b4c003419f800a2b44003419b800a2b3c0034003800a2b34003400180022b2c001418980022b24001418780022b1c001417f80022b14001417d95422a7455f416b953e2a6c55e4169953a2a8455d416395362a7c55c415f951e002a0a9ca790015054648b800a829f225c003414d9122001a0a5c88f000d05264448006828f2214003414590ce000a0a1c863000505063838006827f1c14003413b8e06001a094c701000d049e37f800682431bf4003411f8df2001a08dc6f5000d045632580068227192400341118c8e001a087c645000d04363218006820b18fc00341038c7a001a080c609000d03fe303800681f7181400340f98bfe001a079c5df000503be2ed800281db175c00140e58baa000a071c0070ba60012070c0070ba2001206ec0070b9e001206dc0070b9a001206cc0070b96001206bc0070b92001206ac0030b8e0002069c0030b8a0002068c0030b86000205dc0030b82000205bc0030b7e0002059c0090b72002a058c5ab001102be2bd8008815b15e400440ab8aea0022054c5170011029e2118008814b108400440a3883e0022050c2df0009027e16e8004813b0b6c002409b85b2001204cc2d30009025e1678004812b0b3400240938536000203fc299000101f6149800080f70a1c0044079850a002203bc153000901d60a8800480e7053c002406f829a0012036c14b000901ae0a4800480d3051c002406782860012032c1410009018e08a800080c3044c000405f8222000202ec0a90009016e053800480b302940024057813e001202ac09d0009014e04d800480a301bc000404f80d60002025c069000100ee0328004806f018c002403380ba0012017c05b000900ae02c8004804f015c0024025804e0002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf6e1ed8ab28b1f066c326458d91922ac22c5c001053d16264658ab08b0f000c30745858312045a1c2c3851561160e0cf87088b03061c038430f861e2ab22bfc17f00510b8600282e088c7118c55a445f88be2ad20ccc1991549064e0c98aa4831f063c5524195832a2a920cbc197154915f60c486be841b0834555420f841e2aaa105c20b15550a3e003828e84230844555433386662aba18bc31715590c5618a8aac86230c44556457b92b62ad22bcc95d156915de3a18aa48aeb1cf4552457392be2ad22b8c1a915190cee19d8aae86630cc4557456f80122a5a2b6c7bd155103c60788aa28a9f1a4c551454b830e184a291c69715450f9e3468aa285371a54551428d8d1e2a8a10bc691154503b600485b4816b0a6c05a8c7b01d631c46398c7d0d462a8c62e8c611896085c61880cb186502d6291828d18ba316c076828d18b6148c05a8217189a30d414584bf03fe0a1c11684e3050a2f1c56b8bc881db311c62580ed042d02d661880b518650bee73383e71cd106460c88aa485e70bcc17d81628a93299c3d084728a8b159409c821c8a7f031c06181628a77209c31386768a6b04b40de81b88a632a8c13c804301e114be67b877119f114b621981628a5700242da40f781ee2a8a293c8ff120e2b0a271c4e317b50a361468c6486db0db47a2452586da3d0a291c28d18cd07fe0ff8c06897f12fc60b452185ca2aba28fcaab011a09e4104451d95521fc43e0451b93c227941a845199e423c8c28245179c2a0d1c70b45159a961fd46a645139cce23dc73445118efe077c0be850f800a05aa286cd8704e23612285cd591ab6352c6a68d3f162a34da27fc901158513ee3ef8aaa87ab2acc1ea8aef07bd0c4e1898aac89e30b2424a44ef955a0c5c56a831289d72aac2b28085041113a61a583da88230f6c59383d4880323cc4778ac287832ad4155849d08bd0eae2b28208874f2acc1f1840107bd0d6627e815d098d09de38a871902d109c613882771556214c551433783e207bc0b14295881e104455186390d190a461e088f715610a2619b8aae845f1c9c3948168843b140c23741ed82fe178a0f0c7230e3a05a20eacaa90f8a2d743e041d3955229040d5c6c70f7903a655586e10fde1f8a073c359155503961d583a71581002e0e984e9035607541008ca303c20a44144800b01ca07b410e8c8318e23214618822f01ce30cc63986611809039e6058c1f01d230cc6188c7318e2304c60a80e70cfe2a8a074cc2d183630ac6208c5301d231a2144c28918760a540758c4e85230a54075829118a631ac0058c8489d306b466641d399c2337c2748ccf03a63342274c201193e0acc165829d835a332a100c29d09d20a34635820105223152274cc81051a319462d8c5d18fe31cc57d8c70851b08046288c4f045e085e0ed8c368403076c1448c3c83b70a3427484eb0402085c27181da89d707fc60444e9897e3062271caaf17b201345eb44df9b26001c6ca44dd9b9a00146e744d9955e376c55982f91bb9134e75083831d45134655684d309a22ad478b89ef1e31134e5528f1709ce3c62268cf17083a3c621b6c36d1e82119c79f436d86da2ad2265cf6103523d8a149cf6900123daa148c28918820a4c25f81ed18390a2614884cb03fe0a22265c4bf183508261048aaa89932aa452084c38d9e1ef2260c12f037a06da01ec1c1007a06ca25fcc13011e305225ecc7118e61adc358817c897329043c88a2c896f17ac3a244b380020bac25944b594fa27a44ea44b3854a0a7a258c6210f8d0fce3e18aa8879b0fcc1f483cd0ced12be32885e70bc512b6458861d0c25129609e808f0fb60822251c64f0ca205a20a4cef709463be20a3c149028e2ac42428b791199121e55a895b16e62572242c8c51561120e3dd8aa888ef02140b544759cce39a41cb8909156111ce5128b79145909661ae82588427084c555447193aa2d9c4ee4327955e0b5c0b5803f064d11be164848a88db249c494816888d71cfc5524469955e105c022833088cf294c554410595461a4408284658d3a05f21eccab30192103c1ec4461956603241ec445d87e20a0c33c445b826e082222cc49d093e05aa22bc449088e058a22ac4cb09a62b02228ca3f089502be00280af015a0b82227cab111962dcc466410595461a44082868c8897231c558443592ae2ad2212c6b30d6a2b0a211c989130a260c4c3817d0d5a1abc56144219dee262c77c441f920a242c0be441d89c62ab220ccab5093e048c22f43f7892a2c0c24743f58d721aec561436d9e7e3d041b68a4515610f1e27a83c687cf23ec47c817c87af2c040da43d1931a264c56143cf926624c40b443cd8c462ac219ac335155d0f2667e8d12878f0b2419e43c5919e2ac21a8ca5b06a10f0e79581a31e590ebe588824a875309ac19c43979cce0ebc734439395660f6459883d481231c444ec408f811e024455143919c72393a0d0ceaf03423ac21c4cf4b071103d6551827301e90e3e559835f07a90d6e1ad8f5487130d6c7a94387930a260c561438388322aba190c70b0dca0c821c0c69316921a521bfc7171506276a1bec64f0c250dee365817c86f30f5c559437789fa06ca1b9c9d9170a275a1b8c76b0ede2b0a1b7cef709423be21b6cf3f0a8e3d021adcf4f034e3d421acc85106b10d4e1a98aa286b3299c37487de865f)) (q (ReplayFast.packedGroup 6 0x40c2c4410f822a043c2c4411f8b32047c27d469985ee0bc40b1469783c607940b146958d8605a2349ccf70eee33e2336c49b0cd91a465158b8514511a3e04783988c972aac3f7864a8d171a2c551468d82d21b042be468b84e603c2343ce5f1ce91a166d782b11b611a060b98248805b011c016467f8aea03fc2bb467d93c627a4561466f84ee2752148c29102d519b624c8ac08cd71fc40be466984ea2b02333c6c90ad919960008168849f0924584824e8c6b18d42a546618d3a044232ec627106a19ca28fcaab0aca04e428f446794aa119c558465b8ada043c1f943cd8d36188433b40bd87e21a6c1e640b9817202f40b142b185020ac4558464d8ab2159c512464b8dc21682324c17902f60962323c71f0e3605a2089c08f011a0f9a003c113022a001a322c42d0856058a188c31116360c52321c6230d3619da320c6cd02f918fe2bc814d086918f6366859a8c771c5c41041cd956218942ce81150b11071e0e381cd063518b64c3898902f91106220842708762ad4314ca41144d084e555821115d2084a1ebc3d70365186638b89e713bd14b6218852c805b00b405e815b0afd1856163858a8c2706f40e0831a8c2304cc2c2460f888a110c0b1418f831e2c1c0c84547837a07040b5446788ce151c55a460d947e2494513460b8cb6152a304c2fd05fe058a303c92b125a05a2140c2811559175673a8e77072e396c2e4ce3d1c8d0d1e1a38aac897f3bec25f45c79da63b9a167cec31d2e0b3a2e2ce6d1d01170e7218e5c8b83390c72b45bf9c3638c22decdef1c09137e6f78e0a89b3137c26c45bb9aa235922dccd511ad516de6928d3a8b3f34946a042a7854e344a014c02919dd144666a8cee8a1b00a467444dd99aa33a2166c2a90b9239ba154c2a90b8e3962154c2a90b8a3912154c2870b8638ca143c2870a1a3872143c24109ba381a120c241050e0aa41668db6848309046f842878a220a1c2e08d7c8a2313442df8d6689a3132c2de8d5289970ad42dd8d3c856b0ad42dc8d26856b0a9c2db8d14854f06b415a8cfe835b00a41538cea80530a5c0d68cd6801b003c006817f008a0ba401443fd8eee075c288437d916e186c0c3879d0c6a0df21e1c59f07f9076e0ed85d4845b076c630822d09a231e214bc1db052e132c631436d87860db22e8c3c30ba117362e685d08c0b3bcc78346039dea3c12300cef31e0917fe7658ee08bfb3b2c76f45fb9d1a0b4a2fcce651cf517ce7318e7a8be3399473c45ef9cc639e22f4ce391ca1178e7088e268bc3384c71445df858a37ea11dcd71047517766b9823a8bb735246ae45d99a92357a005c00b1a15175e0058d088bab318414b41db8baa076c61c45d5986a3132149cf5905250b2e7ab829285673d647ae429d9eae3d7205ac0b519e50a1605a8cf0801702d40058cf484030a1466c40b58baa0a7416582b3016a080465045d5850a33722e9c28519b50a4e7ad829286b73d341ad436d9e7a0db22e8cf3b06d9149679c85248b9f3cdc29243c39e2a0f0a2e6cf130785138e78884e28b973c3c27144bf9e1a12fa269cf0b097d0b4e74f82d285a33a7416841a19d3606842698ea88343068475b45c99caa171e72085c59c5e170e70c850d9c0613761208dec858b36f416242b79b760ada156cdb9055913666da82a884830b3426c84dd1b6609046e144dd89ba374226cc4d91bbd08ee6c1823a8533360414c428b9afe0a2a26fcd7b050d0b362e082cd09be35e42868d8889bf137c6cb45c19ac616fe6a785bd9a7216ee69185b99a2216de67d82b599ce0a9e0d68cd2852f31dc11641ad89a206b415a82a7193231d414b41ad835a3312268cc5f099730d462441ff979207fa16acbc703fd0a4e16a829309963d9a149c2931edd0b5616a84d109963d92268c2931ed90f0e1e18f2909a23c7a1e1c3c31e65138e2718f2709a23c72271c3c31e6112fe25f8f2509a23c6a25fc3c31e5d0b4e16984d31d590b4e0d08eba85a30b442698eaa85a3068475c42cf859e134c75342cf83423ad2162c2c5059e09046e542cf89ba3762162c4d91bcd0ade15b82c504823722162c4dd1bad0ade26c8de4855b0ab415b82411b8d0ade26e8dd4855b13646f142a985520ab41208dc4855b13746e942a989b2378211dc23b055214346c842a989be367a14cc2d3053214346c7429989be3672145c2d1051614346c6428b89be366a143c2cf050e14346c5428789be3662142c285058a02d464e82ac850b06b4664422d845a0adc1548299193508b60d68cc683ff0a2c25f81ff050e08b414284e28b6b1b4c55445b3925a1b1c3cd857c822f06240b78133022d13fe7338e6908ea13fa2d8cab306c6102c20841a9835229f454644e995660fa427444f18ab213c22d7c9db0a0a2aba25bc189085a047408b44af954a1db425b44ad830e12b2212c17f095d01c60c3808b00e1108e4c18985084a108a14fc001054a10ac14f4357831205b409a8116801300241ab45ad830e0df22d5c9e313e22762123c247154916a663986a318e1169e33a8b4d0cf516961258b0b049d05560cf849f025e06f409181548b4718940cd8801120e1932190c937064116863f38aaa8b3b1f04554459b8f7e2aa22ccc7e51555165e3f08aaa800f001c42f4595800221b22c9c1a3141516464ac8ab4834f069c53d43df87be2aca1eec3dd1565) (q (ReplayFast.packedGroup 6 0x164455a486182e2217e023857e90bb05a40f086e30f1a15f242dc60f0dd521664928a3f145d1bf64548a430f221bf242bc0cf02c5214e2f6830e8b2318b436685908d8f2a942f385748afb1b1c2be4571949e15c240cc1e70da5205652187df8f221f7a21bc4370872058a18ecaa9102a15b2068c819156902de06880b70f1a0c72060c0c1018a058a426c4bf0bf920fe0d683c90d5d1ed673881a18f6a3a140d04837933a3be207acaa3009203d2419c677168e19e2362c76d0d8910d646088c3086904fe09f817c905f31cc63881090eba2a8a3a4c7490b951fa652685708693385470b8349155d17162e282ce893f05cc3f4448f954a066456c819688cf119c5544131893e04c4247482d954609b407b482982c205940b1481d93ee07844e948198d9e279c21a481596d6120a17cc2f9155d204e04e816a901b2aac69a8515101334fc6aa47e389ee124459187e280132154004409989160264249480795521fbc0ed480585460b8c375450b9ab6142c69a8d3e90032abc1448b1f06690e061c08aa28e1f129c56046d18e1e109222dcaab0aca116a0eecd4b0efe35320ecc1d903ba2b02092c1250da22a922c0c0890b011fee2798eda8fd313f40d747e78c4605f23f2c4f709151f8e27b84928fc31e843efca6914610e761cf8b1f07390ac61588aac8fbb04cc10447db904e2aa23ecc705000605aa3ebc799148628c23eac7a114ce28c23e8c003077205aa3e7c13509151f36521856c8b2b21fc2ca47cb948228c23e4c1b515b606da2dac5b515511f1613c81ae8e5b24745328a30832b2a9409281948b6b1e642644053848a014c0784125824a16d455a41e98ab615ac51641df8e5a07a455541d799ee33e40eb81df02d51f0e20b87c1811a0e62232c69b08c91efe0c8806b03251eee050816a8aeb2a9436789e70ae901360268aae8e3f195433b45fb833e05f228ccab114860a021e2cab1078a163225fc71f0bf50b3e28c871f059d0b5616a84be89a70b5426941a18e3e06822e9c2390ba5136634284d8848308e434281ff0482382a156c6850559134611c81ff09a235aa15bc685056d177e34285de850b08e4142420184720802014c1ff047200a205ac2390169132e11c81ff09950aa60ff868504720aa2143c1ff04721a141438e308a1b07fc11c850c8f7307fc11c84d11ac90a9e11c81ff054d06b611c81ff03590a5e11c81ff052d03ae11c81ff01d50ad611c81ff056a35022e6c2d50b990db616a836c8ba30b542e844e385aa138a2e5c2d50b9517fe28c85fe8bfb14642fe42d18e3e0b42169c71f1d1e0b4a3dac5191d8d13ce28c8ec88827195c32c816884fb1584279841304fa03b23d9c6570cb208a23d8c1370b091eae41387768f5305b40b881628f4f04e410847a382f205ec0b147938f321e44555826b04a11e262858d1f1a511e164f089e515851e0655180db0bea04123b2caa5095e17ac3b687648eff200c3ff817c8ef7101c196477790961c844104771915e22c40b4476596b611aa1d9c3b307762b023b1c2eb05de058a3b0c7a114d22892326c64d0aca1d7e3d08aaa88231044559475d98e61a8c638475b986219546194755956238fc1cb822c8ea72aac2b2813904151d4648e862d0af11d3e303816910e225823a6c6070e2a05a23a5c26b04a11d267808f0308423b947754747954a179c41a85748e8b3bdc3828ef88e8707fc11c81ad07920a9c2978ce48e830d041a18ac08e7f0b5c15e833a8e7b09ac39cc139036d1cde7008aaf1c463894399c5171c121cc66f48df28e5f387c71085171bd216f238dc35b0b9e0e2438d45978b2e2dac27d472d8f262aa2395cab305da1c961f8834f869e0ca238acab5147e175e4388434801708e42eb87230e2a002a391c6af199d146675e893d1d7d08e664a8519192a325c391823915511c8e0928aa48a332ad42da8c9685ab146455741ff8e4607fc2f682d48e472a9455682d5007207fa342c68515591c7e74983f91d211c6e7af82928e2b080405a471382ce1c2e27a84c68e1314bc668470789ea122a382c9a3134205f2381c17302ea2752380ca67125e28c2283c50709ee277237fc2c9080e0e8a18ec169079e1b9c18e46fd94d21a42080c69d020219e237dca690ace0e8a33acb4b0ce91be634f86a115851bde551869b0c5e148a140cab10502189c22543c5969a0f121f9c3f3169618f237ac4f7098d16b631985ac8de7101c557463d95521fbc31e43f395521fbc36683f28de31a7c418867a8ddf059455246d9808e140c09c8171035d1a360b481e10db21a32376c83b106a09340ac8aa4824f15b4093859c8ccf2aa441a86668dd70b0c2c543f98dd60fe455646eb92222ac2370c0310afd0d4e551863906a51b6e55982f507ab101c1ea46d78916124c15f807502d51b565558a670c951b4e2ad85388d0309ac34046c58ed205f2360c2ef05d61a5a0e8ccf703a233e235fc52f19ca1372116ce471cb639c20edcaa90b362d642ce40eb83b603ac11646bd9c3e1aee6f98e088d7333dc3c18cf88d6f1b2435ac83504d11ace77b89a31df11abe67b81c519f11ab673383bf1cd11aae33e846a8d5315941648399166e0e92346c2290d191a9e2b4855b0d21123e2478b2109251a9604680f08b3333dc3bf8cf8883f159c2ac8690822b3484694410d9cce107c7344103821a) (ReplayFast.packedGroup 6 0x102c352419b833605f24a4c34b04b524b612c832c8ef722143bd48a38f22299c348483f89ea2aba3dcc25704ca09423c7c125032d1c6e52883f28d0b095c13382508bff1e3c2d645cf84ae099c12642cf872e38f2166c5cf071108e638d8ab2819724b4065883e83ff228c065892d0bfe0b3c34281ff04720b347404743925a032c3a145bf914616fa120c92d019617fc12044d1819624b426845e9914617a21c8c8a3072100a606580288997032c49684ca8553228c49680cb0bfe0aa2286c0cb0a19142e065892d0f710a9e065892d054d06b606581ac81d7032c07543c9925a0f2215ac92d01960ad2005c92d0016346c699435b8a160d6a1c4c50b0711251e4518e34928b24b468c4943925a345a494c8a31c6d0c5e5568929062d0f2e1e5830e927f052c088492987f224a249dc40f01920cb2335c7ef0cd524de018800c926b04942b6471b88160e3a143c92d1146032c70082868ba3142c2e8871a8e0b12a40cd87049097355c69085b68fcb279c38b89d48b7315943f245858b720a2a20ac92f0a9101765208866806f017401b881283331054076412b955604e4109406f80ea01bc0cc4119825604642c2475f8aca1d7a285cf470ace3d220e4cd450a15071e541892f145903960e381c901c9191e323884b104124ce3fa822315551a562f38694822315b4088859c92630474308492d9a1a077c6874789955634dc6a1878892571fec77745ed956a261c2b945bb8b76136201cc5ed00722a92494c0390ce501de034807704250e861d08ae90745248e6a5821f1a9920261118d1f1a9a34a4404491984da0324127475b81962a8c62d875d03590a5e14b80cb986230cc3ad80cb1545245e6958d3f1175244e41d8e0c9223058c47dc08b07310a5e14b80eb0eba31723e7c60f05921f3a47cc60f06ad064633c8677106600e440a819091030f9444045fb877224142fd47c18aca1f0247bc2c90aca1f0a475c28b1aaa35a2473c07302d52396030820880b7016c0b548e38eaa0682470c6e91301235e558862711ad236e09b84b6851717fc14544d98bfe136214cc5ff053117762ff85dc847717fc11d42878bfe0a1a46bcab11486112a469ca330df1234622d81e3155517ee2fd816a883b1074556477f91a21dfc3f7821291a305f43bf87f104250ae615c858a8a5b14b426684c690cb2aa431388648aff09ac12440c7818e010c2bf48cf859213c4034848a8b2f2aac42886e90c5e165a466c63f028205f2465c139092d014602580510731015e1d18057073123262ac85671459231e52188a914511a2e55180490d15231632988271041230e494857c822b35642858515022912a625484ab02d523063bf8aa88f0f33dc3c38cf89177355c68f85b68fb312ac3ec413f8cfe04fc2bb44d789ae2ab2092c1251551187e554861f0f3a15b23f3c7e715611f6625487d885c323dc17047078e0e13d445bc069092922d613882508fcf1f9c1814883956223c444147e582721f92144caaf06762b74144479b8f361e740b448b3955e140c02483308e031e44380487d910a2892273c4670a8628b220ec41d09ce2ad44f38aa48c8721f45a386428bff35dc40a8d74816b17fc05a88a519d902d605a8d04914b33dc67c8ce5161d228e71688851c5522865548a410ad9227e55487991486189c09288270ad922763298aa29137249455a4899854a0c3a44bc1c3037e2b0244ac61d0a95224e4ee8b6513a5009e551840b004d224610e850305922cec24648659552290c41a879b10c9223e559834b080e192a446ccd10a222a9468086ae875f0ebc126487f8b120a0e1418aac8c972acc172887e8b432aac53387910c9619ac2d0463b95062124329863a91172a0c11788491113194c410485d9ce239cc2898e530b811da655287690d9615da0f6c85d03d9221e55188430d3e148a11ac235035d22161b18ab2910721cc1e2488187de2b0243fc3e907bd1cae05f872a90fb188c34d8678839f10f421f877c839307240e7831a90bb00e4556485b947e17f2337c9e70cdd176e52481a68bb3176c2ec8d4b1a9a350c69b8b151a69196e5548a410cb5215e008801704b20b0420383988bfb289c5b78a2e89e72acc1ae877a897f12fc27942d385a613ca156c2d30bf90a2e14582ac850b0a1468245ff816a341a279c4f30bfd0b162798edc856f0adc34282c51bf9210615b8df890770adc6fb42d19d160b423bec0cd10ad1de61cb8ab1021a1df43bc84fe8cab032c32a8aa28a0b1414557481590762aa232fc0cb0cbe2a8a3a7ca3f0e9d164606c859088db11b442e47ab802a216a3a8c75115691d363a68ab48f2f194c3d541cd839a2aa23c0c40715651c3e4548814801327ec004456994d22aac2b487a68ddf03643c043f387e62aa2376c8270dd91b46413883b106a1bbc126460b8ca6210434f821685bb1e5c30f860a81ab0b7455a40b781aa02da259c5f70da110ae77b8ef902921c3a038c1e5019a0d84038409f88560d7416384b2812f025c04f848c86230c44556487b83be05d440b82488a23174c28840f78696101c16483a081032a8c04080f690f30d2c37f487790e22342211c387084620c433b45978b2e2aaa43ac26d155521b65328a2e90d7290c5154869887a10fc0b148678f32289a432c6c30ad913265548627106a1322431ce8905a10c7e49d831e8b23)))) (q (q (ReplayFast.packedGroup 6 0x1e64435417782d60b5c020833c82df05dc0b749eb8e46265a467c559119d20de41b8ef693d3179c2d349e38b76269a347c68f13bd15562aa819893bf013402483e693bb2aac2ad813904111e9e555855b0f4d275e26a83588d7f14444cb86bf0f251f3e2ac87ce900301041a2880082df05bc0b149d5924a1f822cacd1f1a52165455449d394562e0c5134549923a15224e8c7f109612726458888a929b0a5c4a649c18a062aba4ddca21143a274a4d7ce230bd1268e2dd8515155126160de848e90f70324139887a929b14444cb494985e2162a3fac77d0ef51bae5578e010a2e268a159c2f10dd50a4e15982928f1b1fd43c649458b0a26bc145423984722aca06dc0d901b5160617e85810c110b4673882d092871df41d44823904619da406ca5d0bb51e564208e0c8b2b167c37742cb90e2165214ec29d05950d9e2ae836683af075c4a64775901a25a23b9c7730eea2b0a0d5caa90f2a209c0d5493f81d61372494ce23124123ee55785028e9705643a548bb8f162312298ce611ce9088e29f853083af34dc555822303ae22ea31bc6570c6d23e647d8cf68fb33bdc3ec8ef8871f2acc203838e8b071b342c146eb86d21baa3e7c013001e1f3a395c1ef002623e231dc82b0c751776559872a856f177415b423b84760ada2efc5dd0bbd0d6e11d85de85670d6c159429d86b60a722f4c9290bd124de4948e4c924324a47254285850a251205ac0b512890a666b782988f27340c4a141cd829607323c7c98515651e360ed878e8d1b1e6c34643d987b22aca061c0c31545199e3cc86668b23252455940dd81ba16423aac1df0f251b8e213815d099e1bd20f9c1df03e515c641c85708873270455941eb887207aa2bec9210af9186e3c686e28bff186c2ff460b8c162a8a167c2cf0ea913660b28936848b236c49f87b08217272426c403f807e042c12247e9921e1fa20adc15b02ae058a285c50b09b115c64878570929f211c3c58820922f082402a8210862f0c5c18946ef9376245a372c90d0f09036e55180db0ddd13464868ac285171344145458f8c62163a2d9c6e50b6504165518465129e04121e4c3c90b3d0f6617283d8939738f411649c99a3e142a4e3c3550c95271653e8a3b145d270e3cd88c6928f079c48c46a9880e1aa2446c88d128508967108946843709ac0ea820b044a086c56049c186be14924dfc229136526f649e8429136526ee4d78d54937333943578286933326641d149b795660d2c1f483dc8e4b1c9455949a988ca128c33c46bd85921af2404caaf0a05075e1e480051012075a49fc1250af106560c98195135124de062893685bb18cc16e454388ce150c49f49b39506219a074cb5101d126be28a8d368ccb19943be49a5988e33445528aa318b61d7406541eb82ae07aa320c641090d08b611681a0844734dc6aa88bb134a077210fcd4b1a9a0774111821f0a1d26b66a58d4d0446087c16b49ab858a3bba4b0c40705ca2582292c525156526a640a831c8afb1e342be49a79bd62ab45578e010a2e16fa4d2c599079103ee07d8672934738244c7498b8816262a4d0ce671cd20ed61da83bd158126766b6829893372acc2fdc40b0192096420844a99dee12a477c43bf877e17ea4ccc057102700ec40949979a02250a4cac9d716fe274a4c9c16111b5244612c891090b7249442d47ab85d21eaa4c8c083077e0e6a47dc3fd19f10d9e1b388fa8f570b6c3d58162931f387c4a3498d94861e74513472585ca1c921eacab306be0f5455942f985f22aca4c5c08907312616205853f0821160629f858092ff0f24695497d9546316c3ae82b492f70f242db497986960c6c1cf49779cce39a435685fa8a4b102c0648410871314941c449758f0a276a2fdc90b0bf525ce70f89471c8d25be42b877c8e5f1cbc4a3410395461a6c081852292db2abc15d833f0649212e6958d35101a34fc42544779cb61ed21cfc3a3073e0aec23b49699ad20a2a4b3c3c91a5634fa3ddc3a300ae1eea498c2c1073100d65568035068a0c4a42ec08d0a61162e160858a862b2ab417288810e820c5235ec05705ad03c635e89468187030c04480f0869f0d3c55946e79dee1c1477c46199506249430c42cf9c92396c42e82cf1ce115f6373857c8f1f16742cd88150f1d07ae0f589308e03290c380496186be0fc405f83e092bf293c5258ac292bb145c6f447d7925e2a0c53287d68b7f16f42df493390e62582433ca4310cd0ca6194839310fd130e5548a51098521d66a589331a99199e0ef879110ea09220e6caa9106a199c0e6817c8553225459985d083ff07fc1548e530a2617124adca57145d1aae55283710d55256613680c90491255e2f589358d3a169a31dc7a10c751e7e37c85a688c72a9438889e70ed1117e231845f08ce24d211cc0c9047118de3cf863691871b3c18e446b954a1db42f5846a81f703ec33b41d39552189c0e941ab8c4e29440d546bd9c022abc5568deb0a2e1af244ac3f906f11b8e38e86e3118518de31b88948ba30fe419444e389c617423e8c6ad02d60ee673383b91cd11cbe7008aaf1bea3824397456f922a15ba30ece671cd21ab43e8810c8b5b18742d64751956a036406e86cd0ea117b655a88730bd9255644187e692a321c4225456b8ad6156c51746ef88ca1bbc2fa894f96a6148a4a6cd4b1aa9252e23286768d4b) (ReplayFast.packedGroup 6 0x197217dcaad05f62a8c17f84c886ab101c55742ff8bba2acc17688af110a1e6c32885e70cba0a0c1ef8407155d0bee4428621155d0a4648e805c84fb2ad448d80d084ef09bc27c852a837306dc56f81b883371ae40cd809a84ab1c5c0ba857e8123138420e80911549010e492804280070bec001829083f32aa452186270b3906ae3ee812f02d5045e5528ab50d9e279c31f827713f5021e26a82e70e15016e4578a068087290441e40279566009c37182f5155d009e02d804315622ad40138aab103e216c559835f0ca6021c55140a785da072a043c621155d016e0218ab1156a22bc0d5841280872acc02182f5155d010e32f8ab30726102c44e4027903e009c0f381e303ca2aa455986090dc62ad4021892500b9010e32f88850ca628f45514027822e010c135868b09ee206c405865f103e2aa432986590cae2a8c55980270d16197c3298aa3156609f40b3826b04aa095c12e8117027212dc21386e30c12021c053866d0fc5009e55a8a410c0e28b40f4808d004e102c28f87c1105a1f4c02d81d503f2160208bc0430272207c0b38885022e2ad425b86e315521ecc4338ab315620bfc16c41178086221440f8aa900ba196432b86068087206c405865f02ce10ec554865315462acc1ed835506d62ac43138a430ada049408b860900850f6e3298aa30c422aba053cab31546100c1ed80a71059010e18680430dc22ab2522c44906191a2e345865f155e21f655982f5071d1a2e497868b0ca62a8a345c6530cbe21f4559840b011a1a2c557487d9036207c5558a6710fa194c5518621155d28f655981e303ca1824205832c94732abc20b82c9116518fe55a86cf13ce18fa233c467147e1b4c1aa8ab08e7f1cfc0b547438cb61b3c09f893a8e73249425c44fb827a04e427d46f58aca244233dc4f70e7118ae33d803980722ab230bc55d073d152e30b862b0a9505760ae86f481971d0c0658aa4946f0b244114a1785060f7a3c7cab304b21e3a500c87f05620c3a125c815104e092a10dc21b15550a161428cf7016a08046688ccf161a33e21fdc28307f5016e0f1805a93931e844e4420b84162aa2145c2a70515222e3d0888a856b0bd451b42a7854e0ad24ebc2a7142d271e00b8a0089c71e64271493b92762ad248fc91f155d239617389d69003200455748bb938e2aca450c84911751f5e45487d6907b28b45bd8a26853f0b8c14f428d851a2a8a016c2f700591fa641e87e88567110c1594637915618da395c00f0e550a461488e668d7f1afc446485d83ce1ee200ec01d0032026a411c56507351ec60ac873c88a309c4424820887af1a7c411421590ba2a8a04cc6970d01016e0bc843f026e1ec410a809900da016a017c33b005e0cc2013caa3011a009a072c0e507ad063e0c78aa485470ac4151845115611c36415870c90a7018c472445395521b3c3cd883511411136229844d10a51af635e8aae91a728e446946bd8d7a0b2419d4a3b866206bc03f80610ef9239e16b83248fbb06dc01588e68f2f2aac13587dc864b2abc1928adf06750ae64f3837a85430a8415c44e395061e5a24acefd1e6a138a248c495160a12421f1c3eb07c6225a148ce690d5a0a4251bc1cf0e1528ce3cc8a41145928160b981cf0de90fce5548a4107e5147628e8aa8836701040d9403d84e600f22bacaa5106a15d2310cab30c41014e551840f0092014a310c2f5116d1476310851c8fcb09b434b824887af05cc27e826b07ae06dc0208a04805706dc01581ae83632c1c0d84333955e140c024833311651da649287e48e1b2a94386876894332ad43678a410c7d196e554879915521b3c412865a92771b3c5208578853f0b0c14f48b792762aca245c8b709151b5e19181b700561b5a16ac5c705a9285e15a89688f9b39cc0d047cb8f321f2a277c7cd15510c5e27783168f93151c0b5812f0f91284e0de812d036d0cce592833294030ba42c5485f82c60ba43d4885e928b056450041159a521e246a2811491872aa441a88c28f831954196404f84b21f02025c04b009e0cb244dc4070592015a377c2e5155916e63dd84591136232215ac2970ba633b44cb8d2b056a1bbc55442c7858e10f42dc450b836e02642a343ed9546103c064868a86f33bdc77c86b3095618721bacab310f2101c1a5837507bd082e265894483a334dc285409b99ee33e40e8809a81732acc05c83ed06960de2033c06700e6082a508c1c100820f5a507c77d0d2e15fa506c35510f918be533862f0fd5282e1368697049d16d626a87128aaf155c17a8ab28aaf2a0c2da85571552282c49e84310866219c3fa8ab2941716d427e8173155a13342634a09880e010402382590f75281e51f8a0687572aac09c83aa940f181c51345578b6a10bc27e8173098e1334556452b881a155c29545b595522ad441286270b6927fe5138a2f03be15a24a4c35d1291247e19f891e93db2ad44f3891b13fd1fa64f687e8940b04b40b54a03857a1232500c897036d27fe55a86cb1312121a13dc27b0aa9189631287c68cd3099c334491f85760cea165c91f059527f643880d08e0b19fc382437b956a18b42bc85ed06f527ee09f857893f3101c024808d04f214fc07e49ef8ac606624e9c7991486274a146c29b16ae0a32444c82b1111072e0b984c68137072c0b540958136025219ac0410669025604a848c90d7)) (q (ReplayFast.packedGroup 6 0x2ad4121823f046e08c45338aab02262abc556888e82272ac451f8aaf080e0b940898505023628ec48f8aa90f32209c31384c90ada2a94092812d0a5605ac0ce819682272abc5338aab14be295c2b38ab301922a8c2338a83035624f41ab8ab5048608fc11b865f039e120426383ab009a114430581130d4220444ba413d930211e423e848113e227d42bd868b036d046e54181b310022a9417c84c50ed101ce559839f155a06ac233853d046a01541ab8243047e08dc32f80c9155e2a8c09e8a83127a2ad40dc840705ca0e7455581970426129403983e713b612ec311802b0fba11442ee80050d3a1a6c558817d0236121a1f3c8110e2e277c552896d0a8d0e7e5568ab3155e03245518357156a279c55281ab08ce14f409e8a83127a0154121823f046e197c0dc8407037a0e740cb8547057616521cec40703d2212423f868f098d08d609e8243046e14144f889f5046a25c42bd868b156606de32f823f15462abc11b8243036e2a0c49e805506ae2ad4245839d155e101c0db88490dde2aac0cb821300e61f741cf82bb0a150e761f3808f04120e7431d8633154a184c55484f91561114655182170536023c228448b927a14cc1b1848a8a7b06ac49e8357156a14a4541856714662aa2285c8130675122e5518a2f144a234c407821688cf2acc0648aa309c62aa21ddc8570c0d0dee3af88c8835706ac559430b956a2aa45208aa513ce18fc41287428613141427e837e835706ac55642a189f60a564ef84c683d30d2c1af836306f62ac20d5c0cf06ae2ad4121823f052a28fc0d5835f04b20d8c1bd82a083572abc14a8357156a08fc02a8a3f05ca07a45528407048608c41ef83e507de06ac1ab8ab5155e015414a82e5080e24945418a3f0f420c240648aa306ae2ad414a8925150628fc3ea88b109f22aa2184c2c90a06232424583a300ae05dc1fb41ab95560a843be81ab12920b04184830b0742064c2a383bb00ae158c44b437b9506216a150caab0c222aa409287db0f32189c3de4177814205da14acaaf080e2ac41a5864a851b159c2ae8a2c825b04b40de81b883d3032455180bf155e101c1ab865f155a07a4558834b0c9507a655a81e9123620ac4f38a3f12ae196c1bd41e98a8a163a0d5c0cd019e1df43b182590541065e555808504122aa42b3855d1465063e092818e80ab0a5455581390c420d5c55a8243047e08dc541892515662abc2818055102e1c9c39487170e420cbc55281e908cd01562858aa300aa138c554413b808207040dd4055955e0d5c55a8ab315061bbc2818295155604e4121823f046e00ac09d805507062abc2818021003e1cfc556405580aa1e64554413b846e090c14a8aab02722abc263804d06ae2ad4541850b154604ec11f8197101e01540028465051a023c4ee80431551065e5518aa90f32231202ac50300aa010c5544055955604e401587a713ba01540d5406d80da01cc0cb4467944a119c518450b81922aca269ce01108238342f087370722248472f85f9109a180473a88630ff63bbc78085cb06da0a741c484d31dfa3bac76b81a11ce2182472d42c3955e0b0c459429586ae2ad414a850b156214f45288aa88a170a544548ab0852b2abc14a80c915650a56541850b0c4229a455188490a82090c11b865f1566283455688050c961df414a804d0fb61ddc26b454186ae249455a453d95062752285c78b155104ee09d8aa301922aca09dc13b155618e4424850b0f42047a285c13b14d22aaa26bc135098f140c0d743a79182120a0f4c56714ca15a4263820882772acc09d8357156a090c54189250b5e0d5c55a892515062abc55682e501922a8c3108243047e08dc55484e314821e6402181e90a0604e426b88a9110a2ac4369864b074e14f42a0850a8b5f2a944f3871710561b2c2d786b90aee1e0c39e450b881a251226bc79914821f2c3ef872d0ad22774263c0550a1504ee557862106ae2ad4121823709ea2ab4173813b098e135c26a8aa50d7220ac36585770f0619ea35cc70d1549188e026813d0eae127a310c62115510cd655782d70a060cd439f45818c461602345c50513ee00aa336c50901d918863cc86208af701342828759035d15ce2b98b5d0af518266f986088c8b347c1054621956603340678357156a2a0c021860e8adf29ac42789f50add08d628282348c131bac723460790a61df21abc3571566033c06686448bbb101c4bc4595955e0b94473450f8fba084a049c71711110096049802502c50776491850f03b90d5e5598aad06ae0b94557458f8c762aaa2c5c4cd0e150d5e55783570b162ab2035c4cd09fa131a032c06b00ca06e2034c07500d206e20d9c1c10365162e4478ab08b0b133441f84c68b031a6c47a858e8a57123c55644f9904e2a0c44588af0e0106460c88aac8517032c68f85b7052e1afc2ca8aa90b0a0a2c43a81dd000a026a201c40707bd0d5e556889f156608fc557840306ad104e497886c8807033c12c83db0ef90ff6313871e8277239438b8aa4810f10ec0434121824204ec3e342c799f233dc6a58d4d10ea200c1fe416f827213dc163808502de1b5a1f8c43702c60b6c1edc2a50b150a2600f8021155e0b9c16b82bd09ea0a2217fc08b07550bee17d88af1162249417f866f1436132217fc8af1566221417c84c90f3603cc0778aaf155a101c1ef83f107f2) (q (ReplayFast.packedGroup 6 0x2aba0e8c4cb03a10cc65568ab312c22acc1728407110a1f044428ab305ca101c5528a2316f222c445783df07f20b5655488350c4e197434a856c84ff09fc20d866c83a3268c0e8427985aa0e22076c56101d906c62818139038a09e402481b0864715642374225844a38042de431b8a0203b20e2c0490a06071214dcab11152146207cc2a301f20a6a018c1630062217a185c7a50b590c264c1859285e30e0c1ef42db85ce05cc03542c38d2e236c0b142a38cea19e2150c69f10620ff2083ce67120239a207ec083076603f41cd81070a9a2b0214acaa513ce0862148ce01155e08c42f1895d1075094e557840704a50a36205835d0659090e557840f058508fe15282a3156908f64668486846f056409642358f5215fa0f4c14b021e1b12032caa500ca261204ec03706790096541809d004a1df45594025846e090c11a813509ae01041ab8ab5004a140c02a805d070608fc11e84c103d22ab211ecab5123a2a9438b830a83d32acc172873f111e13ac55881e90a92156435e4235846a138c5544235954603245594025804a0d5c55a8925046a087409a877d156508d61ab8ab50ace15645198aa8813b2acc0648aa300aa0d5c55a805d048608fc11b82f106ba08d4559805d07060bc402a835d07be03245518357156a090c11f8237123a027455980c91546138c554409d813a0dec2b284890a9a157c51f8aab03722ac431d83e3154908d6012823509c62aa211ac545013a2aac2b385590e722aa204ec2c90706015c04e83a2846317847008e0c845f058c16d893084270a5c26e41d78272131a0e2c1390f8906be0e287668357075c4b4419799da265a010c5731569007e557801f0042065a0cdc1e70e95051628187ce827b0b9c2c54113956a1b340a087fd0fee1e142bc40e58eda161a028c84510aa2b0a011caaf059215640288022804b00940648ab2804b00942818aae804b03945594023888a183c01280230661039602a8aaf05922a8c02e838306ae2ad4121823f046e0334072863b03d22a940898aa309c62aa2089c113019e03343078a83127a0d5c55a856714662aa2089c3a300ae01a404e848d00c21a62072c055155e2a8c02e8383048608fc11b8aab0aca04f404280e509c62aa2072caab0aca2abc164812b02721f74118809707a60cea04ecaaf05920c94281809d005e05ac01084c1025e2a9431d850e807b00f43e4405d95660324551805d09c62aa202fc74509a5017655780e51556017c02e8357156603245548aa31506299c55a891d0f9622840a2811281ef1e1c0cd40e595662abc02a840701ee017c1ab8ab5123a017411e823715061c5c4f386ef06120c944f781ab080e155c558834b07420f7c04e83ad07d603920d5c9db12ca24ec55440f780ba03dc5598aaf00aa157411b8243154a04b411e840706be015c2ca8aac833b101c48f40f7846e090c5528aaf025a2aa4541805f06ae2ad448e805d047a01543cc8a4105220a344428aaf155a2acc20380f6832f101c2ca4113845e22c40898ab081ef015c2ca405f80ba2acc0648aa3032e051402f819d00aa197c55980c91546017c31d8aa510921e840cb888500ba08f41218237155e101c28181b309820c6c37d80f7011e0a820cecab11392209c554405f80be2aac2a28aae832f017c0cb805f00ba08f402a8a8306ae2ad4492864d07ee2acc0648aa3048608dc0f4863b154a01a45574197955615145574069880e140c03481b30f75017e121823f046e2ab402f8ab300aa2a0c0648aa3019a033c3078357156a090c11b8197154618ec55288490cbe067455741979562216c45789c9104e2aa202fcaab02560eac09c808515662abc172821280bb0d5c55a81ab127a2a0c02f8533110a0174554405f846e090c02f8197035e2aac11f80550756021409c856502562acc55782318592140c37f848d01421f72109caaf080e140c48f87dc836f21a40118322835f06bc11b824306ae2ad402a81ab032e2acc31d8aa5155a07a4541893d155e101c281888f05ca13045588a3f06f61af20d7caa301922aca0cec5030366130418d887901ee11ec0478294832f065c0648ab2832f2a8c2718aa8827b015411b83ba823727dc4704113911e2ab203fc0850a8d01ce4f3834c80bf044c533807312c6159c1ab8ab5130e262423381ab02362abc55982f915562a0c49e8357156a090c11b80c9080e2a8c232819d009a28ec25d813d154a14d45568aa500aa101c555893d06ae2ad4121823f046e08c44b6807f00be018424781970a8d01fe203877d12de01fc0428594833b032402a823f0cbe114414d80610339046e0898a6700e6258c2b3846703562abc08d80c91565046e1ab8ab50c322a94555898713122a0c02a823f046e197c5518465023601840d784c5097606dc026829b011e25bc55941b7955a08dc121812d06ee084c042854705ae0aec0db8ab2842701544b78ab2835f2a0c02a8357156a197c4ca8811035d046e1048451011e01342a7849f023506de203833c835f153c559819d811e25ba08dc8111329044e1ab8ab500e6261c4c484670356090c11f82370cbe044c23c8481035e2abc0248aa308ca046a09ec9e706fd046e23c8481035e0134228411386ae2ad454181ab127a14a45198aa880e7119c0d5893d048608dc0398ab3019204f45598aad08ce2a0c0d5893d06ae) (ReplayFast.packedGroup 6 0x120a1f8ca65118d0f5620382f507250f0e1e483e6876f089472340439506010a1d2c77d069d09fe69b827e873b0b94012838e86b30d34391897e85732ad448d82b8823f34fc08f422985ea0d62043c229010d0b3e3ca82ce823f23ac08f83e6866737cc199427f92fe09fa174c4df0449064e2b2819282b70e7420a40c386ae0cb200acaa30816030c174801502b50e861548676873b2a0c011870086670e2405242e9955e0ba426341db955e0b2420b833283ab0b94557410f9562043c312418f955229440ea81db031e166a1a0c8af147e21da081c14b020605f219ec473004628c2001c0031dad0b3e4948733074109fe69f83e684c7009407a4243885e01aa041caab05ae020c3a042218d4a2a8a107c5bb023e042a0f9c3f907d2112a0e5cdf509bd05c61388849049100b62ab802d154903f61ba897b105e23e203dcaa318b616a403d40df9dee267c77c40c79ca60b3a058caad0a2e2aba056c09d073902a61ea8ab2814b0e8404ece011c11025e551804504c5020e04285510442083a038c2f509fa072a02cc2c909ea01c421383b700b211645598407005d01c617a8ab280b302142b280711566101c1648059074a0d840418aac80e32acc0388aad0107109c04f87a3027901ee4bf8709069901d65578341080a0cea00acaaf002e005434c824280cf0b94556403b86960d7c1b0835d0092105c164850303e609cc06487a9007604e409a869904b20cf41a780df018d00ee0f9827306ba0d843d4834b1562019c55a836306be249451f809d03be2aa4348841f0a060b2402481bb007601d40de848d154a25ac0b8403b8a060d741b081f30f52012413981bb06962ac41af8067156a28fc06483630d220934554803b05ca2ab201dc07b04fe140c1648049082e0cf41a7803b015202940588ac1010602a44518a65155603f404688131045020e2468097015a05ac04180fd14d21d4a0b8c9e7127502761ae83610f520324139824880cf0d741b081f30f520324139850305920d2c558835f06c6012420b83c307e20fdc5548a430d2205c40dd88911146299455587e5011a078c4fc882305ee019c04e43f786ba0d840f987a9019209cc12443f183be147c3c88aa887870d741b081f30f520324139834b15620d8c12481df1552290c20f41718a060b241b08049082e04d40b881f58d320cf20f9c1f306962ac41af836303ea0d7c541834b15620d8c49e892f043a159c4358aa883eb26cc55441f386c201241744171826a0d7429f835f04b20d2c34c813904e621840b8834f01bf0c1c052834f0492093406f80b103e60fec1e181f4852f0a5c4cb8793114a084a1f5c0c904e609221f3cd1f155223ac1bb85151a6e25ea0c7c815031d0f8e0be862d1265000e0d080031ce10f6e5518c5b0eba14321eac40705ca26da1e9c97b0e460dd20cecaaf05ca06721dbc4f509210bce55782f314710ec62a383b1076e225a1ddc5270d890eb605a878884c3012413043ab9552189c52888c281d703ac4cb8793114a24fa1d1caa5199e14bc4a64277869a25fc3578cce83bb002c05a85d90f1209da014c1dd00510e867128920873f389449b439d9c4a17a21cdce23126d08c6420823087132104707437f907608c214ccd5705310dde6ab8968850b0a1469740b5816a34ba005c0b50015032e065859e86eb032c2db434d819634aa14bc2970a210cc614b85d281d703ac28842a7854e19120b7c08b02dd0cbe39f8aae861722bc4e442e996062abc12981350d31017e00a805e858720a4161406b85ce01aa171c2e907e1082e153820a84030804559428d851a2aca13dc50904f5055e17183da80b7034c02d4091899a0242055c15701550c16458830a86032a042b742cb914e0b2a160caaf05ca094a15ac88513662ac213bc99d0475089e49e892507810806176846083bb03ac2e941938272224208fc875003a1e1c0ee40e78fe21602043c32f0ec1008e0118aa308722ab2011caaf00462acc01286ef071d017e307861480472ab4559888500be0cc40ac802303120d3451188a9155e101c1c783df019a033c3be83f105822ad419281d306020c141838815138e064c3df8529133101a61fc871e80bf2acc55682e5155d008e45480691e12008c3b88ab3069a0cc450a8a23110a2abc02f82e51559017e5598aaf080e15641648399011e226c6b08e7d1ca608e41ea838f06ea0f7c3e0804b18b62694075888d109625a40ac8cd1040202d462d80eb111a34bc4d28d2b0392002c2ec884b05320adc0bf8e3d155e0b242038aad00be183c1ed83f1066e12dc09a405f956a3b340438aab0bee21440738deb0dee148c08f8ee50d3a043402f4087864a16542818305060e021c26040ab826a12da043c2270f7d01a61988167155e021c55640238ee205fc5598331115222142ae81e70046059c42e8aaf080e21f413b82f507be033422b853902ce1bfc15a80ab01461152011c331156622a43b8817f110a2abc0348ab311522abc20388b1143a2884198837703ce1dc4457888503c22ab4208852107be0fe43a588151552189c19580ef1376207428280230a8901a6135815907520334034437b9552189c27740698aba0b24281860f00d2232a1bbcab3155e2584556434d869a2acc55682e5155d0d365578ab314462de445888af110a101c1ea83df0f820fe416a43318662))))) (q (q (q (ReplayFast.packedGroup 6 0xcd61b4836b0f520faa185cc4718b60f6c1e942dd821a17bc16e42fd8862161217bc34913410b767678ab506de02c416e42d985b20fa41f0404b95662a8c1f6840f00950bd655782c90f020cea00cc01900360cd216dc0cf0efa0c3414f42cd8592156424b4047955e140c02382f704a504260ac82e5008e033c37040df8002128a01dcab3007622da062c95702f902a621782da812f031404b40138152004c16140a9880e027c06f40819152144c2098ee51cfa145c1cd82fd1c8e02a471e407380e60b342e4830a807f020401f816a8113109c044817905ea101c324832d02ae1df2040caa302120202156ce531c8e0284156447d83461a1a04dc09b050d11ee20782c9009d11e651a895a850f311c5518c5b050d0f6e62383da85bb24a416e4473935e02b428b873088df25dc16e4467819a033c16140fd92f61c2407e414d829a1212167ce530142044416742ad9cb60ab2230c6550551115627f87b484c7098c3c744519dae086c20d80c1053a1d2405d42c3813e0b0a07ecc4701fa25ea202cf0108090a1e3ae828681fb1a4c1ba80fd01c212f2225c97b0e120dd2001c7b5000626ac766836f05890aee76c821a80073b5c10d841b05763c04210800285e7096c179444193ce1c444ed441b82de18142108ee4882f102c27444159cfa0b3a149ca6905250a161428788852722a4515428d9dd60a4c781828c80a72a8c1398052880b05bc24a42cd9ca60e5c166433d94861e44533833c86c71a5c11a40ed881a03b215fc2bf0a1d034655a80d110e2045a178c5f1131e213417841f586c6096420f81f485e3180472380c10a620bc2004ca6100110ec60f1857e86b337cc04e80a1059d0b362f78358855b0b4415682cc85e30a4c43182f0837f07040de81c3037e0ec21f1c6cf13ce0f8a0ccc50903310fde03f88ea833309d40cc41a39342068c27f4197832e0a5a1eacf090b950e7e55a89270bad000e7728f011e063bdc77c86b31dd612ac0014359909a0d6217ec5f10a620ab417e42f381820bca1b2c5f10a620b3a0cbc723032d03ae075872300510b1630282c48577030415d42f192560bc21acc68705f90d3605d829c869705bc1b7413d9dae04f2185c1111cb6213406582fd8c02218c060892b05e70a4c178cf0105190b7634382cf909a218c166c60112560b160608f0105770a74146c5cb017509862e38efe84b70b14301421b858a3bc20b7c7fb0c0504f63fd8ef08223397c2f940cb9cbe39da005c00b0bb1030679a85cc81773cd416640b995d205ba017c011005d029e1fb8aa880bf0d9402f4089884e04f200fc01f155d01fe01b80ca80b702ec02d405d859e2aba01bc297069900b621384f7014d00a60148996804f0e442f8401583de02aa002c05d002a109c55a80050f322ab455981cf0b221324558400580ba00540138ab1000a10fc0168aae804f0054002805d087a10fc26280b8800b2a940608a831562189c00a8ab300ba073c413802701121e642138ab5148213dc49e81730882232444288b1115e191c556841105da0ffc204834f055200dc1f7853b01f62aac09c873d0222070c002807f0435030600a825b155d0226551801500ba10fc21e80c104e6022212dcab3004a0f5202ecab304c20a343cc805d09922ac202ec015155a0bb41f4834b05e2017412d428d802a2a9455688e5155d098e55982fd0519098655a8357002a098c5588ab307aa2aba044caa3155e0bcc044826084c7098c00a8557155d098e00a8ab3156a2a942678071155d029e26680a6844719ac317402d956600b412c86da83eb04d410e41a19316058a08fc33119da06842868359023d071e55a8a510bda18b432041bb90e6121206fc2c90de9028672980a081872acc1f783de814317540398e5e813b394c2f985ef1cbe0e5c71e833280e702741cf4067906e037c5614057888a0462017caa3011a102c111401595061e6400a8aaf01422a9441287171566101c017892f00e602845528ab3155e00544128717005e019c02b80c3156101ce55a8a4100e61b3c4f3857912c62ab419e81c7156222ea061c34b080e030a02bca83080e015c061402f880e2a940c985450a060b2409c8565156a24f42468a410dde1b3c4f3802f0e0a15e2050caaf156602841a58407155a0b941f483de81432ab45418aaf01422ac45598057080e0094208401f8576007a050c0150f322ac45218565155e2a0c0c98503059204e455a848d0142138c0ac826b00561304559840702b6226c2dc40a195460284559415b86be0d8c30640a18aca0b2401d87c280af0d7c1b189d280931a5c28f4037904e0b744454015802a2aac31d8aa303b62ab200acaaf15562a0c00a815b156200940548aac802b0054557802501522ab200acab3104e2abc5558ab1006e24e400a83051115005654188270f660ff45528aa3009209cc00a40379562290c5558aaf1566101c1648503154a1e6454183fb067a232437d805702b200dc5588a43104e1e64541830b144e0e7455640379546012413980a10592140c0978135080e2a8c1318049131600dc0fa40a183761234050854687fb1c844a743fb86be0d8c2fe42dd91620b721d9cdf50dd50ec630b83b307610b06557850305810afe15f849d09190a2e15387870515010e3cc8042834327ac14b40c7818e0682184c9f113c20c221fbc7ff0d92) (ReplayFast.packedGroup 6 0x311c1988ce5032e02d40058c5b07b62a8c3ae82770392267411d8deb06fe2ab40208ab5156600b47848e7d06de3b3c7728193111e1dd471e8df307220ccc1c482cf1a3e0d22014cce5005101060208aab00c2064c557406180ee189c0398b8514820554766806100822aac09c856504d608240458f0919ca147c1ed8aa3122e04ac6b08c470662065c142899d03ba02e471e807700e62e145208e530d5e0564342874b049e09fc40a865504620e4403181e51bea0e240528111155e04e42b28ab3155a140c17289ef025a06e416b87dd00ca06040c180950631055655288350d9e279c38a87bd0f3602c638c86c680c7189c367863f12ae0e9a030c04103be01dc55584c9154a2acc13581e302b22abc09c85650592075c1f0812d1411010605c8e3d00ee189c73e8ab314823584623833119ca065c05a800b1ca63b9455685150f220eac5528cd10d5e0564109897f0392267411d806307d62a8c62d81e512fa1d7447582311bea0e441c480a502220104766836f005a027c27080ab1e121df42bf8d351a3e0fcc09782410c3a02c44c786870519010605c8e3d1ac2311c1988ce5032e02d40398077075633441098aa50d5e25fc0e4899d001608ec28a81591566018c1f5897d11d608c41c881e515461a143c88aaf1ca638f46fa8389014a04440ac8e7d156629047728aad0a2e140c17284070212055478481b7037a07d412c80611bd6010426f898f0142391c1ac81fb036906f655683df00ca10420dbc2750abe0c6a032cab314fe29f47298ee5155a0f941f783f908560a8423e841480c72ab40ed8aaf017238f403b83ab154a1454559879114822ab428182e5080e042468f806500c604d40fa821d07be10442af854d07ca0fbc119894480cb2ab455281551e122acc084840705ca140c16485171ac2311c1988ce5032e02d466882130d5e25fc0e4899d001608ec4be88eb04620e4472981e51bea0e24052811115461d7462d81591cfa3b941638259046608ac1a381b300ca34d43e882410d0e263c11681b482ab2acc084840705ca1354389841b06c221a20a4c715047a128c4ab40b9955a223c55740a383be130a03bcaad1562223c557407381461e445558073156a064c55740738146077c3c88aab0aca09ac09c820901163c240a4851f15461d74623833119ca065c05a800b1ac237ac1ad8285133a0dfc48b8c5b0f3a3b945568e7d155e380428b850303260f8448989af00ee0b5c05c8aa519a21abc0ac8041054e12a46f980f11d9a01ca05ccaaf0a0602e417c82f481732494367866f13ce02e438a414981461e445558149156a064c55741498146077c3c88aab0aca09ac09c820901163c2455883971ca6311c1988ce5032e02d40058d611bd60d6c142899d06fe38fc1c885ef1a6e147c62d83db15461d7413b8d3f1dca2ab468f830b06ee37cc19983f71cfa086c37588e281732aac13585650272245c2838703057d022e045826b02e602e40db8680825f06f43c681548093012455540c7924a0bec31440a38146076c55640a395662ab4051802d1e12311c1988ce5032e02d40058d611bd60d6c62d83db15461d7413b81c9133a0dfc1c98e3d07222ac4557836f1bd63b940c987751be60e2473e80c7124a3b3c0788072818f064c5558407155a0b942818a4311920fec448812f0d79028e623833119ca065c05a800b1ac237ac1ad8c5b07b62a8c3ae8277039226741bf83931c7a0e445588a431ca63b945568ab51d9a2494314815b05f6232473e8aa519a2079435789d71be602741c484df109a08940508e4710c6396c06381591cfa3b9428182e5080e1bfc44d83df01460fbc20d8f0900e63bdc77c81490952129c20040c79bfe0ad4772892b02b239f417684d5083628141ff8409069e173c1f7842b080a3bac76b80c70f6a0bdc2df42b59e1201cc1bc82b488371354502832c87272ab44478aae86932ab428b8193131e2aac69a84df0a2a0f0c2dd42b59ac2311c1988ce5032e02d4668821312fe07244ce8e53155a316c0f289d71bea0ecc3ca80a11c8e11dc10d41fd9506209c41083930f821ecc15a41b590c60b4c22881b5069107ee72d84a90d5a1ed20f2caa50d5e3394551875d18b633446b08c471a3e074204bc097154501ce729807280a707940f181e715661a6452181fb03fa228c42b87f4807b140c0ac8aa300a600f203dcc47052e1d6c03d44018cd206ca1fbce53072e1a1a1e1cce515461d7418543478aca07ec1cc42f39566032402282c6858b0d1c5124087950622841be87270e52021a10dc86306920b4c1b78ecd04350a3672382c484373b5c10d82f3083610840608ee505190d1e5c08a2a81cb1a741a380e4858b396c43187b505890d2643182c585a626ac16242c79566101c4964205988e0b1c1a483c2835734dc623829718b61d6c01b81aa8407080c10283988057140c01587dd08b2280a1f6c71d0b650bc649482f08793073c3404029805225fc6b083e713ae0f2466743e18592140c24643c98d5e0f22111c0e10f22088a095c26b02550e6e5588401073509ce0668456849309cc3d4824887a7205424142c7878614bc1638cd107ed03a6555879114ce03a436a43c99a3e0f221cdc95f0b110d266398c71105e1ac447c42238dd2214411141ab9a7e06aa0e0c6550ca61a020dac36f1d9901060e080410369)) (q (ReplayFast.packedGroup 6 0x21645308a591c02244c4d78e7d0a263b94766806300ca3c2403a8cd1035637cc704806f1c7a220c17886b308ca23a447688dd07020f1443884a280eb24943f488350d9e279c220874d13e603cc077879e80c73b3455685171ac2311c198800d00ba22a40228c5b15461d7407581dd124a290c30680611bd60eb44ce837f063e1e7442c8e01122626bc73e86270a263b940318cd100ca06ac78484711be638240378e3d05e23be44a088dd0b1901be4478aac80cb2ab4006805d1152011430681df05ca2aac26a87130791018e36789e709661d32030c2e5155615ac0ef826b0272140c0ac89ff01da08dc48b87b10eaa1f7403c82d70386060c0c08095057a02bc440831880bb2ac4556888f155d01260648aaf05ca103c13681c50db205b416c40478192102c10a809f0091011653487910589010613581590f6206141284019813e2aac1358044801b2acc0208019155200342718aa3156a2ab42058aaf05920b9402387990e42211c1ab81fc808f2aac1368097008d0036559805d155a35840ed8aaf001a2ab44478e3d0a2e3804623833100820e8c05a800b154a14bc6678019156a0dbc5548ecf1e12394c772875b12fe37ac0e4835b133a178c48983911252044420a80cb1cb6391c07887750325017600c8ab500ba2aac557819280bb2ab400c8ab5013e018c5548a4300821e4402e8a830e42209c271894f1546195c32c87b3137e1dc41fd88c903120184557405d80322aa43c88aad156a13840318a430c4e017420580c9155e0b2417284d9133616c427482a9065210b408e841f0a3226441e08419064d018616484d9034101766b0801915521454020800d156a0dbc7678f091ca63b945568c4706622a8c62d875d01d602d40058aaf1c02223c71e805d001a2ab4557888f1c7a0b9428b8e011cfa311c1988c5b15461d7407580b50016358400c8aa90f22018c52186271e12394c77288351bd60d6c2f183911a3e201c18e81150e6a2674195891305520b7432a895680bb334403d81c9133a0adc14883911a3e01fc475805d022210540658e5b1c8e0ecc2dd8375032634d202cc5e70cb900665598018809f1dac3b783ba80332ab400c81da808f102c555808d04da2344027401980822a8c00c84e31551011603082c280332abc02c8d6115461d7462d800d00c601047728aad188e0cc428b8e0101122aa403186271c02101c55682e50592145c02c8aab0aca34dc6b08aa30eba316c0068f091ca63b9462383310a06064c09c80eb008e0c9400c819900ea3b3468f83e11a520eb40ee8343135a34fc4ce85e311d61e542398e7d111e38f402e8111008a019434e8cd100de0dd412b825d0b7626842158df50e5e0ab2044cccf07461d6c01b83ad03ba00744ce85e30f2a11cc5548e010f2a2a943888f091ca62ab42ba88350bd637ac0788463021a37cc04e80a11cfa223c4e581b480df05641358aad0e9609340f1865504b20f7c3dd845d007201ba02cc059155101962038aad05ca0b240068f0900c601047298ee505820c9400c804d00c901ce17280a480cb01cc0224059955e1e440318627147e2ab444782e507562a9404480591d9a119c154877b11ae1a444a987d30b3501666b08c4706620104031800d05922ab4172840700b20eac6688297016a2a9403d81c9133a316c3ad80891a3e08143c88deb1be60e244478e3d0016177c1bf8391013a0ccc51f8a7f14fa39f47848ee500ca15940208063001a0b2455682e5080e016430d8e7d154621447848e531dca22143b887c107be0e6410185f707ca0fbc04781f70636148c0de869d0d4602cc12b828f03b20112032c6910fa607e441886eb1ca6391c0508065059d0296233809f00b60eba044caad00c600344478e3d0f2201046f58c4706620eac6688297016a002c552807b0392177c6b0899d06fe0e443ad85170a2a189c73e8c5b147e3c247298ee51a6a1dd46f9809d0712347c31e80fd0b76137c4c78e470142396c0da87b51cce39a4356861d12161f641ac8ecd02b2138409740659cb606d441b845480b720a40b28161019a0b1a02cc61b0f222a8c1828851124a28fc306815b119212e402d87710f820e640f085f7011e221c29186a10a36276c2b889f306a10116373846e801b2acc5578aad05da0164064840b001a2aa402c84f5155a0bb416484690512018c06482a904be102c032862714861e442c4841f13220c9c383843f0bf5003655588f7011a09b432488d108f6011400683c7060e080202ccaa91566016455a8aaf01122ab202cc059155d01de3b782fb0d9e290c31380c70d6a1a4453e8a7f03d2054c268405995460194031804100ee2aac02c8a43124a029427180771556159455682e70592290c31381671566101c045843f087a073c48882a90ef60ebc0bf88d702962054438879b03a613bc0fc84a30cc219da052caa5106a1b3c4f3871105f618fc2318295073e1d1c3b2817d0ed61dbc3cd84b1021e1a443068153121a243c0af8ac280ef0c143c88aad05ce290c492861b15660224052843f039e0aa43bd8077058d02960458aa5106a1b3c4f3826913a20522045c2e70b6901de46b817f10e211b2039c5eb01c90196556888f155d018e5578ab1111e2ab200ecd371a7e2aac13f88eb155200742cc821e80c31a5c17f404180820014554404195522ab40ed8aaf1ac2) (q (ReplayFast.packedGroup 6 0x174403240299566003467283db155a2abc28b8925156228fc55183050006008c71e8c4706621d7462d80eb016a002c77280a3008e144c4418d611cfa2aa4073870f0a2a1e443138a7f14fa37ac1ad80b30caa033c05c8aa519a207943578159006e00a468f8075133a08c419981cb08ca05f470089a7004e25cc2e1853105a21ed416989ab0c0a03141388843018220540cd82511a6a07bc19b81ff05b60acc11f80871d9a2434049809504c2019c13c829c818b00345518aad0006028c3c8863914d2140c27d832281672ab455782e50165030632a800306f6074c2d381250bca1cac33240b9906a018c06240b3871e000a058c2750aa6103418d40af85ca094c47d40ad80062ab432a8ab305ca0e3a051c35f0145029643989050789028e28184070592156427888cf0143140c17286ff113605da04fc20b03a237d4120409d81ae088a04cc50104de03b204bc331032d0256781836c81273c0c1ea40899e020f52043ced91dd502066fa838880ff3c24060407d8722044201bc037039101ee4bf81c8805700ac559405b80b62aca03bc5fb156501d638d8aa880bf0e74559402f83c6264a004c9150011003e007802e8023004402f403f93ca06a201ecaa50c8620d408b40259486000c0118aad150618dc02388270fc200945598ab5127200fc270889f1116089c01e4065956229444a8405d83e207bc024c163047e1eaa023c023124a28fc54187e0807f209c3d983fc805b2acc26c830d116d003600184391559000e554802d0006209c3cc800d155a010c5418ab5008e138c02a8049156222a402e8627148626f44d98aab0d4e1ecc01f87990f662ac44548aab14861a9c55a89bd0c4e01542718aaf15622ab41ec806510fe0cfc15e849d05560b8201fcaa509c2227c1138aaf156609b455683d9081e04c41fc803f0ced0196559826d155a0f64207813107f200fc4194049955a0034001805500ca00b2023c00d0006010c55a8a83005a2ab40248047001a000c02a802d00ca2ab2023cab100ba2aac0238ab280cb105c559404980062a0c01688270f320034329837d00ca2a94049868900ea2acc001802d001a021c5558049155901d655888a90b4e179c4df4065801a000c0438aab005a06c4557402d80062a8c27180751c7a311c551875d18b603ac1988065075a02d40058d371a3e34a469f83c305320adc001800d156237ac1bf83911566290c6728aad00862a0c55a8ecf06de01540168f0900ee000c03a8ab3155a00340218ab515462ac4454837d137e05fc032801880ef2a94667828b155e38040788795010101d6556888f155d01960018aa3010e0032031c7910fde1ada030c4d5087a0572001c003155d010617582ef141d00ae04f83a4803b2ac4313824708d60c0a001c0651556000c55a8192800700ac5548aa300c2019402080030ca22aac006801d00c50186554804100ca2a8c0018ab315561954556826b02121bb412781df00c21a5a037c18b031a0c3a031caa513ce22a451f88830caa189c41a86cf014609542ba85770cfe198c46b87e710e21e6c090406183a6037a020caad111e2ac2018c829076200c2001c00300572acc55682e50075000e032800303262aaa00ec88f1559000e551800300820034037802b170a2aa4552871113ce28fc03188350d9e24ec50c8061073e04fc2bb879b0b021fe403b4003800601945568ab302120062001caa91d9a000c4478aac800738f403d8f091cfa003403785131ac20194623833118b62a8c3ae80eb075a267403a8cd1006e01043ad801d1bd637cc1c481dd046202b419985f1109a34dc5558ee50a0609ac09c81590276347c22580f11c8e14c41b288630952000c43a89e30b8501ee0328aad15662aac0b3808b087e10f403cc109141d01d6554806f155a019455580751566189c41a80a313261384172815902121d2c2bf8a0f03160a7c03e83ca80eb2aa403a8065154600340158b8500de22a451f89e7155a2acc1728aab0c4e20d436780a312ae1d2c241818b031a08f447a804480eb223c556406193ce28fc1be88350d9e28644ab839f086a190c32e817d0bce1a32020c0651556064c020806f15522a944f38a3f0c4e018c41a86cf073e1e6c3de404180ca34dc551875d188e316c0758ce507b609dc69f8aab04d61b64281800d00de144c6b08331075a26740ee8e7d15663b9455681590d5e2aa468f83e7142208c40308f090082223c55640419c7a0e446f58df3066617c403a84c903be010203accd103ca0ba4723853110c60b4c00185c31372006443a8ecd09520d92030c26b0db2022c030843d013101be556888f1561019600680650dfa2aa2032caad111e2ac2030c4d5039e08a2015cab300562aa202eca430f220a4a015c02b155d0116500858c8057017400686fd00562ad4555819280572abc02e8061001a22a4306879d155a0b943138aa5001a22a441a80a30d9e1fa4521831f0c1a21644f38a6114b2018c3a6879b0e9e21c425081f300561c4425784630aee0b7c1b8890d068100ae0228aab124a15ac552826b0272140c4ff8917005605d4249844d0ae9018e552883501610186557800d00ba22a40228aab0c1a077c48c800d00ba22a40228aab03262ab428b8d61188e0cc4006805d1152011462d8aa30eba03ac0ee8925148618340308deb075a26741bf831f0f3a) (ReplayFast.packedGroup 6 0x24e5528035155a202451b8085065d01b655a800314861d444f28989125e037436f890d117e044c0498a570bb5011e4848901012500a65578aad15660b945588ab50c4e000c1f684a300ca1954154401d800600245588a43003a35846238cd1052e0cc40ee83ad133a2ad46f5837f08423b3473e8ab315562a943ae8e3d155a02941ae8b3306c220a40238283005200746b08c4719a20a5c19881dd075a267455a8deb06fe000c00483ed08423b3473e8aa51562290c3ae8e3d155a17d42fb810d02d22abc70088710a2e0f6448983c5035624a416f86bb004e394c4b9884d0d0e396c43187b5016500a65578e010a2e0b941ec89130ba206ac49480cf0efa1aec34b89730f7202bc729807d1cb62134065886302de01fc14e80bb011204f43da856501320b2409b80291cce18744d0838b09ca0974036820c816705bc09e807f01120d32058c92f14fe297c51740af91060e54082827108b5011e00183ed1562189c032804702d203240bf8a0a814b007455a8aad0a4a011c141802b155d011e00183ed1562290c4fb8627089e01940a589a903c205a423285f70bca03bc33b817d02060dcc41c883110aa2784293401d956a2acc5558ab10012290c001892f131a0df4327879d14fe29f42568691011e295c00e86df0ea226244f086f90126243402386f3155e28da049cab50ee6044c2c140479562189c2278677120220c43c2401d9562290c3ce864f095a023c2a5837d1566061c55a8aab154a00741ae8b331052024c05285f502fa2abc0238a36814b002455a864f0f3a152c0018ab114861a4452b8567095a023c497898d14fa29fc55980d307da2aac5568aaf05ca02942e880cf0efa1a5c3cb401d9556007455740a59562189c001844f029611940be89a90cee03fc080881510620c241d78ac3019e054434b88b5042d024e3138aad04da2464064868314161b0436883a0803b2ac4327879d095a023c5598a430c4e2ab4015887f0d510026004801d1562008c0018ab301260d7c55580ad01d217fc559835f000602dc5588aad001a05f40528169155e21bc01583f911ad02b65598aad0caa10442038aae814b2ab402c828300562aba00ec01d00462ac2051cab10c4e000c55a891b038e1b945588ab514a2246c0be81c710e61e1447e8484812b05640ca401d801200740748002803b2ab4559835f003a19541aa8410803b0024559835f155a10e45528aab1562189c55782e5080e00ac19683f9019a033c00e85ff10a2000c37489f71562189c528861b00ca07840b480870bee040a00ecab5086e0b8c0ab8161003a1194521814a81272aac5338596811702241b7402b80562aca043c69d0bea0a8c07f8766809b2ac400682df106a1c4400189f70c4e11940be85a70c6216042d185e707021fe448a867d06e208643db86c30f5a0f1431a83cf02d2050c4ec40419562189c441844f12aa119446a88df01f100ae1728402804b13840f3874b02b207ac0c589430082226200ec407155a0b94270835f071e0f7c3be83f9023a0642004c02b009a00945568ab115662abc1728a430046002441a87110c4e0d7c1c7840707be0fe443f801d054223bc479867c809b00ac552802580122abc5588ab3080e2ab4172835f1486008c001892f03ce189c1c783df019a033c23383f910fe183c0248ab5054223bc4798161004a1e144c1824480572ab4015865515660d7c2088407155d00ae558862700062ab40118a43009a287c559835f005620d40068aaf05920b942038367071e0f7c06783f9017a183c41982b90a862062015cab3155a2abc1728407005501365588003125e27dc19e80870882224c55a8aaf0f022acc17c88351562290c011862706be2abc2ad81e7155a0e3c02683df05b609941fc8137042220cc0a580a708c9021e5578087155e2acc3c0802a810f2ab41728ab280570d7c2ad86ff05920d9c0158aa51562290c01181e70c4e2ab41c783df019e0fe443f860f0a3201241de8809026e058408c82cd0f721eec44084db0069019e02c816880571404015404d95660d7c2ad8aaf05920b9420386ff013200a41ef80c3076a21fa01bc1ad01d609fc6b08004805709bc2aa4029955e13b41a1833a804b29045618785107206a2006c83512ad000e5568aaf00062acc172838f155e00340018ab315560334067860f0a8900562708cce801b2ab40068aaf111d00365598003001a2a8c0148aa91562189c5218ab50852008c5568aaf05ca028c0738015154a018c41a8025006e2ac40018aad11e221fc0a2802a806f02e40be86550bd60cac44a836b0a6e0da43d48170804b00345518aaf00522aa45568003156a10a40518a690c72140c3c884fb06450056556800300522ad421480a3001a2a8c55480b105ca2ac4313879100460094084815909c2005416d830d112a173c14f8519066e1694125825d0656117c01c849909360c52014cab1000600a421d8aad155e022c1d58aa480532acc5568aaf05ca000c0148443088a1df41c7402995660034551802910a22abc5588a3f0006008c55682e515521e44313861b009a18e4534888301ce00dc033404d95622aa43c88003155a2abc0068aa30052214451f80230ab20b24056835f080e01d437f8399008e023c2328523009a02ba033c66b02fa1b743f54047814a2ac201bc5f501b60d4c32a84a30706)))) (q (q (ReplayFast.packedGroup 6 0x189c556843906be2a8c0148ab51486008c55782e5080e00ac1c787c107f20334067800d007e052c17186c9002e00d2014cab306be00445588aad155e0b94203802b0f820fe402c8028805f189c229402995620044313802300ca114a008caab15662ab45528011005e2abc2818028805f2ad45578109002500a65528aab15662ab40018421155e37ac08480291d9a004a014ce531c7a3584623800719ca025c19881dd075a267455286af19a2084c13f8231066601f4555826b02b2284c73e8ab3155a213455782e5036600ec3e881e50d0e072c014401180220a0c5598aad06be00ac55740119562008c5528aab02b209ac19c8aad1566033c066802f154a2aac0cd88151562189c0ac826b0672195407d8aad08722a8c5598a510502052c01f86cd006a0bac008402f956a07ac1718aae800f2ac40178a430006001c5518aad1566032402688a30b6101360038aa31566032455685b1156200bc521800715662a8c0648aab155a14941ae8361009a077c11a404d809a1a42027c3f900b101365598aa3155a159c0648aab04da0884046804d03c61b041798aae809b2aac1368209034a2562017c007154610e4556401d83de07c417140098192290c3bd88a3155613cc50540079562000c556801d06422abc00388af110a1dc455984a3080e0b9450b8058800f000c00e8007156203a436480e301b22abc41a8a430c4e2ab40048283006d00265588009003a20d400386c9000603a44fb8711005e290c05889ed033e03645578321125e189c556832b11ae146401c85e702d2050c55984b50b5602441728313068a0b5c5568003064220d455886270656179c0b48ab305ca000401c8a430b12101c1df8085009a1954056886106c20d8a026c8351562189c33b86a10d3e0e6c51b403795660b941a7802b06ba00d613580cf0efa1a5c099877f090500be521861e800f2abc00e8009155a001c1418ab305ca00bc442840707bd00be5588009148600740018aaf000e00d470088a3155a2acc17282830a2e37ac3ae8e3d1ac2311c19883d918b603ac1d681dd133a178c4898929005e1954154402f956238f4006810d004e2ac400680031486228c55580b1000e243c48688350e2224bc31380370bee10942f385a70de21a6c23283d1057201345598283155a0b941a780cd005d01363558a5708f2240c0d38a2913621eb43a340379562001c5598283155a0b941a780cd001a04341ec8c5b1486000c1908e0111462aac73e85171bd614bc497875d1c7a311c0b48047009a038443783c511e2394c343886305a60f8c767806d0f6a396c4b986bb006e333c017404d9562000c4978a43064205a4023800d021a001c1418aad07b2316c38888351c02228c55580b11cfa243c48685171bd614bc3ae8e3d188e11940268ab10b4e2acc556802b05ca0d3c067825906ba1a5c39d873500b61d3446d404d999e013401b8e530d761a1c4b988631cb60b4c3da806d1d9e279c367874f052a1dac1c3404793fa2ad201ac00300122ac452188a315562ab4557801d000e2acc17282830c9e1e74256869100560aa4047856706ba033c3be86970f2d001e0018321106a1c445588a43125e189c19585eb0bce1dc4058814b11ae162401f817d094623fc4838143096a16ac0278ac300a2001a00ecab10012290c001892f13ee189c5568aa5003a1ba44518851067a0c1404e88af110a2acc0f08aaf05ca101c015877b0f820fe40438035008e1684233404794ce24bc0a3811b029e053201ac1e110a2000c3748aa513ee189c55a81c708da10744d885f703da06bc04a403192ee1f4434e81230321007600e8ab315562a940188aaf155a0b94154846680632a945558ab3003a2ab40188aaf05ca1dec2334031954a2ac43138a43155600c455980030dbe007449789f7155a1624557803514ca23644c08073025205041e94035880e2ab41728ab10c4e290c2c4851901b2067c55284e1101206745588035077e05ac0428a368063011c32a8aa5155a2acc5558aaf05ca101c27987c106c200c2014c863076e05bc72d807f0f6a0a7409e8028808f2a940238aad003a2acc5558aaf05ca1dec2334047803a2acc5558aa5155a011c1418aaf05ca0d3c233406d827a0d2c03f829d011602ea023caad1562189c521803f102a2a9400e8ab315562abc039402f955a119c0178763055100fe0a5894a8053022405d401d9ac2311c6688297066207741d6899d00122ac40018ab5003a37ac1bf88a91ca622142108ecd1cfa2a94521892f0eba38f4556852503560ccc03e884d0052037445c8e690d0e218c0b7807f053a02ec044813d0f6a396c5578deb155a145c4b98e010d7500a600e8885155a00a4141802b155d00a60048ab100062ad41f6801d0ee2194445888af148624bc3138029107200fa014c02914fe297c516881d01de26a433987af01a900a6558801d00122abc55685171d9a39f44548e531c7a35846238cd1052e0cc40ee83ad133a000c55a83ed0ee237ac1bf875d154a221429281ab066601f442684210c4e00a4343886302de01fc14e80bb011204f43da8e5b12e6380435d40298bee194408687790d3a04042f28586803b2ac40018009125e290c0588029003a1b7c55a89890ea22794313806d089e011c06e82b1083a067c5598aab13ee2ab455782e5080e024c53288d91301) (ReplayFast.packedGroup 6 0x2aac5528109001d006e5568001155e0b9c2f5895708c20caa00ac00105fa2ab2009caad000213345548ab10c4e0b9c038843308621df4154868103be0732007c40700022ab447282ed0592018421f86f4801b000455684391546003c55780a9111e005443e8ab107f21954321800d1551003e0008ab3155a2a9455788e510fa04241394001955200040098a830006003c3cc892f14ca2acc55687d715620fa40218ab509ce2834157838500aa07541c683dc8033179449a40119562005c5bb8ab1156a2944001891b0602189c413853b01f60f341eb801108ca1a840e3862d022620343c2401780062ad448d83011562189c413853b01f60f341eb844f0d42071c4798784802b2acc1af802a80270004556805f155d00465588a510375003e0008004801b000c006800e80030004556888f155d003e55a8a51057100263f787f30fda1fc40514007955a2acc172835f071e01a40154001955e002400b8ab3001e2ac44548a43000624bc5328aad155e0b9400488350c4e2aac0038aa30096032420788b7065203d42e888f300220fc405889c503be21ec12480011386179c02c867101e616ac1fa401183ce0cd2003c003125e2ac40078013000e2acc0048aaf1556004400a8ccf0eba22a455682e51ac200bc01d8ecf1cfa2ac42898e3d188e339404b833103ba0eb44ce8deb06fe34dc5558c5b023e0ccc013884d155a145c70086bb12e614c4431806d0f6a170c4d3820f1a3e0f0a009c009155e004455581e704d62ac45218aad15660b9441a862700260e3c2ae80a7019a033c108813305c500561be826b0006299455682e502b2219400a83f103be1d5412781850caa06e4099807900020a944e1804f00dd00560ac8aad03d600941d4807907f21954000806680232ac4001892f0051002e55a8a510006246c41a80d10572193c00640099562003c0038cd1154a358400886fd155a2abc28b8ab300060424172800903ca39f400c8ab10a2638f46728c470426025c19880b50d5e01ec005899d056e1bf413f8231010224a401380031d9a21346f581cb12e614c443180150f6a269c2e14011955e2a94556801d15462ac40078aa5155e000c49780110e1e29fc5598ab11152290c0018aad02120b94313843906be101c1c7802b0f8203341fc887f054223bc479801b156a1e143a8804080232acc0078007154a2abc0ac8aab04d6251c19c819b10ba08dc551865504ba205455581e704d62acc5588a4300062ab4172862706be09ec009802b01060fe414d8011062d007655982e502b20fac0f7802c80370b8c00e80aa802310742708750801f003c0088aaf002f2ab455982e5000602dc41a8ab10c4e290c031803b1546004c45188af110a1dc4251804f0055004e5598407155a0b94558835f004600ac3e083f9007d004600785151ca639f45598c470662001c6728097016a2ac43138e3d1ac2000c5568aa519a21abc0ac821300f626740088d3512ce23ac009892f14860cf453f8a7d114622142928aa318b607943ae80e901022abc28b82e5080e00ac3bd89290f820fe4150801700361a1c00f886312e611dc73e8aa50d5e311c6728097066202d4668821300f6002c6b0899d056e259c4758231156607940408aad0a2e24a403e84bf07de101c001806d1d9e108412d807f053a02ec04482bb0a0606dc01081590c3a068c13384c08043171468f85c11bd60a1a00bce3d000e2a943578c4719ca025c19880b519a2084c03d800b1ac2267415b896711d608c4040892900fa2ac4001892f0c4e2ad4766884d002e35846238aa50d5e334468f809e802f25cc72d80cb10c600543da8e6908ea041c45c8785002d007e6b08c4719ca2a943578cd11a3e027a00dcaad09c200c400d861c802f108c0104015956a3b3421080b280272acc5578aad05ca0e3c0668aa506be00ac1fc8ab10c4e008c4e08109080e0d7c0ac85590592012402e860f026a015c05084968023001c5528159001e2acc558862700062ab4135892f155e0b94203810900a6094440a825d0022290c19e8791114629fc28e859d024e22143f687f300561f041fc80fb0146004a008c40704d605641af855d067209ec06681bf0372081c099822e801f000c4978aad15662ac40088aaf05ca101c007888500561f041fc805910ca1dc2007cab1000e2aac1358aad001e004400b80291ca638f46b08c4719ca025c19881dd075a26746f5837f0eba34dc5598aaf05ca00ec62d811f066601f473e802f1d9e213400a8283055200ac32a80cd019e0d7400687a902c61a5c1288133037206146678d1f006a26b410f8033062100567298e3d1ac2311c0038ce5012e0cc40ee83ad133a00445588aad1556003c6f5837f0eba34dc5598aaf05ca00ec62d811f066601f473e8017005e3b3c42680290a2e290c41a8627065614640a580390bd6380400f86bb01ee25cc72d80cb10c601b43da87cd12ee17041a289a70626005408540359ca633941e185bb03960edc72d80cb10c601b43da87cd0d5a0ee404d85c0805f2ab455982e51562290c41a8aab001e189c00186cf005e0a0c1548655001a00dc07180e107c500be41a8ab10c4e0cac03285e7005d00a6521883500062ad44f6863f008e1194017865113d1003e5598aa3001e00a40f1807680532acc551800f07d605b403b4017802220d45558ab31562)) (q (ReplayFast.packedGroup 4 0x1e5548aa3000e000455784fd155a0b9c0028ab11152290c0018a6502e6189c55986fd0d22104c3eb892f1556077c3aa89b5139a1a040e08815019e03342968ab5005217b43a882cb154a270c26a80190019001e554800102e62ab45578243156a2acc55182ed1562001c0058ab1000a22ac45688a7000600040b98aad04862ad448d8a5103ce0704007800103ce07040b98aad04860bb40048004801f2a9401e88bd04f9002e55583ab154a239422384490efa0e3a003caa9000205cc5568aaf04862ad45598aa305da2ac4008800102e62ab41218ab31562189c0078aa5106a002c34d800680232aac1d58aa511ca111c224877d071d003e00081e7038205cc556824305da00144728109088e11245228a0f0efa225400b400d95620014232800c8013239408484470892283c3be8008801b18ac16f8044801322540084005955e0014556800105ce00ea002caa915462ab40008aaf05ce00340018ab3080e13f44478173156224bc5218627000a299c3c88305067a28a444288af0ef60f7c3e080cf019a0fe429682d5156a2a9403a84d5139e29fc4da857d0bda1dc44d480390bca00240c7400595522abc5568005111e2ac43138a4300022acc00182e702e624bc5518aab001e20d400d802900d6004c00a84330fe9003e5598aad155e) (q (ReplayFast.packedGroup 1 0x1c945564001955e00044478aac80032aa40038009156200045568ab30192000c0bd817904c5000e0028003125e199c1f8400995662ab400082ed0472) (ReplayFast.packedGroup 0 0x45578ab3017e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004005000000000002000000004000080008000000810800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004005000000000002000000004000080008000000810800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004005000000000002000000004000080008000000810800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 59, 87, 103, 122, 157, 204, 206, 218, 235, 243] 0x8080004005000000000002000000004000080008000000810800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
