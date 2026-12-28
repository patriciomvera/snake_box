import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2744688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x106605262)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12a824)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcb58f240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x130830)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61cc29833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c678c7)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1368bc)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12581a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba16c2684b)) (.fork (leaf 0x14224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1338b6)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c8a8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xbc5712e0)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x125643484)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x18620c21803)) (.fork (leaf 0x2022043f879) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1e61d439863) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe25bd24e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x110197) (leaf 0x63e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x13e2444788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b414)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x13623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb2362)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf75e725a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc05792f0)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11f88e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfcdf225c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c434831) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44e88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x132834)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeddd4254)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5563234)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee15c1b817)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c678cb)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x117e2826c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x85)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d80a)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19222424809)) (.fork (leaf 0x14622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xff5f73ec)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e61ec39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe3dc024e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e22442)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe15c27847)) (.fork (leaf 0x19e27c4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a844)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd159b244)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x13a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1318b2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xea1cc32855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb155b2b4)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11be3026e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10fe18268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf95eb25a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4d82302)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf03de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021c437851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x19a2744888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x107607262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xecdd2254)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xd219c32829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x121812)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x101dfc260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11762726c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10ce12266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf45e1258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbd5732e4)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x126645274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1322240c809)) (.fork (leaf 0x20220438861) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4888f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x109e0c416)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xee1cc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1d439865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b3364)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2744c895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134838)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5a034)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8623e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3783f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12f82e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x108e0a264)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee5d53a8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xce595242)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x118e2a26c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x87)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d82a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbf57723a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xca58d240)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xffdf83ee)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61ec39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe45c124e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba354668c5)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c2b847)) (.fork (leaf 0x11018f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ae0e41a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf25dd256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd1d9c336)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x105e04262)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeadce252)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb255d2b8)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12c651278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc4581300)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021f43d875) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfbdf025c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c43786d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611421803) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19a2b44688b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21dc39857) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcbd9031e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a233c668cb)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x116e2626c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1942682d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12589a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1a224447889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10c611266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1021e43a859) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf3de0258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbcd722e2)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12222408809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe2dbe24e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c5b8a7)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xba15426845)) (.fork (leaf 0x19e2444788b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x109e0c264)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122814)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x103e00260)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21d439855) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738e3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc32863)) (.fork (leaf 0x16a25449815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf7de825a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc0d7a2f2)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc658523e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf23e2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2744680d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1328b4)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xee5d5254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5d64234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x139842)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21a433829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcdd94242)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x102dfe260)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de3ac678cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3582f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x11d88a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf825e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe3dc037e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11562326a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ae0e264)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13a8c4)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c244)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2444688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d432855) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c63126e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2744a815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619268)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021c437831) (leaf 0x145e84506))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10760740c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4d62234)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x121892)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac668cb)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762744c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb215c2a853)) (.fork (leaf 0x1a228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf4de2258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xbdd742e6)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15222414809)) (.fork (leaf 0x12622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xff5f725e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc5a8b3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e2226a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xea1942a845)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101f7)) (.fork (leaf 0xfe1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12363f272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd0d9a244)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x131832)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1d439855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b62f26e)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12681c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1348b8)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758723e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14620c11803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12f8ae)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12789e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10f18d) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10960b264)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeedd63aa)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1035ff260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6b8d3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13783e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x20238440861)) (.fork (leaf 0x1aa2744a893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d8aa)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21a433865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcad8e240)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13683c)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd9dac248)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x12223c46889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x133836)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c828)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xbbd702de)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643274)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd259d338)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2744688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255c1f7451b820a11cc0bf4417882e257420c45198f920a1228bc4a711f9145614782890505144e47d83e907e2027c21182a28a2323cc082847302e5121614c84848a1b23dc46586a28a170ab433d861f0c31142608284108a0b23f433d850391662292275c2ad0c3e191430c44e98432252c10944e786960d1c151417782ee23ca272c8fd115e22e426644e38dc21b9c48444d98f0226843c244d3916622d418e44cd915223f2263c83b107a0a12262c4b90949125e1da84ae892b175c477448b89a2128a244c7d70fb20a9a243c5db11dd121614982828907128c23ac311061e0a0a238c8f7039624ec0e3446d91f223bc22e83910506094415a446986060bfc141445d91de0e4422dc07f018d1156183830505050dde3d68376889f0b6416f82a2889b36046c8435d86ba2f5a224c35d17a9111e1ae8bd288870d745e8443d86ba2f3a164c2c915d510d61648ae888670b24573442d85922b92215c2c915c50b5616a8adc88530b5456d440d85aa2b62202c2d515ad0ff616a8ad485c70b8c55f43fb85c62af21eec2e315750f661718ab887ab0b8c55b43d380162aba1d8c34f14b90ebe1a78a5a875b0d3c52c43ab869e295a1d4c2d714750b9e1738a2a874b0b9c5144315862a28721a9c31514350b46506835305a227fa1cfc35313f50e764768634871723a431343878fda26a43f8437d8f820dde40d87ea86df16dc3694365861a0a0a1afc2ab0ae21edc2b4435d979600045e6417382e623ca1adc83f10820a121a8c8f9056a015415e4319946628d4172c57b11e902362c6808d11ed0b8e55982ad15690b565688ad3020f041c47942cf958224d456142cd95da2bbc165c13911e50b2656f82b115c107865508a9f14ee24c453c400b80162a3454e400b86b607841a78a5f0686294418c8a4105ce28c416682cb059e0b5417182c90016363c6c689c08017002c4e742c985922772171c2e313cd0b5616a89f4859f0b3c50242cb85962852166c2e5144507861a7834305ae0b9c18a8a7314ea298c52e8a4d149e291451e8a2b143a0d4416882cd13fa27fc4fc89ed03c227aa1a8ca0d06a228221adc34f06860b5c5448a8b14ee29e41aa8a6f14ba293c51d8a33124e28d21aaca7914ee29844968a6286a70d4c4f482a913d50d4e16689ec86a317ac478434f94a60abc52a434385ae0c6451f42d786860d3c16b82d1059a283c5088a0913fa27fc4fc89ed03a627aa1a7c315143d0d0e1738a2c86330c6418a82e514410c661738a2e862b285c0018a1885cf28941558a2685cb0b2c16b8a1285970b3c1658a02859f0b5416789f285ab0b8c16a89e485c70b8c1728d8d1b1626fa172c00b13990b8e16489da85af0b2c1688a0085970b3c16589f0859f0b5416789e285ab0b5416b8d8b1b1226f216bc00b13950b5616489d885a30b2c16689ee85970b3c16589e0859f0b3c1688d891b0e26ea168c00b13910b3e16489d6859b0b2c4ef82cd059e36146c189b6859f002c4e242cd8592274a165c2cb059a361c6c289b8859b002c4e342cb93aa0b2647589d08017239c4e14009801225f400542c7801225ec00542c5801225e400542c3801225dc00542bf801225bc0054007801225440054005800a246400342b1800a245c00342af800a24540034003800a244c00340018002244400142ad8002243c00142ab8002243400142a98002242c00142a791da23a448242a391d6239c481428591d223b4480428391ce23ac47f428191c6002a13fc8d9001509f6449800a84f722440054279911e002a13bc831001509a6393800684cb1c94003424f8e46001a124c7030005091e31f8006848b18f400342438c76001a11fc613000508f62c980068477159c00342398ac6001a100c561000d07e62af800683eb14cc00141f38a62000a0f0c52d0005074e295800283a3001c29480048383001c2928004837f000c2908000837b000c28f80008377000c28e80008373000c28d8000836f000c28c80008367000c28b80008363143400441af8a1200220d6c505001106ae28180088333139c004419789ca00220b8c4e3001105be244800882af121c0044151890a0022097c483001104a61d7800882330eb400441178756002208ac3a90011044e142800482230a0c002410f85020012086c27f0009042e13e8004821309ec00240e584f20012071c24900010386123800081bf091400040dd8486000206bc23f0011030e11e8008818308e400440bf82320012057c1170009028608a8004813f044c002409d8222001204dc10f000902660858004812f0394000409581c60002049c0a10009024604f8004811f027400240858136001203bc099000901d604b800480e70254002407181260012037c091000901b6047800480d701d4000406980e60002033c07100010196037800080c701b4000406180d6000202fc06900010176033800080b7018c002405980c2001202bc05f0009015602e800480a7016c002405180ae0012025c055000900c60298004805f0144002402d80620002015c02f000100a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x257419f451d8fda263c3fa42118422250410a43ed91ea1a644c38696821b23ec086811107d9046e158842501f60604077811a855f147447d40a3855e028a255c4ab11f9128e25188fc8e7312b447e46ab8d5623da353c6a711ed1a5634a88f48d271a4c47a47078d3223d2354c6a911ed1a9635288f68a0f000438342c7858e141a065c0cb11dd174e2e988ee8bab17544774599855e16621cec10707391cde000824a8e6b0fa447d4733855a039a398c2ab00f1031606288ee819f033c477472f818e23ba396c0c911dd033606688ee856b0ad447c4033855200ca0bcc17911e51cae15988f8850f0014143472987e223ea1f3c3e711f51c9e1f688fa87d70fac47d43ef87de23ea0bac17511e509061568618838f071c47b41c5838a23da003c007048107260e488f6857b0af447c42bb857623e215bc2b711f11c9616388e08e4722a447e471980122392388c8a311f91c3e34888f48bfb22ac47e45fb914e23f22fcc8a511f9129625288fc8beb17ec4784569855615a2287c5f511e10f762fe88f0875b17e447842438012143a11fc8fb01e2090c11f838a862b0f741d68aa9155607844788a8d152629f418a870d94c216ec53143ad951a0eb2312c8f50af222cc3128690854b200c2d68386853f0a7c15282828e17136c082834e8e1323bc36c857909291c16479813301fe05ca381c8f301f206040be470185ea139c19346ff87820a0a28dc05b00a2146a37ec0590545196632c8a0a875b0eb454b45278a4e355237dc5271aa50c6618c8a368c47188c52346f990fe21a2378c8f50d661a52376c88110d609ec3c142e1987a0b8461f46e996ea1adc5bb46e3991a1f6c64746e191f20ad408682b68dbb2ec41198bae8db72e0c5c28b7516ee2da44a68b608d471a8c47b42b9857223e2368c10508311b3e47c82bd123a0ae2364c25d06391b1647b84db0112070a360c8f70392070c20c80710b2115662ac88f08d7f0ee447d46bd89ce1aee17a837b06491a7647a88fd114e1a7434a417b82f623ca35cc10111e51ab645888af121115ce2b9856d11de0dfc063468f91f622d412e83e88917122c47e468991f6096421183ec8afb15e42be88ef019e2474065468391f6097425c83e88bbf136c0e1450d91ee162c28645d98c8a192c1424233846623dc37c88f08b8308841084537844208441e9c1a9034e0a0a1d7c58b0be90ea6326864f05090d5647d83bd08a20fa21a7c47f0bb10d0e154853685c7025c071828285af23dc31886b10d4d0b563db87b305090b3e1a48345120d0b263f789ad0fd5002e167868305920b541738acf05c60ebc1d4800b05ae0d0c1a78aaf15620d541e98a6314c22a8454f8a33146a02d42e088ee87a728ec52783d314c62a8452285df11e10f4e52e8a4b14b629c45428a8d15310ea61d48a6b07a6078454043af87a607841d78a851536002c5584683859a2be2167cb0b16121a0c1678afa8d070b9c5658429086a0fee1668af685cf0fec34183ad15360b9c1d78a868d072ab41d68a8d152d0eb61738a8315020d5418ac2d114cd0b9e16883a914d90b461d686830d120b9c18a865905a11a2618c8a388d07188c524465991e2281c2ac8a088caf2ef40038bbe8cab2fdc0028bf88ca730143a68c068ca323c465f882d1981190647d8d2508ca349a293c52711f518fe6b882c71ae50ec66bc80091af50ebe1d48a710762188c1a18a4c87530ebc31f8319075118fe3118a4a863328cc51a8319010623ba31ecbeb04ea2fa20e1c1c311ed18ee28c82850e7a1faa31ac0fb030205ea313c5191145188e521808d1489185e61b8c4b189a30f461f8c3112ca30a230ac2a7055e0a8a309c26d053e092a2fbc001052217da308c79f121117fe3be87870aaa17ac1538797121117ae3ca85ea8bef094c12545f190d226ac43245ed8d2e23d22f5c79b054d16762ce853f0a6d166e2cd859d05090bc617888f88bd323d445986928bcb23d412282430d25178e34788f483ab0bcc17582a2839f23dc0e481c301120a8c0ea81cf120d178604482a286cb0c241b241cb839623da254c4a911f9176e47e88c7106a228a084c33702120cf22ecc2730821175e096845702b9174630282a68b5723e415e835111f60fc41f48111013e0a8a2d1c6d90dba23bc02180c88b2f176447745958206070a2c9c73f0e8a0a122c8c423084a0a8a2c7c0a501520a0a2c6c44f056d15fe25c83bd095d15ee43d88fb04ba0ad21ddc8fb0776218a232c46511f115de077851c8adf23ec21280ef07d915ae47d842501de0fba2b3c11f09d1159613584230837106c49c8414894f0be425345638f9616f43f545198f9614622b0c93702f1157e41c8837050915765938b3c8ab720843fb454f930617fa297c3b50a5d1536479817d127205da161cd39058634ea2a5c9470421152611785248a8f32341a68c8e8a8b0be4254408d811a23c22a1cc6118e9150666582bf199914ce6ad85328a7b25a425545358d5a23da162c2c51ac914ce1628d628a63230445c89088a5f12e4256426184c223ea296c8c10dea2392295c59b0ad1129e25c84a68a530c844ab8322884f34142138d068a4f353c25f8d50858b357c1628d608a471f1c291451f8a3e23ba292c19f041d148e3e2828482fb05f447945218b4220843f7423d847a091c153451f8ba6262c2e8451d87da)) (q (ReplayFast.packedGroup 6 0x186e30d82408a1b232c2c5850d048a1aa2357c6af0d6918c647b86b10c6121ee04185790e5d21e6138841a90ef08d423e82428e2b1c543ea46b58d6a2422439cc85193501ee03d873090df04dc107486990e221d4484485b8e42221c3c348599a5e120469848538f1e1944162875907f614cc21a4851883e241a424c6b3054d16663598598908f08d448348458ae215a2421c41f08de10622c1c6b30b061aa210ac20f127e0852355c6b10d5520ee2c385688f43087c11684e88f3b1e843ce89088f0b13643c245358a6a23da419c4a309aa23da053c0a701560a0a418c6d710321b4a417c4cf09ba1c42318c6310d5509e641f835b07520d0a13bc27704f22422416c19f101109e613c827b10cd1fa625c87e8905305744998162904b096c1a38324903f1b843d3815c9033191c3218284902f0ee41db828287a3210c1e888fc8f0b041426d870b0f0a1e0413a84810821204e15b89550575204636b880f8c921b4a29ac5810d6614d44c986a8901712fc25c85fa901302b43cb44e189aa1384388419183160644273449189221fa2403c2e511dd1ffe47d825d0e6a1ca404f86bc8ff723dc0e4892903951586479856102ed1fa625f85f88dff0efc37f47e78f9a1e9c04085288fcb094439b47e3806e02ac09080328fbf09c439b452f8a5e23f23eec0ef02c11f6e47e84d509461f660d281a305051f5e47c803b0f491f4612a87368f9b06040c284e68f8f03fc39947ab879e0f3414147a982b224f40ad47a78302061415147a591f2097423182b48f3f0f1425c84ae8f3712fc47d846906f61b223cbc22f0442047c10d44bf897e23ea3cac041030a057a3c9c5af0ad11e463a587ea8ebf0e4c47c47558a8e326a067c8ef019e249439646dd8102032a32ccc691905195e6218c588cab30646164653983230ca320c6410ca518fe5bd8b8e8c7b2dec5ca4639969e2d92314cb4f16d50f561ea8b3c859b0b3458c462395fe2c62310c2cd1625186657f8b12887b10f43aa8c7e887b10f436e8c6a887b0fa432c8c5a87d30e9432b8c44874b0e9432a8c2e874b18641d283e9087a2f8230cc63d18350e9630983a50c7e2e9a309c6110c462e42308c42b0c422df2215c3fd0c322d9a1fec3fd0c262d421fec3d50c222cfa1eac3d508562ca21eac2cd07fa2c52166c3d5059a2c0203cc2ab014a01fc0ce80788c2b0bcc3cc87a305d61852295c7c70ada0aac33e85870a5517fe46e88d68bd7237431c452791b618a2168c2d10ebd0d4e1688a9306a617fc55343d585a20f542f58a9485870b0c29347578eae149a3adc2c30eb51e3e3ab875a8f1b340c689478b9a02344a3c4cce119e51dee6708cf08ef332bc22147779916327a3bacc89193d1dce6308c768ee330e4627476f9876313a3b6cc3b18a11dae2168c2486bb2e6c1ae4769973a0d723b3cb73170d1d965b88b868ec72dcc5c4400b80162cd23b0c00b16651d7e54983d485a31d7c1688a688ebf299453f43b19ad20ec221acd67076110a66b48d6c87f7359c6b642e785ce2c721cfc2e71635002e173800b163d0c561cf8b0285cf1d7c1fd843508520c541738acc8ebf0e7c583475d873e2c121d8cd6b07610b166ae82c48a4f3534293475b9a96149a37dcd490df51d666a386fa8587348c16147579a420b0a224cd1f0891194668e8448888f34642234443997a110a219ccbb0865150665c85410ca233122a0c54119a11d5663386dd98ae196662086579856195631e8c16885b2f9c216440d97ca1032202cbe30809194e5ef83e88c7b10f4329865517ba18f45f646558caa2fea329c65318110d765d6835c87b32eac1ec43ab97520eaa320cba5074910f631f843d0c822e8c36e8bb28c83195c5e0463f971a188e5bc862196c618665a6861396761846592842b96220ff61668afc87ab2a941a942cd8bfe0b3421583fd158a2a8c1ea42cd859a2bc22ffca910bd7299453d431993f20c62226c9f706310ec622683b10c7e35da1d8c3b11afd113622685eb0c7e35d22f5c3b11af90b0e1618d370c8234b2161c2c31a8111262248d350c8234aa224c2c31a7d111e2238d330c8234a2223c2c31a79110e22186511991110e2a08cd4886710cc3288cc688671504669442d885a10cc31e8bf488671954601442d8ca63042206c40d085a18f45f9442d8caa3002206c653181d1016202840d0c7a2fc2206c65517fd10163298c0c87d30fa4202863d17dd101632a8bfc87d3194c605435d86ba0fa436e8bba87d3195c5e443d988920f6436e8bb887b3195c5e343ab888e0eac36e8bb68757195c5e243a588860e9436e8bb4874b195c5e1439f873e10cc18a8ac908190e7e1668af486a70d4c216840507b22b1a1a9c2cd15e50c661d5862306320e941a9839f0cb10ace41688f081bb037c47d82ad01ba038c1f484110c42041c30c40c98d5e1acc35a86b10bfe1c5c15385550f0217ac30840c791f223bc02180c9018e0acc49181d48b3b17642c982850aae1672241c8fd099e120a1f8c8fb116a09741f844ad8002184a073c2ad077203b407344a791fa0be425c84a7129612b23a9c4a711f91d46154859c8e9f0aac04580788aef23ec21285768497000412983b704951d1e155807f05f601e239dc2ad026204040734699855614aa296c8c71196233428488f680130024296429b852a0a6c1be4697867a) (ReplayFast.packedGroup 6 0x22dc392489391f60b1c44949ed91f6230448380df08b21ca24f5c35b13d123660cf88d893d322cc33789a493cf13fc4c649e583760a12335c0cd12560312319c3c3078a0a0a06dc8f501b61c3a0ddc1bb036e19ac31949e38ef21dea4f0c389120d277e60a8c1c85e30bbc178890693bb325c4edc977194e15024ecc6f30da5275e3a088210fd525ae3a0898c85e330f41788c3e85df30fc61e82ef11f1259661e8965187d12ae3a483a8894b23f4252896b0955275647888210a1d274e326883910c5274641089cf90061fda0b1c163123e05824cbc7bf050a1d243f543058b4e15b433683048257049c095828292bb257447740db932e178a06ac0df01aa036c2c849cd821e0a8a4e5c8f716be1ba45b48b7e939301442a646358c6a23ca4e3c18502c926363fa898d0fd523761ad87490a0d1046208810b08311efe3df87c305090c163e185890ad109461828251051223724e2c03905691b6e5c286db16be2da24e1c2f909aa15fa10bc2171256083a0d0c19f03421c424e0c26d05ee1f424dfc2830b1e00ca4dec53f068526ee3da88030fd926e63af89628b2b23dc26d8594936f2dd43618b7692a708840ae42b791f20ae44a982b68b1b23e4228858c80ab015402c80c48d931d7c40186c911f10e361c68906900f22cc40349b38ebe1fc24d6c5a919d926ae4a98320935311cc20845bf88e610622dec5bf0b7a0a124d3c25b1249269646588ac92b30cf44ac833a924b0c94492831e9347096c1514807900e097447d480787220c92041c083100d163647c828d0b1926860808410933f22cc387499d91f223ec12e85aa81830304167499381e2057a1f9c0ef084a0fca078c0f111f526466148c49182a19524c7c5b1107519c633881a111ed262e464871080eb1cbc03a872c8ba3180c2e8498989a6261e12e88fa8137056c04d815c930b23e412b82bc930303dc39947e585ee09c43f2497f82260a8a4bec741122d1d1e0458746922b33d43c5878f058a33f468786510eb214cc48a497b872223e24bcca8d03c1258e47c872b12c60aea48cc31b12ce0c7248bc8210b6e1faa42cc8f301f606040bc444d85620a9a12fc25f11f10c5642c8b0f11e62bec0c48315162e2caa210c44d08411d5e22687568ef3245c3bc4447889a111a2a0c9170a811d7642c875c8c830984320440584c21012206c26108191dae130876a873f21641cf431990b20c52166c31910b20b32173c85905cd0e9642c826106320e92215c859063210aa21ec31904c2216421e43e98632216413083e918b1188618c88590c41184e42c83190c25184618c88590c222e3a1eac85906320f520f0c859063207821fec85906320ff45b5478f889a1e3a161c44d05851d6e226875a889311342244651889a19423c4c9190f111dee48c877a8867245c2194443922e32c42214977923233722d4c91919bd16962d285a906b525d6081873292df16c43e587ea92db04c409a828292d304140e4413f842e24bc10c413d827a04fc14146c78db62d245a946c38d8e1b0c153495d819a246c065495b8f761ef4142495785ea139c2944951987a185461f494f91f20b7c01f82ba92930a4414b8282928f23f434088cb0e2124fe34088f6865f0dfc294432d865a0cbc0e1493b9542182c54f493798ca151c45a493591ee136c08281c4926304dc496c22f042d249e18c8859161e0f5216dc2db05ba241a2a8c81b0fed14ee2a8853b0685248e479822f0d4b04140bd46a38cde19dc47b81a1045e086233fc6a5132e1a8a168c6f30cfe0b4248ec3a910c519c633888f48ec30e8417a8336801721643b0800b03122c32005c39f0015246666b83d119b1216647d8ac101e22b0a226c85911e50c6647c844d008e0c6248bccb519660e4a48acd6f0761244e2d885850ad106c620884150362037a488c8ef0152088401b872e921f23f4267852e890312042398866921b04dc09c88648fbb06043ee490b8ebe0dfc28e4905914620941514903919220d44564901890211cc43548ff91e223b62d885b5050918ce142855f0c6613aa2c1c58311ed23ae47e87c111d323f446585fa91cf232c26e83408bab26142ea42e58c0e1824484404985ca15e42944035806a012401948e588e6112a34cc5850d31238e23288fa91c3095446e48df91e6013c479847f020a04d40b942478e1e091c34a48dd84de1cda1c9c39311f11aae01d80328bcb23d447b85e50d55021e2c8841680f7021c03d48db8d6e0d4a057c411083209ac05782a291b31344257486f845e21ba195c32d0656106a46bc2970522214a179c2f30e55233e67c8d0a832b2c840ca8b22919b03ec2128416918705ac41448c188be22fe25e82c6917313ac14248b598da22ae6408c9686a723d434989910d290b462c286a283c30b440f08352915302043d348a7983a30c2333cb210cce2c8a452c11f1139228e040834b0a51062659081891645227615187a7007a20a2449c0df0e51137e26f84d10bf5224620a895b0831223e6748cf8911b0fec21a488389ba133c2fd487f96962d4a122c6a9048a1a8a2f5c271082108fe11f839d0bd618aa43ec48111e5214e0cd819d050521463c0899f0f051ad6110811f0425108667a84270f1633f4687885284c32f641308bda81bf1084428402d910e0414240841101be0a0c016802902e5087e112821f120d))) (q (q (ReplayFast.packedGroup 6 0x14a447d43298f56133c25182fd13ad06d607680bf88c6056a05bc2fd0f6a0c8a018c0a9014a00c440b88fa806302dc32483a70c6a0244478820503f60834104825f11ea015c47b879b06620ca40da84a311e600c405f8415083a21f42398741142d1e6e47b81c3020a23ca05fc113017e0a8a02bc6f30cd22042018c03100ae153233cc09100b227321d3c0b711e202a4052820503f6083412f88f3127e1bcc1d387ab11fa1e6c47a43a7927e1bcc33c88f484870e9c12146798cf22042548c58514f919e63348679065211c249fc8f7020a1fea31ac0b711e2097c26d893f11ee1bcc40888f4816f02dc0f78209152223ea07bc87d0c6903a607b80e90e652a46048834715212a4e47c84630e552a4641487a711e527f647e87b513f924fe26784db127e23f2545c96518512a266ab84dd1ab11b6e5b786da832323f441a8722831b06440c682ce8fd312e447e84bf0fd226d42fd41db8d6e076c47b4a87824a23ca11ec70f047a1a523e3c0ed0f8d2a1659b867116711b1e47b8b6116da1b1a2e2c3ad0b8a0d0a531c8fd14c6128a541c05705452a0612e8633004a0ad22fec4ff0bf929fe4d68cfc94fb1cf43a1828494f723f426a8752938b0e444e24a79807215ea1aac8fb04ba0d5231fc63f0c81163647c82a3007e1632539c8fb04ba29ca03cc08b05f601e253ac223118129ce25c872894e3011c2e94a6f84ba0af219fc33f12520d02536c25d07cd29ae5ba81d716ed29a6077815e94cf0a143df850690a3164c428497992f21c3638688f094432d545b48a208a8b13542a24a658dd630d219bc28301160cda531c973095129862c587d494bf16ec1d08a2693431eac13989a094bb1eac39d43798c9a09020c9c3790325296e459866f1105296647d82a304b6144a518c0591461268e4d184e7054616441434a57987a075461f4a5587562dfc5c9444d987a113461f4a5385ee0a0a528c0a10545293e076894892cf23b44eb4339866e259c19c4a4394861c424edc93713b51a0e47d83b50d05270647d80ef084a0f9a378c6f113812936076873494970c7404283249493040c07343ab941e0eaa320ca0f0c810f6650783d88ed3283c3b4435d941e0d721d2ca0f07490fa650783e8948f232c3378710948b02b43f54a43933217f24e8c5a113a1290615184e704ae0c8a2cac595033623da51fc4db0d87022419d4569810615a433e88f48d671acc36186b10ff51ace15386c30d661fea131c2f704c61cda51ec75f0e8214841c888ee947720d451cc88710d528de228844a946b0cf419d82b304ea1e1a454c22f041d12de192832104ae22a2259c4b3096e2832519c4b7058d21be27e886e946323bc01e80ce934b1f044d24a2f80c601a40e14a2d820a1072515c34100e60cda514c4cf09ba1c8a513c37b05ea0dd21c3c2f505fa0e1a281c8fd0f6a140a512c8fd0f821c42498c59f0db21b4a43fcb830db61ba443f492b8d8623d2437c931125621ba511cc3d0f4630fa510cb81169218e250fc0f10e69027e04f8728943b08ac38749a9820a26a250cc74b14310e6633d867d05090e361cc838c9437118c47c49038cde240a50cc5b50f11285e41a886286ef1d041bb4a1585fa1c42509c4bf09721c8a508c8f3045e04dc2884a0f974208ac5cf42e785ce2c3c58b460f98aa0bf462945a791ea19dc459857901e21b64387435f8b4e0d7a306c60d0c1e0a9a246c4bf091a1c8a22dc8ef0506029c22d45b389a214222d7c5af0b660a12506c1870306241a505c86b132a218a504c8f5116619bc1a9434f869e11fc1398971082527be47c837b04ba0d424f4c03100ae05d2468c3d30c661cca2a5c0ad0442152c109471991a21c624e0c247054d1fae2dc85190fd5266e119822f0d51203e379859f101d25de1d486f3129b167c36947678106121a3a8c3430ecd0e060dc875083270e04483418d831a064c27347898f8220743f547518bb21d423b3c04711f11d8e3b3876316ea2ddc5b68b61129a2d7a3bdc74b10c91de647e85f9133617f22d4c5af0b660d6a11dc23b04720f722a0c7790a81110e2218540880b110c3bd43ab875610121cfc39f165d0b9e1738b308a8316a43c4442d8b5233ba206c541192632a2130c40d04c210b461348e1881a308a375c40d184115062a08976886732b421945bb816227ba2dcc5bb11e108ae47a86eb045623ba12fc5b911e106fe0df883f0b26097c2834833853e0a0c37f89c08f3719dc32486d706dd0bfe459879a853b0a7417f88e0819b1d7c066482d8f5e27a2403c4bf100d143628688f68f2713fc41646798cee23f433c8669106519d633a85710f25281e33b88f4940b0edc13887d08da3134436841bb837e06ea128c3cd04a1263e14983c90fc912b63e1898e889b1e640ea87a308990efe1df82f704aa12b2168c2d111ed23061c788c086130edc18482710bed039607281110825204e40988f88c471d743114a03900616843f846dd8dba23ba4f8c8fb08ca27c233fc67f11ed28063a58749050927fe46385fc93fb22cc2fd49fb919617ea0a8c151120d27e61e483cb050527de33b85f893eb187c38740cd9006033447c49f3995610ca282c8fd10821412019c04f006503364778039019927c620f872891d323f43d788b30cde23a24f5c7af13d527be0598282916f02b406841cb91ee08bc07f81ca8e4b) (ReplayFast.packedGroup 6 0x24ce47e88f50cde17ec3508694911b125447847598442047c2b2889c8df70a0c29bc9490d5514ce29988f511ee00f43ac88fd14b623e429b86fb11de02b4110838300861cb403a88fb08c62a4c2b780590546159447946fb892a23c229bc8f711fa19bc2818505107e14da2f0c775190a2a8a29bc96711e114ce01e88fd11ee23d4459866f07a217e20d8c2c5111900f629984ff0bc223bc056822111e6047c10886b5007a09c429b803703be23ea01ec53309fe178447780ad11e61ad411082110616047c37d8193127224cc267841b11f6077c1c2803d03620e6c51546fb876a23ea2f0c49511e114ce47c85330442010c47d88f3023e20a40b58a0309d114ce47785e111e1111e1618447058a1bec2148533076124ce1fc840111f612e440ac8fb0e5224cc1f547f98ff220543fa438588c212d41c28229058d1f1e08e87c68a6b14d431882a6918713fc2fc88b311f91d6647e88b30eb1077e08f81df11852abe3748b60955b085c27480a907a52aae04589489093010454941d783ae21220d1c11d03452aa6030872e954f23e447780430e822a1c2b882210752026c38e80c70d31089e0c18226951310b467e45d3808e174a4a9c0ad00861ad40b589528e4f047c02182211512085a1f3c72712e60f9a2fbc6330bed178640185e0954b23cc587818908552a5657d88f3161e062454a4991844202fa4b2c63d12ca26422e0c0ad0b8122d662384330c7a22d205fc043017d036606c80d49547326c4f189f3135a1c32515c3f707ea10945154aa1972e0f6254fc8f9008627da4e6c05b13992a7659585f485830b0415a4a9b88c623ea3efc9490fbd19b60938a48866f0d9419b45718ae219b254ccc470c792a5e021895285830b043954a958c321572544c16b02b919b63368912950b15745aa46398aba18e2538c2f509ce099a446c88d148b111c37d8532922b18e431f4157988e18f4636412f825e055c0b045e18b422452133c341067a099c2f043ab97260eaa515c341145625fa50fc8fd0732140a15dc2bb11f1247e136873686c70d8c15a42bb857a247c15d46138c26190250bc47311e51ce62de8376844f089c0ae46938b5e0a142ab83428c3b1a54349822b0e710de630e862f06f1068e0d187c6920722cc4814a0f8ce2204447a45878b0e19d2501c0ad0b72275c47849f791f20e0c15a49a991fa22cc4fb498396ea076c5bb480f8d02203a493c2a90b390cb63948727097e0cb248ac74110421fca426c03b0d5605b40af484983b60a8a194c7ad06512026500881d0fed12563a089d087d30fa424a47598cde23242fd473981e2058234cc78313061e1a260c66d0d31064e10e822d0425045647c8193120e0af408a8374896323f425884c10e7105463ac8532822f0ad415c811702a11e6e40187ad0b4220743f947738f5a2074501470d9512245232bca850e1a249a210ca890841183e30786568cb7183c3b945438c1e150a166c70d059910ae3868a85085510f63078a850e1a283c21e46218e1a1882309c70d150a184a308c70d150a18421eac70d150a0f520f0c70d03c11576542855c87fb2a1438683fc80172a140058b4516b90b1654482c48a672a24299463d8c1e317231aca85168517d65428b408b8b183c62f446591f2119415e43298e820ca22a7c5d10a9e17d22a8c5570ef9120e39483f50e7111961c98a70883b1ac442443e987260ad21d3c0ed0e650e9634a83ed097e287a196c0f10e1d03d607a87328653200c2d6855084ab16b436940f7950a183c38683a50cae2a2c1f440c590a6202205dc4db135102d643e847310c500b647880ad04be00b43af803190421d043f7402d814a02a447d8817040a083407b88fb005a02940548817040a23cc076873a805b02d405680310176029405488f103f608340f7820904be163c47c808311f6205c4798271000223ec410897d0e82158c17e87b507521cdc47a8485118219dc016848511f60ea43a088f50cee228c54987a70f9a12dc1748807097212ec506841d018900b62a688290ab2015c36b88f709b600b44338863112e09e432d870e81ef23f425c84a4818b135c2b240b591f602d410280a911f6029440b80ed0e7623ca05ac2550b1d00c647d803104ba23e2018c3a70b1e000405682050152083405288fb102e120c194803111e207ec0f7820904be20844be87410fde0bf43da87cb063a0ea447a84bf068e12f41a28677016a031437988f711e6041419681c310ee02340c6854d12461564237848107ba073c47185c700aa00bc39540c5840a02a410680a511f6205c1d38483015a23c410481ef03f600c4194858f12fa23d433b80010f960ea43a08931018a00f4273856f08ca114c07b8866816b1d04478882109b628a447b835b0de6155c2e280b50685173e31e83aa883b20d40c8884d10c50e9e15680a5015223ec40b803111e202b4102820d03de097c1d3882112fa1d043f78563148a1f241d48557068601142e780c4874f23f425c84a4865323ec47880ad074e097c056832911e10e9e29482fd12f90cc602181b4865320843a082c881731d0448b40b5808a0312018c03104be02b447882fd13ad00c6056832911fa23c412f80310f6a275a018c031017202d429488fa865300c405c80b5015a02a40528205041a097c478832906620bf44eb433191e20cc43da89d68663)) (q (ReplayFast.packedGroup 6 0xebe37983ae8027133c009443981f6109444843f58c5e186a099c13305050dd61d0837486c716dc018423b8bf626d42fc421396fe0f62070c74101c105663ef828281c323ec0ac83f5042621f4070843904760d8c10384cf0ea50fd610987b511f9084e0ac88f7042623d20acc15911f6118c47c43858dd6122211dc7b30f6e0ea41dd415991f608ec1da887d01c2285c0ac874106c61ee425c848286ef010c1c1872c86c71ef43dd83a90969056650b803d01c20ca440d874111de23e4021861710fa23dc47980e10476285c01e847f08fa0e1419488ef11f2010c47a866911f622cc4d2883f10821ce42de838306c616244f5822102b20ddc4284385865223ec47888ef11f2010c3a083b50ab625f408f82210ebe0e141b1836d02ba1cb439584b107e9185e54f82b50ebe1fd21fac12914190dde2ab88f0847723dc47a861708e623ca0c8c7a70c3905ae47e868111920642070c23b01c21ee43da890f11f5038647c88f711e611cc47a861702d60fd44798473007a0ddc479847311f6118c01e8d170e4e19c4070437791de1dcc478416b91ee23cc23988fb08c600f41bb816b11de1254478461791fa23a43da803c896b227c43144218032005c00d889c8763312c2e242eb8c7e1ba447a423b91ee23d410987b511fa23ec26783b5094d084e21c82eb11d200f20c1c0ad0d6905ae08f895281c325e43a08a950f362e2c479818915f625e43118a9d11ee2d7c18c82e716b22db443f8aa111ea2d245a989cb07562384005876304c211fc6148c350eda0ec460f86170b8a0ddc6a28ca111f6118c47483b510361d04371847d023e088454b8043030605ac3fa8aad04261d7c2dc8c15056a08ec07084210962120c25a82f08f3723bc3cd88f086ef20b41bb883f108223fa307c82913262872297c4fd0f6a23f2124c2490ef90fd647d83b5060212e429783f51029108667288fb183a30c454c884b0eee278c21089ad13e6326c6438c6f0c1e19541d8cb5f101e23da162c2c50761095636c8254926715e4477492d8b0a143a2adc5b70ab5246e64b8432922b238461a4435993210ca1fdc3fb086923764788a9113a923564e583aa8813102420084a290b7078430c4489986a0b5e6258634847723c447b858b11a61c8442d82d70faa08ec24448d1823e24b2455c04307061cba446c6691261213654c81a5144619544db863e901f23d45a486e912290bae21c82ea8a97321c64d44479a16111a175c4ff05d625f447842eb807a13fc1bb854b0b7223bc11088f9008623cc08f84e902d60baa25bc391096d004e009800f1341005600a801311a11dae0d3801314b91da636f880e837b06e40de88dc86f320e4339837884c31da4130435d86ba098232dc7690ed510a61ae876a858b0b1421443fb858a0fea2e2c5c50cb5212e2e28c728c6b1714638439f873e18d2173c2e70c690f665cc83d88beb2cb42fa4845950223e2404c28b14bd18761a9861c892b1ed424a4571938a23e22a2c54511f90e060d98380837f06f40df44ed8766048c22988e489230f4424844c18f6e15c20d1c3c503450e16276838484c715b4260424d849a098a14ec3b705391a762ac82330759190617b8a04871703c41c543a5874a19021f3c3e711f50bae41488fa82b32a4c47c82eb08c601d406387a701de05622c4c58910890bce02082f28c7b048408e82828c231844320462b8e82218a314c6690da517fe0e180710391119623282b88b9f2dfc2e7417182e228822f1c81d0fe1169640d885a86c70dcc1b145a3897212922b7c81b12d515762ae86288a97206c3a089e6874b2d2430843159006168440442c1915610ca140c1611236057a0d5c3150be90696624863c807b23e40d5803d11ea0a0447c81ab007a23d443e88fb035e118c2a58a9f0e9a0e9447c88fb08c606ac2a58a9f11ea00f40d78309061623cc47882c10346029c4a4808b034a01fc39842c1807a23d447c88fb08c6152c02181ab07060b0447b8a9f0ade1d344e888f08adf06bc2b784cf10fa23cc47c8463153e010c1c18373154e088403a856511490e9643188f50b4623dc3c988f2850323f44d488b30cee220c14088f911f6118c477838300860b041e8856f10fa23e423188ef153e0a5c3a6838300861cac0568221024e031c397872d12920d9433c805d14690a0647e88f513520f4447d84630ade19dc45985fb106a20fc44185050af21b642d285a7074a1c3c1238689071609fc31585ff0bc61b4c34e828111a9178e54383a911e61e5442282a3011a1a7c0ed88f7045e24d22d1c8f911f6118c54f82970e9a0e0c02182c10ade21f405688f10cd223e4184830b099e1bcc49888f30b461b4c27f83d30b52298a2d1c8f908c61cac11585a300ea031c02c86990546212c2b2454b91de12544784533949e1e520f3c8fd06b626a20eec9ad084106be1e883b5135106ae01e897d11e1049e1108127066105c65578b7e822f06ac0b88906807b223447782210a6623d401e88fd116623e402188f3023e06bc05683830a9621ec08b88fa835f047c477822111fa141450186a30a0620fc4b388f0822f24bc47c830908c6047c08b88d703ce214c01d85e30d55045e117811f127224bc27981af11f20c2423184db14920864115821d1266070c49f808b12920a0c01d884d022e03c40ee45e382da05720eec1dd0bc5) (q (ReplayFast.packedGroup 6 0x142a1b0c3610ebe14723cccc3115321e6461f40a9930602a21e4c74d052a245a099c8f3020a11cc1e48089026628aa1d7c8f1104e0eba48fc633050611d4367c253123d125e26784968a1303c430f80be88cb1b3c4998464838b23cc138850882fb022c2ef40a98dd226dc47b800314d60a8a008c0a900720042047c8f302f624840be406f80de023c0e249d991e611f408289e88d031a044ec490787a612ba3bdc7c90f9614642ec877a848713d412147498e921d2c50f46fd90ca25bc1ad448b80ea1bf440942c7844a0b1a0d6c6710cee122a0cbc8f5116615e434a40c38186065c0d68906954709ac1a3833a81f71cbc07d82a295230dfc4ab45f985f217e2541c57702ed222644088890d5d239e405826b11cd2a0614a818e94df16dc4784a6d830203bc0b240878766021a28bc8fd09720ed428b4a5192da15222a9c553068526ce1bd89b293ff1f6c4a8479b91e208cc117879b0a1d266641a888710c525c60dc81b3123b20d4443891c880f101c0b9484d918e25c44cc87108f332a64426879918791d1e3a388328ac7131c3a0856293d723ec1da817791f60a8c2c88176911712e447d400991160022415c8f9052a27ba004c82b00111a9647984730d4926c624389a1808e23e24bbc8f905321f5a258c4c30961251625f84b90329099e26a8266850303bc0c08280915723f44ad89a8911b08cc379817b00961b1405747b7803a005c17e84e712b115fe27e857e873f0e7c59082e706322bec4a28b2286cb1edc479415986ca056218ac7ad0629207e340897687ab0ea440f4011802226820b8c3d502e10906343824090a3214447947b193d623ca1bbc37711dd00560078014875f0ebc478453d915623ba251c6f311190e5647e853d0945029647e8723136217e203dc3110352029403d422984520e52342c7cb0d09161e3d885868ed7003c3b541bd8f9206f24d2c8f906f61f5a4b8c9ff11f9236e00d801701e51f6e010801d01e51cc604188b30cde236a0c8c2330de6070a084c10906e20db452888fd09aa12a425f88f9052e0a443ed88f306e623d43d5808b0e621d1c04188ef12e21b640c88669045e177a4b8c11f1151042626d810911f5064647a810512e104261b9837111e629445378109107e23c447c8a5111e60dc41b981910556022c1d488f5045e177c379888d0f2e23ba084c8f3045e04224b8c22f0d2a177c35b81cc83230a5c4a488170f8d042647c88f314a20a5c084808b1292205c3e3410991f20dcc1b6837111e629445378463020a0d9c2ef81cd0d0229b439881090d021cc404188f50d6e1a3c078874712e21c1a084c08300ee23d44d286b7023e04240c84a6d852e252440b87c692e31b64477468f897e1a3c4b88a6c94df047c4544a5194a20a5c47c4a5190a60a4447c41dd91f633940ee450990fa221c26d850892ff136c2b2433f89ce0cfa397c17b0096294211dc23b11f90f8e03b806d0389096e0498073038905de12d8814828b23ec041808101b31644196404d809a05da06ac3e301de0f844928a4b12fd034e06a80d901a616420a1c14502861cba534c37f00fe0c723dbc56102f601343db4a4d906a2932025c17b009605ca52fc5b710420b2252ec591083516f62de8a21927a05d2125c2710495273652589cd064918ee2cf8a210a7e18ea510ca2114fa1f24349417f850625b4027817e94b723e42288a6e949f1f0c2b74a4d910e1d04505484991f20b7c424491389ba232c25146858d0a244a266c671033e133251ac8fd0cde23242664643871e12f412e83248483190c1204a2b8a2205ec02580ae8a2723ec15182590a2505c60b883aa8ab70a8c2c8855a9447020c46d88f4944329f448b4a1d81f205ec05087fa933f267c47a44658d9e11924c2c8f905b220843f7875f1309285e3d3817a940b25f4326864f0a3127ee3da82a493eb1f3425b4969824625a24f5c18101f205ea4e5c8fb08a6271652688fa8ba723e418e82b50106174a3faca4b0b5519fe47b86f30cfd145e28b88fc872b0e543fa433d91de0e4403a4085810a01b419e45678442159a4d5c2830a2a26864b68032863f26ac18f45898eba23cc5878b170b1121fe5a986c716de21fa4c9c06d00e60c7a4c5c81b0e821c843be496b812601dc18f45e38b42178a4b4c4530fb9207e2c9869287fb23bc47c804300ea207a0b8c9790eba2c5c54e8b5507fa05c447a43c984e20f2405d495387220dec2b788ee8a1b23dc379850c8c232d84308419591fa14642fc40f396422c8c479819501e5253647e8681131524e622782b691d320a404d8a828bb723f43e085da919f23f44638a24917f139c4924851830a01342b0484789ce1f34534482d88c623e2407c81708351fd623088be8fbf16dc314451789a2145a2efc8f7020a177a04fc09f0e69090641e82408b7b08cc2de46298de618a202bc5b700ad1ef637986810c5d1eee04584888f73150c3ba47b781f20a8a3d9c22d108d1e6e2c588f68e73087c10d472791fa19dc28146e391fa19dc459823a8c5f1b7c4a6461b91fa1a044fd461785520d6a0c7c1370a02112a079c18f0545005607580f3002917ee67a8427119d16fe33989f4826704ec09945bd820e05ca2c4c1891539156e07d85be8a7714ec142438595420e12258c4cb120d090e2658242891323dc26881050385120e47b84d112d1) (ReplayFast.packedGroup 6 0xa3e17c83d480230a3c008466b925623f2073c11d01cd165e33588ee88cf290c47e438f8b2e23ba0e8c38f08cd00560988014838307040e8474583562c3c1cf896512f22a522c4c58918291a062d4868089bf12fc26f46898d121e9a1aecaa106b916262c48b0f073d16260058b4916ae1d8c32d858910fd0e063a283808b1325e42c4497383c21d724b2cb5916aa1b6a1c0c55707010d3e082834e8d8723dc5af86e90d8524b62318a6c925720d44a64927940221b2215c297124d059e0b3841681cf040407342eb88560baa493c37f05220e5e021845a846f034c47988f7046e04144ec806f0b21032e4778397019518460ea8a928b7b23cc11981070b790bae1758610921f0e4418e825d11f51be643886f891d316dc47848e5868e269a46ec1d50e55234642f8748918323cc117819f026e230245fc2f9117d08e611c877c8e4f23f41ad85028cab0624479455392ca2a6229cc4fd1385069654c81a51516195227dc283007626aa1acc8d314c10d5e1ac83571419112e14a84fb08950dd62f68374884b14e42a9441591fa1c9c4da89fc81fb03f421284148bab214c52482828b2f17542cb48c191e623dc23980708e63007400b837b12ad046604587310399045e18e83230232045a1a0c4e7054609ac1a041d183a224aa446c8fb08c609744e2837b134a11a43fa484d87260dec0184845944205ca41dc74114711fee0498077064514be41f835b1082249a152c5010a5e0a92241c8f3023e120a104c96d115106e60dc81b304111ef6410896e8c4f232433788350376189a3b7c8f3143a23da3b6c71f14cd01c647986d10b66042c0384467844613bc2338a3284931db43b78a8b186903ee47885b7104203ec48b82490f7918664bc86188c03162c41386008fdb1eb44e747c3962e2a723dec8f10b5e24b414247a3859e249239bc2930e6d03ae1dc80ea8dc30a9c3d18a5a815f012c057817a89171cb4370848a8f6f067c4684751876a236236fc72d00ea23a2009c47f00251b5647e84cf076a129a361cb6d1705083610687f10f862802349c8fd05f2243a343c8190f7918ee1c888f88baf12fc35d433f85ea0cfa020c1850082175a2eec5790bb918be27386c3148117b601288fa804f27e401385108b471b6440f84078ada1a12200c401080d151604487b6809b0634026452381121e9a265c7b509950f7647883ad07ba02340c844cb90061fc21b7c6d506dd122626e84d50e45120e07c8181011d00860028021003623bc17a837b04ae290435e88f5010612fc36c82470e1e174407889b10f5103ee47886f311b901c647b81050096120c244807101f50586020818502b9027604e80a102c112a601288fa892f213447e423984721e1a246c6d9103d0ea618283a904a90e5647e84d107290ad647a86770bd908261d4820884bf156443e8172841b1fbc4d787ec82c72074256899680d728340b1404791f209744b9884500d6017c18e4025808e00941da88fd0cee23d2104c8870c55011e0128047016602c440b4205874229c20fdc4dd091907be39787fa808f011c478409b8e822662023c025041a082410281ef013623f41e18973078a163c47788f91266151417c825d118223dc25486f30986132c07188f50db223cc0d6831f064a020c1c983890a3e2834023882881c71924317409b83f60824012802d11de038c1dc825f03de23e415a874d005626ec04d81ad11e50ad60f78209004a07ec01688ef01c623e44998a3d0fae23cc0d6809b102d038e1e887690c9223dc47984db020a28bc40b80270e8202d40b9402b81c600ac14141ad88c6168a07fc7411075026e035805f147a14a2012c8f1092e23e4012802b0e9a07ec12f8373104225bc52f89170fde0bf43e4875f056a026c41d8293090a06b42c7805f103223bc364863b0f7a23cc47a81b7107a1a1c47b8a1301fe137451741ad91f2118c12e8025041207bc242805f0646168c479409b91f200941b9874d092e297c12e882104be1fbc3af89170f920bf44b7820d041208140fd81ef005a23bc04d89170f92097c410896f10321b7c340863b11ee1a1c26d86d311e6041444688410169026e2318a05013623cc34384630fba210405a81ad030a148a0d6c25d09ce23d419286d90c5212fc51489828137146434985570ea217342e489871052026c395868101e2273447b88f5097e06b241dca051331168e3ee87cd0a46139a0d6c1ad0e1d148e0208828856b082410282b4892f0834102849711f913162d188fc894b23cc0c28829005e153224bc2f909890f5625c849681d703ac4c04025804a23c21d3c45111c90ad61d3810111e500961068205004a23f425c84a4814b21041ad85231075018e25f84b90149009647981fb040a00b401288f904ba02c405989f502b100964be87c90f960bf447c8a3d140a09744778463056a009402383d5055a092c141806311ea128c2ef88f294d723e41c880430f4928ae0c68364943f12e417c84d5095d0fa64d883e893eb03b439d49e984ba1aea412c2f51049271e2278a5a895b15b425645bf8b7e23d24dbc041138d261e29f804702b50dbe377836e930723dc08286c092671d0452f40f581d603d23a5c74b0685248625c89048f771eec47b484991f20974424450b93ea0572112c2250435131e25f8987123103fe08380ff05060aac40c8285098e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ce2e586e90425179e47c823d1092139a2eec5ad0b7a16fc40d8a4f132e155c47845cb950a0c5a2dfc6730c9a09522dec06d0cee23f4338866905f223dc28b88fa8b570c0425c88d88aff292c5414147812214a20a0c1470282153206cc8fb06a203621ecc7670d910c5e5b08b69062e0f622b0c25d0972292a284c39100fe103a25bcc15096d035e60e80d6896f12dc3cc86670c7112de60a88f918621e6454c89ff0c7111e6542847884170014378415b88c607c410589911362056a1a7c4db069d121e40b82830d7203b439943c5820a11fc4224379824a048c4cc435f8f6a240a06bc96501ad0cae47e895b0dc50c5e5a4863884032d245a941f98b220caa0edc88110e2219a0e9c4bf0b7d05a644389d280db01b42d6880311e2179c37985f30bde0de438488f706be074c3938741100616b43c987ee80db1d0403682fd05ea26342f988f0829323ec47c825d12ee0522036c06d02d20dec47c41698e8201b41c985ad0fde17cc478410d878a2712036c06d11f1028e47b808903b601bc051406d821a07e4100831702d21b643e68487097e24f44d0823311f6118c29480490e1e1a54078865d02b601b43d3800503d21aca036c23300da1bcc478406d80ee01b449a4487864a097447d431784661564422810511ee1bcc478423d84ba12e419242018466156408f854c821b23e436c8561010616ac11e84bf0e1e03c418b811f096e23f42d688fb08c615fc3d380050402121c02182210e561424478810d0922155c28c45ab823e08cc2ac854c8aff020c45184870bce23c22b0c5610f9a14a447d45618466156408f854c896f23e425b823d097223ea25bc2330ab2047c2a6423d8f9a16b436c8321096e020c24385e711e10806100823c881f097425c831c856b1c1c15a80831311102e205840f1089147e479811f0f9a153227dc74d110e218a270c87d141600f2218c3d10862238c2f844c988c623e2263c7b5115911e65b489aa84731c7411c444f88a60a02225c88713150f061da8564876318f447943798db217721b2c2f90afd032e04185cb01950896277822481d703ac2b282a2863f307c329431391f223cc00084fd026e23ec1d3829907a60a3a09dc29902760e9a16dc485074d0b661c883d4857312e448342a185f6294a14fc75f06f61fca0fec8850e31072e2398a2c83331aa42de86a6831f115c225418b94ae23e20b7c3b10132171209ec383102503d612e82970ae1035e16b863501332a2c618403380a600bc0ba400f91e2003c23c88f2801f00cc27e88fd001e19dc47a400f806613f447e862311f2081c00780990f6a0bf43e4883504ba0efc06b8089098e0d2c0fd831f124a23d44b5807d11de0a0c2d181cb11e5035e47c80331286063c2f684f709e207f410384fd11fa003c04c87b505fa1f043e580d708a20a342db80f5006613f447e862311f2250c2f684f709e207f4103800f01321ed417e87c101ae20d4228828d03f6267447c818f147903d609e82ad01ea28042278985056e0a8c0178704827b20cc045895512b1035e47c825d08a20a341e883c10dfe1d1c0458a070e9e23bc47a808300fa1b64479895512b213240fd83250ebe147c4d0813d05720b641b2818b089d026647c828d001e00cc27e88fd040e07f42f6862301ae0f4437f894d01160bec503874f119e138403e81c3038e256404c8313138d035e47c825d08a20a34007803309fa23f410385ed0c4620d414f8623006613f447c89430cd623f441a825d08a20a3410381fd09e213dc47a86770fd2138439488f3020207240bd85ff01ae06640b789e10b550a7e419808b05f6281c3a787e90bb6138403e8959062616aa0a4c2830dfe272a09ec8f908a20a82007c00f001a0efc2f688f309f623e2019c033033a066c1df8560806700cc2db88f0806723c4019807911de0aac2f682fb0e9e020c03e88f908a223d436c828d04ba0fa43018605031e188c4798479026e08bc09e87a706c904f60028985054e0de45004033877e17b409e82db053e0a0c4798479045e013c0198149043515862f688f909f623ca16dc3c10f8e23ca16cc8f905b60ae20a4c1490ac10a8647c82d904b20ae20c7c3bf0a02063c1e0880911f1063e22988f3054211e40c7462389b60d3c4794539833e14e22fac805070614721aac0f111f612e41aa456b8c4617d458786188a2715ac2894845908a23ca4d5cb4911ea29541d586e916c218e2307c4630c1d204e01f881292ab255447949a791e22a3449d8620930f062454e495586960d1c51545318d5a14c43914357831218e2102c18503020812143c2f51209095e12b8357050d15460d98a7d0aa10fbe48f86c687d70fbc4aa83ea9303041420b406980d22aa20f0c1e10bea2c3c42d46558caa2a121aec00b123e1d8c361835c92f3002c48f87630d8e0d72010c01f00410b364b982cc8c6b313431a484b989a212a2e2cc4d0b892386625884a84932384124496591c230da375c6eb04910f665c083d887572e041d5439f873e2d5a495c39f16b10b9e1738b56923f0b9c5ac400b85ce002a32bc65716a9188e4bc86228ebb25e43ae41e183c2188a038c07111ed0ea633483a88267022c099488d911a23e22eac12b0ba90e9e1d983a69183145448f468f8d1e23ea367c8c111ed15163da8902898f1f042a243d59166131a144c2890d9d) (ReplayFast.packedGroup 6 0x23dc02b805c81430cd4209405d91ee23c4499803711f623bc110811f005a1bcc33b88f90706010c29e8377125a18241988463017e21ec245800504b22524078872b061a01742f4899f021e1ac436586970c1a0acc1d64085983e30c42a9406b8442010c496403791f201ac41a88f1006e028433b806d12621b6432681f30ab202f4117840b025e19dc49886d90b3e04e4117854d030a1c0c26d83830f2622ac17a851f0c5e201c51f833b01060a8c0468247010902f641a80a10cee01b4498813901c6156447b835f03ee05ac1bd88fb097e097429986bb0042078c28f4085800a153a035c8f900d623c401b80bd0db219dc03685ed126204e40f985590d56030409783d106b61f9404240c191e200dc47b80c1107e168a060c8f1006e02f424a80a106f60bd436c867700da24c409c80e30c9a07cc2ac88fb04ba008406081e3097e147c192412f806e23c433b806d01c6156424a86d9045e147c0508931027219340f988fb04ba175c060c37b0cee00840f881e9051e0652035c8f9006e23c403581090141021647d82ab0ba901ae47880370cee01b407189310c9a1b640f988f700d60d6c2b682631136225c16885e5047e1c3a035c677006e1564478806d01c624c409c80a10aaa02f424a88f711f6258417a86d90cee097401081e303d2153428f80e7030a060402485290d76252425f807d04160a8a010c25d08c60bd42cf86d90cee00840d681610fba012432185290d760a8c25f84bb03f61c3c04280f107460e6c03540bd91f204bc4788037014202f433b806d01c6088449881390ab223ec02183310c82030403f89be825f23e44788037014202f433b806d01c6088449881390ab223ec19880c100fe252205ec037092a23c2050c67700da28144984037806e293447c88ef044200dc04d85590b7a049405e80a111f50486021850a81430bd44778043070606d4210892d017e028421589050fc60f5c126845a817b16f401b88f1017a23bc2de864d0c9e00dc3c9832a817b23dc46486f311de19dc2aa8535000a08844778043106a02f40908125023a13ec0568a9b08d902f630488fa81431f9c414403791f215642de80370c9223ec47786d711e20c242ab80bd020a136c117812f03da07a412f854d08120f441ad86810aca0aac362893f01420a8c02d813d052e121a097c0370c9223c405e822f020a15642de855711f60c2447786770dae02b409788410b520d6c36982ab0bde25b40b9854d08fa0e5c17a821b09e6063419785190ad1086e117838304361d0446b885314f21202204c6490c550e5e4ad8674825f23ec18488ef025e01e44b6412f8c9208bc082825f0c5502f6478803700ae23da01bc8fb0b7a23bc33b8611025e00dc092812f0c2216f4477822109b6156447c88ef06fe0bd44518667017900de1108037024204741ba88f8806f0dfc17a88a3006e0f444bf840911390dd6477837f06120e5a097c8ef0b7a184433b812f0eba2bec2b5891f0d86002c3b18b0f0c3206245af8a8516d217cc130812511de18442de837f05ea228c2a38c65084e345c63c88f9182a08e423183750dd6307406b8c2904ca150c6188c85187e1dd454c8755126e10cc22185330972350c3868ce5135904be056811f11de08842ac803707a204bc47c425591de0c24021845d0c7904be47780430662117412a403786fe0bd445184210b2217c44718281113a2414548826b03f601fc407841b006e0f5c3d440c188420dfc17a89570a520604077828110b2046c2a6812f08c211f4060466788c60a0444e80bf07ae159205ec8ef08c60a0412e830906fe0bd448c88e5120a29a43048795017a03b437d453391f2118c140825d14d60dfc17a890514d214ca318c26b0846104a308c67711de16f411088b30f6a220c0d78565023e23e4304c3090bbb23bc1c1804308c60cc405386de8b7b16f447885b70cee2044119805711ee192447788fb020a25f43e585dd00f2097c4b683b7038916f62de860901350dbe33b836e8c13281447845bd91f623c42de87cb0c12155c1ad460991de19dc2de8221023e00b43da82fd1436035447c45dd8aae0d6c31540d591de108414084e700860e4405f88070dbe241406a8a2904d60f5c20d45bd92fa23c2264c5bf0a3107de27f81f683832ddc0e08b74895f005c00c818a89570bd41a388e71049102614084c88803228c04343a9982a035a1bacb5f16d223dc37485cf169218e2182c2f90722010c231823d0842211a132c04305020974308425591de10ac3f187e5050508e647c804307220974535895f152507d63338b6883e707d40f986d2831f048c0c741f783ee08e41af825511f508e647b819f047223ea12ac4cf076a129a11cc3b5143d07de47c88fb0b7a16b411c82f9099e15641da84b9051e0974507820303ee07a4231851f081612945418993067508e620085dd11f223dc33485bd11a6160c31886690b7e095418283a903ea12ac41b871f0eda0dd4443881b04721e1c13282a68803177418084010cee19c420481050ab208bc42244018602067c11784d10b7a156412a81390802222c25745ab876a16aa303c8fd106a05a44b888aa8a6323f430486070a6106960d28c6c8ce72c5c4c3463191ee234c318447996c211e2333c189150918d647c828b05be04f22e5c97307de06242e5437589fe0dec180828b06e9)) (q (ReplayFast.packedGroup 6 0x24c40468309014e014c1a583e30146065c398405391e200dc016801d008a041426d8649011a1da447d80a100a6238c3a0848080a7192401688fb0ed200dc08284db011a028443e859f109a097436b8677015210241e8852f055615b406c832d0e9a164402980bc815300b4082822f0b3e213447d825d0dae19dc0bd854d10fa02a41e8852f0ada0cb401785908153192431540a7840625b404581908143009411784db020a18c40f7804b0e5e235c1038591126a0284513402f805e0144395408d8cee192449886f50dde167c42683810dae0d8c4be874110421ff417e87cb0a32076c37e88690d5a036c30f808d07ba170c348408d8cee133413f82b4808b23ec4778391008a0bd4053808d114501163248079072223ec12e822f09b60414499897d0b6e208417e87cb114602a43a088fb0c9221f405a877d07761e04231827904ea011407e88dc815302740b980af0862205c0148570811b1ed404640a78c9201e447d830912da08bc26d8105014e238c21880af0e821202053c0a90c9223ec12e8079014e0c244b68391045e136c08287410182097435f88170155030605780bd861225b412e84db090215ec39588d71292016c07540ab929215c2054c64911f6097403c830912da0e4411781050152238c0bd8741090102a647d80a7061225b4117810502f6153443e830912da136c3a089f70e56282c46b894900a20f4407540a7861225b426d8039007e205c0ac885301d5027609a896d102e17aa00ec8f1005a136c0828677013a029c2f6801c814f029c1a580ab0db2128c11783e30146065c39888fa814f00b405388fb004a02f2053c02d014e08bc08f88fb12462a6c237847d0a9a1b641bd82f50cee097406180a9043a088c16780ee81570dec4778043044202b403a40a791de0884055893d11f60c2419880a7017902ae47782210086030405580a9023a0dd447d40c191de010c47d8255105102f63d3893d09b6041409c863081532a6c0ae401d803a118c47d401d806e00b4478809d0c9a193c09280a9017a0d2c17a8a3f04ea022434b82b3018e23ec08286770db208bc00e82f50696022434b82b3147e09d41bd825d009204f412e82f50696022434b839b074608bc1bd84db020a030403b81cd03d2067c45580d4827b05ec43e83ff07ee1df43bf83f10e9a091c30a82bc818f215442e877c817b02f423188fa817b23ec33b80a9005a1b641178125013a136c08280bd0272153406380c388de11f412e837b05ea00bc01d85910186012409e83ff065904f626d833b0116203a061c25d068a06b4273811b01862702063c02d024a19dc054822f04ba02741bd82f50e56031c077c04901dd04e617a84db0f4e05b44bf8aa30772022c29b881681df057c30785a7097e0c92063c8470f9a2722060c327064612cc45540bd8c62285a054c8fb005a0274477810914d5027647d88f1005a00dc05e8afb0632002c01688f11266281451e897d05fa2a340f0891f0ec6118c12e8c6510421d040c48547006e31e42518c15161e1d141008b6110b6196c5b48317013a21f41dd877d096a1e044bf824f1a8602a4060409d823e08bc26d81050c6205ec291809c817b17b4231825d10421d0451e893311de010c11087a908ba03bc063878507a20edc1d880bc813b19dc49884a3023e064449a81e9013a1fec25282a2811b23bc47d8677027a23bc49983090c9200940d7897f0dae22cc33b868102720234045867512da0d6c1548853090d04f64998383045e06bc26d81051352118c461830b033e1d44204887d08320f7c084835100ae1b0209cc383045e177c49a81e910a6080c46b8039006a21ec0eb8352825f1d043fc40e390fa18c2016c0e3005a23dc01b812f027220fc2d188f0827319dc2d6827311e21bcc2d187c9105e1d8404689d4825f038c47b867711e21bcc5028930821f284c110811f084227ac4528a1511c9038e47d88ef005a08e202ec2fd0bf100b60168835110e01743a08a0a80bb00b447b80e300ba19aa071c8fb11ee00b41af883501c613fc33b88f905f22324509811f06f6097419281ad03d20a3a07dc7170dd9038e47b802d106a221c01b809b0372193436680fa80bb20d404d81b90c9a1462016c8f7005a01743b488f081b721041ad85931379017601686d911ee19dc02e8841107e23c4379881f0ada098c2c28897113619fc122839d0c6e149c1c580da8183328405f85cf169218e205fc8fb084e339468b80be80bb23e402e854718ca23dc3748b5f15f60c640058765031200b46148d1718f223c449d8b0f0356247c36180c11a86038c11081f114ee2d2430c8b530aba18e410985cf04c209241d48543190a1dd464d8a8d0c26021449b843308860772071c677005a23dc47886f3126201742cf884d140a23ec06ac2f50cee047c2318021114604840fd8666818300b4478805d11ee1bcc33b8931140a13fc327859f109a047c01b8741104213241d687f70b8e23ec14781e9004102fe12483a90a86178202ec02d092a23c2016c8f711e2015c477802d00ba0f4406088f880bb017447880bf11f10306477811f044223ec210839100860cf4231892d10521b7c52c875904d612ec25e84d713460ba450640bf91de088408f802d11f602f633b8463017a035417e897c817b23bc021830908c60bd43d480ed014e095406a405d91e2) (q (ReplayFast.packedGroup 6 0x251a0aec78b02b906160c487c282f700fc28d896282e70e44207416d807e0b7c39540a38312028a0b5c6d511f504f653f813c82bf21cc0af4125884e049208ecce90239058660a86ea82bf1e2c4f9815d822a056e53f82c5027b343c09e41518f1629fc08a8d0f07f604f632881108273325c2064133885a1e32092c9ad0f1904764d68cfe8017002c3b141159a861e3a089cd430eb504466a18150803b0074479400d801a14da086c42b11dd042e31388fc81ff24a4099406b823e01aa07ec3c511e503ee0db855081f30fac47d40f58ad6195a077c37f05ea1002076c649086223e412e80f501b503ae11088a481b70f4440b8063060629a206ac8fb0832137c1f540d1876611cc06a40bf9a8602fc46a8b4916a5031e687865119d20b0c2fd81b081830dfc45140a3859a2a7204cc5af0c5100de413859f0a5619dc36c88f70a1a232c2c586f3103e160c01b87c5107e1c6c39f82a70faa09a4283407d83360ee43e34049821a23ea020c5870b7e0c5201bc5550c0a1802010c1a701cd007623f811f10a1002600e8009076623ea007c07f01a1002653788fb018e00240078025003a1e5c0ce879703360282007c009018e007403c88fb040e03e2004c8f111de010403e80c711f6007400788f111de01243a0802101b6208426c80c100121b6433b853911f20974443877d0e3a026447d801d018e003c478882111de01243a080c109b2008406d853911f21144443877d0e2e097433b84150db20424415837b0ffe20d401b8649128a0fd437040998a42245c3de85630ffa203407688311032139430f86ef12121e7413e827b13722684332407d91f6007406384db045e13b408480eb026616542ef88f9033a1212036c7b513a1008600e88fb00821d04063800f11e22084477804909b2030436c8677004a114c44388f901321df412e806d11f623e453a825d003a114c0608677018e14e420a88ef004a04dc084888d15020dec41a84bb08d611dc010821d022901b613a85210e6e1d7c4bb808d10a61f1c141874f010601f42c8832c809308bc00e813701450106477801d018e23c4117850103e2081c47c8041003a23ec063800f11de23c4060822f00921d04036404189b6010409980570bbd0106063801d09b623ec23988f1018208bc0208983140a128a036c01d0a02002415288f904ba081c27e88210cee04dc29089170f7a1d7c40687c901da20c4343861f107a090407786ef00da13940838347069613640f7879d086e0aea024c8f1003a23ec06388f90182081c0f8813712d206b402087c70e8223bc47c82a50cee23ec04c825d0a02114c36c85210ebe25dc0248529064a0cb425f83e1048e056c2e88005054601f414182710e6d03e63e380a1814223e2076c7cb14fa03b2063c0c711ee015c47840ef85fa1b5c02481d3064903b62d686770f961f2428c883100da036e32389bc818f031c47d801d026e036c22782210842139c07784ed11f2049c07640ef803a04dc47d80db089e031c110842109ce081c07388f914d603b61c88299090a0a8403f852881b7036c47b88ef11e203ae0608a050945036e00e88fb08e6035447c40d987a60a3a063c0c1003a1ed406380d911a2245c47840d991f6007423988f901ab114454040c781821ed400e88f1018e0f2447c40c7803a13f427688fa81871ecc39c40c18daa23ea037c06f0db902f61d984db04d6108c0e540ab85b21de2054c80b12162412053c79913b5028e2ac851081431214535409985fa0bec17b83870fd20e4c0a4407798f201da047c3a10516289a03bc755190a01164708099109500f65b08c2918f211e431c8c1d0f3230c44258c850ea9007e148801e805b047c1108304803b007436a88fa800f001c167401585b20172008c01107220be446080151241007e021846304a627da00ec02d09b6007c47880ff003a047c016822f040a0414047401f803a00b41a788fa803b0074526811f11f61d0400f40378c0615d41f4401f803a26644788a0505ea007c2cf8009007a20b402286d9106a00dc47c825d109a028403b84bf116222bc26986bb0d7a020c42382b113620b9407d85d080ef007441a807712e2221c4e986770329028647c825d105a221c4f78795011a0a4414b80ed0f060a0c38e82ab1239023617988f880ef00744cc88f1140a00b4029c4ff0b5500f63a0801d106a19dc459805d005a122400f85a713f615e41af882d0db2221c4e989710c0e256c47484b9045e23e41bd825d0f2a13843d88701007a1cd40448077093e071a01ec1a311f21e5402987a70546057c30e80f90e061ec401181d7039200f412987d880a723e412c83e702260444085846515560cea022c74111f600740168037011a014c33b8835110e0112046c02d003e0074303879313f5007e47d88ef003a02341bc801d0cee00dc0168835110e23bc00f8053008902363a68a6a808b20b414082f506fe228c47c853314d601140fd8291052e13643c182b304ea0cfc19b80ed0f29014e04d8a0511e1011647c839104c9007e00e801f024a026a00fc8ef008a20b4029801f011a1d3454f88f904a608842ee408d805a007447780450f26181a029c82d11de0a0402280530e9a2a7c47c825904422272029c01d005a1e4c3034045926623c200ec8f911e200b426d8105006e19dc00e86d70c9223ec11780450ed2) (ReplayFast.packedGroup 6 0x1ce01988fb051e133c1b2875311321d044788a0b10fa13fc25c841b083209d408384eb12ce06fc40a4007800e01cc20f809311f623340028033051e13fc47884cf0e821d4c410896f09de13d425c82f90c9619142ec85190fd6242c3d08921059e1e8c0018321037e020c13a871306a616cc20e88f68127219447c88e30722097411e89210f46063401f822d13921caa039c007006623ec14784cf06ca1d04505887d000a13bc27a84ff0ea623c420d841900e609d408387a109d6024c4718a7311f1024e3a0882112de23ec25c82f910ca1dec2ec81bf0e521e8c22c88f880cf018c1ad4007806623ec14784cf06ca1d0450584ef09ea12e43a982f9128207ac486804111c623dc47c839100ce097411e8a73144627c40c680d3000d02460f5890d11c623e41f8803f01a6033a039c879083204042c7404180f207144b640398aae1d2a019c8f9006623ec1da819f11ee252c26788f10072130402087b50942124c41f884106b6259c1548309120d010647d894b0d2500e601988fb076a067c47b81a9034e23c404882f904ba227c41f884102e6259c04181590d0a185a019c8f9033e23dc47880730982024c2ec800107a6069c2c786451402192c16a89950596133c47d83c1076a06a44a58671008200e404c8495116622b42fa89010066282c46288cd1102088403a887b0546282401a86af12921fe204cc8fb12961a4a049c8f9013e00140cf88f70ce201cc45987b514061d0405a8493094223c426088fb076a06a40d3894b099e17d404988e310ea0b1c04c88fb035219c4267813512da000413885f7049603744b3409980821e84431822109d208d404c88790836106439483d304ea041c15481bf1171027e47d894b0d25026606f80d3057e15f4444835280e723ec1da8073013219143258519059612e417c8005129623c43a08a0312161e8411084e9046a23e412e823d068a0d244f6409991f223ec1da80730e8202d446684b905f2067c47b81a9034e252c33888f1121e0e44049825d047a020c49088e313e20d141a48685007e0b1c39587b3139a19e402881750a9a041c09a81e503fe25b4275872d00021672049c7410be2243416d409192961a4c47d407392961a4c47d406f9a2e1942022c1bb14021764022406982da23e2033c48f121d018e2da879080b71f0417e851680b3209c2da85570f35015e50c835a80970ed447d404591da14ea020c473090a28da01bc131034e085a019c8010dce1c92012c9df0089007e0b789de801f278c0af4005801e23c4499800f001223c447c88fb003e010c23180050706161c3d680ad04421e4c035850503ce0c54154848b06e20312002c00f001223c447c8383103a16dc3d688fb11ee19a402b86f30b16047c020822108c6010c0da80ad07fa1b7c287837106da252400282590ab2155403480e1035e10744898198803723ec2318512802f23ec23181410d121532007c0170012006c33b85db001d006e47e800f801e23ec110811f060a23e200bc00911e216dc47d8017076a23f433b874106fa23e4535825d052e036a00bc8fb04720024478804b0f8223ec4be8017006e23e4535801f052e0dc40624017801e23ec01280170032006c0754025801223c42db804b0f82016402d810512fa1d0440e897b0cee23ec012811f044208bc03e80330b22019c03184db0832106c43e82750efa03ec2ac80a506b61534041857302860534157406791f62a0c23188f880670204019891108d1016e33b88f711961bcc2c589470c361aa441f88410d1a1a2c04c864f01490166007805b009623c400487c112fa016447880090f8225f402988fa80b723ec110811f0841016618088fb0972012c33b800911e223dc46586f30b161aa406086b7023605da025c6d511f500ce040814712b9003e004816b032a05ac33b80090f8223ec02c800f07a20ed41db84910322289447b84dd045e041446f885311f2205c0e1839104ba01fc033831c801f016423f800911e205ac2db86770f8223ec02b8025102223dc119810511be016c25e880b09b614b444882370c7609bc1f088530d821cec019804b050607b4007405b91e2015c47b810502d619dc2db8811046623ec012805908fe002440e87c100b605ac33b88f100ae23dc47d85b7102208cc02c88df053a214c23f81050c6a136c360405b94321e243f888f90e9a1d7c12e894f13021644040831b00e6024c048825b08e213740f481a10196029202cc8f102d619dc00487c111f60164076897c80b3065c082816b045e23c400487c111f6016409b8473009603bc05c4059832e04140b586770dae08bc00488f1103a1f044bd85b711f6192402b897d004a1d04408836f0fee1bd447c805b097a12ec40584db1176035447d8105108623e412e806f007e0d44395837106ce235c14882ed00b221dc061896d043e01fc45b406f91f6041442188f904ba1d040a2809f10fa11f4240887510d209dc15f87fd0d32087c13a806f14b9027e47c825d082e1b042c888d70336096c2b884690645016e47d819711f2097423188f102d600243e0897d045e25ec04f803f06a21cac1b6829100a2016c534896d0a99027e04f828711f5065e478805711ed06563e088fb0cee1fa447c825d072229341d9845111d20a6c4ce8081123105ee0bd88f881ab238c1f283db090203520c8c3d1076a)))) (q (q (ReplayFast.packedGroup 6 0x151c5a48ce5000e16246328d17031200145c58a8f12e60b9c3618aa102c2150c3ba89e30f16045416281110ca2343c53f89f310e60ea446a8b53161e1f0a020c04111e100fe1c8809f013100b63a6800711fa23dc337800503122e2c4788a8d12e600b465087bd00ae018c0268441161e1f0c48f835d0d862a8401f406391fa140c3da8090809b23e447d800711fa013400288f1005a162447b874d0f7a015c6508a8d12e62e2c5a482e70d862a8460a803f08c623c40168a3d0442047c21d829300c6280c2c782fd01ce040404a88a3136e021a031cc29000a2e2c5468973000e23dc478802d11fa1d343de805716920b9c3618aa114ca33d42138c790a8e31942c481610a861dd46508ce513c61e2c1148463147a088408f86b5032608d403182ef05e212ec449406385ae21cc4f98a7f1a1e044c1628111089217ec67489dd190231b454c8c31183a23545a98b0f0ce500fe632854718f225cc01f80be80af23f402b8074805b001c47e88f70cde00b403183d10a05018e00388f7005a23f4459806311e21d343378221023e1ed403688fb1106159430488f8805b23e447b800503060294478882106ce0db41bf811f0b82001c47e866f0442010c14b802d07a2025c171810d00c201942d082ff116e1a5c514860b0f9a0ce434e840307fe05e2016c0050306018c08f85c1005a23ea031c06311f10296478800711fa19bc465858b00ea23ac02c899b107e210434688ff0149018e1c180050086060c11980ad11e2001c47e88f70cde088403188b310f60d4c28189fd1042130441f884106b61a7c47f85570a1d018e47d8367000a2e2c546897316920b9c3618aa107060bd400388fd009a027c2c4816118ca150c2a3811f0b8223c461488f7031201ac0c580630f8231e43ba80a880c7118c17a838305220a5c021800711fa19bc110811f09561f9c0b280951292116c155852f00c502a617386c315420a5468b8b0f19ca30543e18a6516a60b5c46a8873183a101461888b519ea02a2016c02d0a6502a647d8ce5084e054204fc08106960c8a04ec8b30cde2324263401f922a007a034c485088a01a2039c22f000e23f447c8391009a01cc0448081002a228a039c10509b625fc0398a0b02f6156a00ac0150ce219bc2ef4099828a2902049cce91a1e17ec089844902220b12048c83f1082259a03dc10b0376221c0d9864b124d01d647e88cb00cd01ce43e80ae806f23543c583a9006d019e03388fc80e3164c505887d08221cba034c19b1151019e3e0846680c723f403c807f015623da026c25d11f5012e47e87c1106a125a020c8ed0f11003e3ba800e8073246c2028150806f045443982c513e604f2008c1110589001e47d83b50e8223ec47c8005000e00dc27f801111e2208416485b90ace08bc27a811f044213bc27e80390b6216d42af883b11c623dc2a287a10b42252c54b81870ea6010c26184b1071a1cb436f812904b22a4a01cc007006e13fc00880390f6a23c41b088f90a3a200c47d8043099e088408f83c108c6280c36f40398daa23ea01bc7410022001400388f904421edc47b80370a8a133c47887b50bea010c24a8a0300ea23ec0358758806f23ec26784a6805b010c110811f132220a40ef83e102cd004600388f9005a23ea003c741000a01040cf886f0022001c478803709fe00e2022ca7f1a1e19443bb89dd13c633a40998cf9088d00e6443882114160b2441c8038806f0014020819f10de08bc0038217026a23ec52684d5033e08bc01b847514c50106008800711ee23ec2a286d4807f2c3c3394039906e23b200cc1bb13ca23b401c401191f60ed447d80050022067c43784d5000e2934253401191f6001c01f883505f212e4472804511f205cc2848011072209741448081003201a44a7823d12da163422c845f0e9a0d141a48a0b0f6621f41218040808b23dc01f866f000e20d40dd82f911e2221c47c81730106293441087410d0a0d54189828511da176402280fb0aae21b438b874b083a197c383403f8daa23ea019c6f7104607f2003c007009a1ed401980051406012c1178067007e0f3424c8208807f00cc003804d000a1ed4501822f00ce23c447d803f107e21044b388f909fe0c24528403f8e820014003804d0f6a280c47d8033045e019c082886f1166133c4788a0b10fa0714368809d04120864038822509fe13d41b0822b0cde034c26386a1007d012e025800711e223dc260804d0cde1ed43a088211166133c47d807309fa13fc27a84ef091e0d84097851d00c620041ad84c71416231445e887d11022224271807b01a600fa03dc7b511f21d0428e88b3083603e420c827501e2041c34d84eb0f9e06f44b34073800e013400287b5140600cc110821080cf041426787bb062204643a7403f809a23c400387b511f21d0428e866f1406125450483ed010603c430f80cd0b2e1dac4b3803f0002164403d8282809b1b5447d404185f2249402688be800f001c1da88fa800f133c01988fb051e13fc3a988f110421d044b78007113e019a003c4cf006623ec1b287410ea6282c43e80070cde23dc117804100e1001e47d8033051e133c1b28741141621f446684ef09ea12e417c800711f600cc14784cf06ca1d04505887d119a00144788753104213bc27a82f9112a2264054890b1406279c04887a100e6107c167823d11f1) (ReplayFast.packedGroup 6 0x2a84632807915f606240b880d700fe151c63c800b08521bac2a1877500ca32844f9844311f6109c3c58c1d19ca01ec53f8b49185200b455280a680f733d4213854718f21d744798b0f030a247c0058b8b182a10a402186550db62a843758c650a861dd46508ce513c61e2c31188d501ae307403f89f314fe00b44ed8b4900f501e65c5806511f6109c650875d11e62c3c0c2891f0016305421480430caa1b6c55086eb18ca150c67a818900f223cc0c48b8b00ca23ec21388ef11e21684650854718f21d745878185123e002c60a84290086195436d8aa10dd631942a1877519ea23f447c84730766233467289e316921e2c2ae89ab01ae307403f89f314fe00b44ed807b0702275c6148519186212dc2758a9916c218b44a840799a2e33940078b490126035a032c8f3023e23e42a38c7914ee1d744798b0f030a247c0058b8b182a10a4546804311de23c449d86550db62a843758c650a861dd467a809515f6021c0c4817101ae307403f86530aa631b4032844311f6109c068878b1a2e045416281110ca2343c6728a7e80d7109c2a38c7914ee1d744798b0f030a247c0058429151a010c47788f11276195436d8aa10dd6150c3ba8cf504e60e8403580d7183a01fc03d8078812b23e41bd854718f21d744798b0f030a247c0058b8b182a10a402186550db62a843758c650a861dd467a818911f6109c0688d1719ca2d242ae89ab01ae307403f84050f16045416281110ca2343c53f806518da1d04505887d00f630a425b8b5f124604240a787a480f723cc47c82e1069e2a6447b8b5f0ca61ba403d863e80ef2e2c3ae88f3161e061448f88f9169221fc550818915f618645a9855d1356245447d842719ca33d40688d1700e7151c63c877511fa23bc4788087183e021403b84050f16125408a8c6518da01ca049c55d1355024647d8ce5084e031a043c8f303122c3c47788f112762a3457d8b8b14ee2d2417540678b02019a040c2f903520f4c319826d0fa101fe63c854710e501ee587805111e501ae07a88d500d605c203ac8fd06b601d203ccc6d080a01940ae407380ca056a035c8db0fb60cfa034c22f127d019e2ba86030b31011602b89f318f2151c022406598f2151c16040638b4223c202ec7ab0729015e2a3854a80ab151c3bb405180860d5a027c8f7020a08bc26885fe809b047c145804f01661aaa022cc81008900e663c8c6d00ee00e2021ca77134e23ba020c0b1016600da01fcc29154229941d482d714aa07044a84039990200e201bc3090ba900b647d8ce5084e024a014cc1501ed00663e0856e802f31940b0803e802b23f43e08a46800b001447d400792561b1a002c2390442047c00388fd002a20d400287b5002e140a002c007002a23f441a8221023e0014040834b11f20e4412e82d9114602dc02e801794061a8a002c019000e00dc00a807911fa20b444388350e82088408f88f9008601ac1c8825d0e5607540028a0311e20bf43e488210d3213642ab83990fd60ab40508a4d0242213c5094005800e23f447c800500d6097400a882d00860e4439581d514d6006403c8887106a1d04110811f0d4601a4526810f109e1a644784015806e088408f800711fa00543da8a030d46018c4784015806e001c47e88f904ba0e4400a883f1082005c040834b016e259c4784017803200541e8897f11f20e44021825d152601ac26d822f023e1d641518051002d005647c839104ba0064117800711fa00a40448081002a027a014c8f90722010c12e8a931692001400c807d00f2028468b806b000e16245358c1509b63194213810519ea00dc3a08c29194208bc5c5818b03aa1dc42a180290e82088447e87c10ade206c0338a0314621f4c15180e30f0d00a6587839f0082205c014884510fa282c0d58ce510fe00b2020c8f900d6006426d8741023e01cc3ac403f8752150c0074037803200141178221023e04fc47c88d714d500b61c2800e803323ec11c88fb14d6001c47e88f70cde088408f802d106a232404e8723142a23ec25f882d006e001c47e88351192119c3e487cb00f61764331801911e100de09088f8805b001c47b803711fa19bc01f8371005900fe03188f0806f23ec47c8427006e0f44632802d088a33d400380050442047c0c48b8b00d600fc12e846307720dac4a4807f14d22a441eb89b6807f16245a488f700ea2c3c1cf86c3154205842a18ca11a2e339400783a911aa2d4c3ae87c2806f23ec01b88f8801f31e42a3800e806f109c632802d088a345c67a874d000e23f40028221023e2e2c021858908c6097401b825d08c601ac1c88043084e00b42228cf50e9a001c47e88f70cde088401f8371005900fe6508057107e21040208c79009a23b43de8967050a14bc2ec82fd112e155c39583430cc2197401f870f0106015202bc00711ee00b42228b4919ca32842c48c651a2e33d40028189171601d463c8b0f0a8e0e7c3618aa102c2150c3ba89e30f16045416281110ca2343c53f89f310e60ea446a8b530eba1f0a01bcafb024e20a411383191692061c17386c3154205842a18037072213e41b5894900fe045c45b40379942339401b883f1082010463c85470eea278c3c58115058a04443288d0f14fe27cc43983a911aa06ac5a9403795f60c6417386c31542319468b88f700ea31e40d585470eea2d4c4f18036809b)) (q (ReplayFast.packedGroup 6 0x31e463287b9194215040c48c1514ee23bc4788a8d12760e9418f88fb034a32044ee8ce5000d007647c802311e623dc0e8822f09060be408f847f01fa007400f895505a6099a011c01719422e2c3ae8afb0ad60fbc55088f3031230546148a650046005c0184023961e186401189f3169200f2011cc29171629dc3ae8afb0ad60fbc5508a650a8e31e44bc86eb11e6062447e8b0f0c3211e44538023194215045b088ef11e22a3449d8495074a31940d28c8113ba23ec6728006806300c436a88fa806323cc00088350e82221c43588e311f223bc47885a1109a12544eb88a1113223ec17c811f11f208f420781ad0f9a020c30781530d05005e47988f911f6003400b4007823a04942138006805f0ed41ca402986f600a2016c8fb07a220d447e819f14f500a63af820c8037067c47c88ef0a2e016c1288003060e178c28a875f0035009647e8749137500461e1830f0511003e3d788b3000220d446385fd11ee08bc08f88f90a4a23ec02088f6800f00a401780108003001c00783c700021b3a00fc47b0462090a009c28b11ee085405885bb0256040c4ba80e9027e17fc0aa81531271003e00088f7000e003c0cf88fb076a29ea007c8f3000223bc478893b151a29dc587804311ea003c5b0802d11ee041400384d10eba009c48f86c7001633d447c80130932127424d802518f200243858b8b185200dc27f822f009e13d42778821092a328451e8c650a8e1ee447d8ce5084e210c4bf823d13c61e2c07983451356073c257801e804b001c00988ef09fe0062009c00111ee001c0cf828f11f50006003800109fa23e447988fb131e04ec06c4001800e0be426788f3000223ec1da84390025007e2a38c790b4232842658c65182a007c012402d804e07d2009c8ef11e2004c018800711f228f424a85e6804b229c03f815713e6320453f89dd005e223c0128d0b005a0b12009c8f3000e004c23988f9078e063a009c8f9000e000427f801311e500d612884ff011e02cc06c40318daa23ea009c25100262022017cd0f00dd00b668b8a448053345c08a40259a2e1d5a011c5c50ee9008607a86da802b017447e400f804e172a006c01511f1000e0cd866c8003001c47d84b911f209741da803111ea00d4477801906f60c04478858b104e232c33784630d0603c40008afb0dca189411e840f0afe020c001870f0e0e0d3444c87150839000647c800711f60ed401188f3031229dc3ae8a8d11de23c449d8027123e2c3c31086550db623d43748031006a2d240178213001600dc00c805316be01442e7800f1852245401288ef0032001c47883b5060213fc29588f90b3e0ebc254848d023e15640008021001a133c15c4025971618fc042802500aa109c672837b060213fc68b8cf5005231bc02b84050f1612546328561182a19640c5843d005a10d45448090806b23d4374803114ee1d7454688ef11e224ec013891f161e188432a86db11e6345c614800b000e33d447c8009099e2e2c5508037006a328451e849505f230546328a650a8623ec6728427078208f42b0834d01e6019c22682d7008a31b454c8c31183a29545a4855c806b23bc478803111e6001c47c84ff061623ec1da830906f612e406c813501660a5c01a8a27092a27a42b081f8805f009c58786210caa00bc479403784c20582018c6d511f500be0c4855c805b10f42a38138800f001c47a4015852e2692003c015000e23f43d7850511de23c42958314802b23f44778007002a006200dc7d70ba9005647a801511ee23e447988fb00fa00b44d28017861223dc1178016802b23c447c800711fa19bc47d825d11e623bc29582f506f60054475807507a212fc02c89e91496147c231802f0035005e00b8036805b23dc11788d702fa2522013c0a311e5008e47d84630aed007e60a80d6802f214c0be4007800e23cc00488f4800f001c47a400f9852007a003c8fd11de23c424a88fd005a19bc5b0867111e61d745878185008619545b4891f00162e2c60a8429000e2a8437588f719ea23e463285430046345c47d8ce5084e0d3c0078c15171623cc3ae8b0f030a23f4016866f000e2a8447b88f90ce2008c47d834f1852299433e867b0b26109c6728d170a8e31e448f800b08521bac63285430eea2d8402188ef11e219545b484db045e04140e1808b0bfe01a467a8ca102120bd41848b4912da01441d58c1d00e61e6429780710072282c40b892f06d221f401a876f0681003e0078017007e1f6c4d5402391ee136c479822f020a070c04585ff08e604dc50880ff03de0f2c4fc802701ca121401188a9085e0ada016c8f111fa23bc24a88fd005a23ec21388ef107e23c4420859b19ca29dc3ae88f3161e061448f800b171630542148a8d008624ec32a86db15421bac67a8c650a8600c468b80650062345c3ae88f3161e061448f800b1716305421480430caa1b6c55086eb18ca150c67288fb169201ac47c88fd005a23ec47788f10a5e15b447e82ab06f61a1447b81090fae00da035cafb00d630a403b40659942003c06b89d70f9614bc57d818902e100c647c88fd005a23ec477883f11e221042cd83d111e6034442f885710c201ec01889d71042225c28c855701f610941a1878104ea17342e4824f01761bc447b402d8a0633d460a8b8b14ee1d744798b0f030a247c546804311de23c449d86550db6) (q (ReplayFast.packedGroup 5 0x3c008401d91de001c00a86d90fbe23c200dc8fb11f2118c00380130e8223bc000804b0b5a169440d82f9065205a41da825d097200a4046857e802f12b418a401591ee004c00a88f711f60004029804a802b23ec00988ef0032000402582f9033e145a009c007001223ca007c8f10666207414f823c801b22c4000866f11f2032438380f10d1d002e40e88ef0b4223e418382fd08aa145414f87d6800f001c47d800f0002012c17c88f1103a23bc2d088f90e821c8442687ed047a0d341ac87c10da9001e000800f11e200cc47785a1001a23f441a866f1192101c47d8a350e22285450988b10f92001c372810b0bb214fc37c85310029001e00688fd0002003c41a866f119223ec5098a150e2215146728b8b11e62c3c00b88f905c231942a38c7911de23c449d8a8d14ee1d74013891f15f60084550800b04c206240b882490f72047c2d08c1501ae01fc2028013194227cc00389dd1902055c18f8b4905d5005e0078001001a23f42a288ef11e223ec47c846311e6047c41a8a35116219bc4648a1304ba285401985a1110e1d04410884d019226241928083035a08ac38380f10d1d00561ec838e802723e4231825d06f60a2c4f487e1002a174a006c8f1001a23ec47c84630972097417c88ef0b42003c0008035076a1b541f987410a8a20843f7875f0bcd003647888f3001a23ec36a88210e82000444382f9001e00cc47785a111f21514290866f013628f4207823d13ae28ec4068a8701061f3444c88e301921872006c8f911f600340094015845606b2009c4ff06120362007c8fb11f2118c00b8001009612e412e801309fe003c47b88f1003623bc3b985a1103a000402588f90f82126c24c878913661d343fa4013800223dc479822f002e012c0cf82150f6e003c47c801311ee067c117847f09a204140278251072a28bc1e78015005605fc01d8181029624e2009c001001e005c02588f711e608bc47c88ef003201340588012801f000400b87410b4a112c2ac804b11e6003c27a801c801f23dc00b80010096067c47d802f11f2118c00b8001009612e447b88f3023e152447787c10032003c4a98373008e223200ec8f7045e047c38188f903a2067c0008105009e102c2a6884503aa1e9c1fc8256802713fc47b819f09a209443d58012802f007400b401180220be427f808f0f3e16ea00ec8f700021d04443802d1415005e60a88f3171600043ae88ef15f606242b583ef1542005c6508063003a23f441a802518ca007c4f9807f01ae11e45878618803f2bec2b58b8b11e60624587861908f21d744bc8c1507de2a8437588ef003a018c00b800111fa20d40128b610a8e) (ReplayFast.packedGroup 4 0x11ea000400288f28003000c003800111ea002427e804a8013000400488f50096000a004c00311f2001c47d83bd11e604dc4778009052a0a64149801907a61312004c8f9074e001a001c8f511e6004447e88f9000e002c1468001106a000c33788c9002623ec50a8a13146a115c47788f10b42003c47c88ef0b42004447e88fb0012001c1df825d025a0a3422b8a75109a05241ea8325057a017c030834506920b74006400f91f223ec12e8007087e21343fa400d8f66083a005c8f1002223f4000883511e6004400088fd0006232447a84670f9223bc20388210b42004c47c88fb04ba19bc39184bf142a001c0918457110e1d04007884d00660f541928083035a08ac0064003800e000c27884f711f623cc47b822f000e048c47c898f0d4a136c08280bd0f4e02242ff893510a607640058976800723ec47b88f3045e001c09688f90d4a02f400182db020a1e9c0ce86c48027004447a88f111fa22cc00088ef0f6a01b411d87430e7a0e62008c4cf000e23e447d801105320a4c1e983648023001c47984fd09da23ea007c00111de0e044f24007800e23d2005c3891419001e0038013002a1d0447d8001009623e4231801b04ba12e4024801d0c9a193c47887bf11de23cc3348001009616b447c801702c6002c026828b0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800900000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800900000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800900000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 204, 207, 219, 228, 235, 250] 0x40008100800900000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
