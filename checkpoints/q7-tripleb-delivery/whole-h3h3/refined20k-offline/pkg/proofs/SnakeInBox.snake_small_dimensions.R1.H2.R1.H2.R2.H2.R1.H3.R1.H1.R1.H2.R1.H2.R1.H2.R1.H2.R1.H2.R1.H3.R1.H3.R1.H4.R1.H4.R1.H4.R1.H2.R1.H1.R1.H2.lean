import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1cc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2ec578ab)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b857)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc758730c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220430841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11b806)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f636c6989b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xea1941a825)) (.fork (leaf 0x17e2dc59837) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcf597242)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x15623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1822c456891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc05792f0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdcdb2362)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62744d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xcb58f240)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x1622bc56831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbc5712e0)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12581a)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f87d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345686d)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1dd)) (.fork (leaf 0x13225c4a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c4e89b)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xdfdb824c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba354668c5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x120890)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb956b236)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3746a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e88c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2dc4f897)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12689c)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59897) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcd593242)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5702e)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11d80a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0x2022043c871) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744a88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1662ac51883) (leaf 0x141852))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f88e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe0dba24c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x107169) (leaf 0xc8589310)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca31452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb8569236)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x124898)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x122894)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c456891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc157b2f4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdd5b3364)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c22844f899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121812)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x87)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233448851)) (.fork (leaf 0x2022043f861) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x123896)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17e27c4781f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe05b924c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1171b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xba56d236)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744d895) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xdf5b724c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2b45288d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc4b837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xce595242)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x6704e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3344e88d)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb6565234)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc6d8623e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12781e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc7d8830e)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb7d68236)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c6589b)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124818)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x122814)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235462895)) (.fork (leaf 0x19623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1822c456831) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d239c63867)) (.fork (leaf 0x17e2844f88f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be33c4f88f)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b324a)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1a233c668cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcbd9031e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69893)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234466851)) (.fork (leaf 0x2022043f879) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11a804)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123816)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109147) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1be36c4f89b)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xdfdb836e)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xc9d8c240)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb9d6c236)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc54839) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c4f897)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcdd94242)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6604c)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11d88a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2b44e88d)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb5d64234)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc658523e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x120810)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb8d6a236)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd0d9a244)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba35462895)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11e80c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12681c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4c821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x121892)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2744d81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be27c4781f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f80e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe05b9370)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722d459835) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xcad8e240)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbbd702de)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1da394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xced96242)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6a054)) (.fork (leaf 0x1622b454831) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6354698c3)) (.fork (leaf 0x20220438841) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1181fb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6d66234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206453742c394c6060c1614127824e055a162c76913ea2522140c28114bd0b0e1f883e68583215c342851109810af63408a110d550ae642a8140856b0f8c53142b194ae238c28b8550855f0a2c143813e84f70a3c13d42ad94261aaa155c5e102810a9e10f818904250a8e52c85df0c750a860be821684f317f413c416f82de296214fc009145e26dc5068a48853b202c587880e8537298c4f38b1f13c50a66494892b02810a5e40d881502ad0a561a183ea850b155452b427f911e09fa141c8db11a629ba140c26f10e609fe449815684fb156452b427b851a04fa13cc5df125616fa13bca590c8a2bec31f4275880a0f7a139c3df04e30bd4179813e84df297c437811710e509ae41b88ca84cb3b1c76b41e383c634f2131c1e31a7509860f18d3884bf078c69b41b98372317212ec1b918b509660dc8c5884ab06e462b4253837231520e0c1c1189d09460e08c4c849f0704625424d83823122125c1c1188d07160e28c32849307146184247838a30ba120c1c5185908fe0e28c2a8477002c611423583b22f32117c1d9179508ae0ec8bc8844b07645e3421d83862eaa0e4c1c91735081e0e48b988397072c5c641db83962e2a0dfcb7d03b606fc5b7420383b62daa02aca5300a908064638b17119507f6507877f12f507ee144839c83ef213447d88c483e329643228ae50c8507b62918a350dd507a62cc859b14dd079e3b2898d0f3500a6014813e83cb353c6a8878083c734c40008d3282db05b452c41df8c4e2b6c31241cd97462e940e3c4d914bd071661381611851070662185e5188906f662f8c61029b05343018a58837331440b88c52834f304c6088be7153a2fa206ac0d517f9002e0058c0d17fa06d400581cf03b230340d38bbd179a2f7c00581d9038630340d38c0f17ea2fdc5f38be917b62f2c0ef8bba836b2f4454d8bd2834f2ff45d98a8f1769002e0f181b903b22f3c0e78bc1039a2ec40e48ba1038e06d40de81c1038a069c0058ed51da62cc2005c00b167d069e0d38b4c838b07145ab41c183822d920dec1bd16e906d60da8b84838f071c5c941b983b2073c0e181c903962f8c5f28bd3179a2ef45df8bb5175a2e6c5c681e5037e06e45b68b6f16d22d740378b5a83cb2df42b58b7883c707640e781c317f22fec5f38be903ba2f7c5e68bbf03bf2eac5d18a8b174907765f48be717a22a5c5e941db83b62d640ad8b5a83b706e45ae41d9978605a45e241cf838607345d741c3839e07640e181bf03722dfc5c08b7916da2dbc5b48b5d00d62d6a0ecc1cb171d073e0e48b9c839b07340e581c7172107360e48b9e83972e1c0018b8883932e540af8b96838f06d40e18b82836b06f40da8b72837b07040de8b62838307140e08b54838b07140e38ed31da22cba0e3c00b167907160d38b4a838706d40df8b70836b06f40da8b60837b07040de8b52838307040e18ed11d9e2cb20e1c00b167507060d38b48837f06d40dc8b5e836b06f40da8b50837b06f40df8ecf1d9a2caa0dfc00b167106f60d38b46837306d45a781b9037a3b2c7648b26837b002c59a41b9834e2d0a0dac1b503723b347658b288373002c59b41b5968a069e5298b408017293c599400980122b6400541a580122b5c005419d80122b54005419780122b4c005417b80122b24005400780122ae40054005800a29fc0034171800a29f40034169800a29ec0034003800a29e40034001800229dc0014161800229d4001415f800229cc001415b800229c4001415794aa2944535414394a6293c534414194a22954533413f949e294c532413d80162934004413b8016292c0044139948a002a09bca25001504d650f800a826727140054131922e002a096c915001504a6489800a824f1e6400341218f2a001a08cc793000d045e3c88006822b1e3c00341138f1a001a088c789000d043e3a58002820f1d1400141058e86000a080c73d001503fe39d800a81fb1cdc00540fb8e6a002a079c5f7000d03c62fa800681df17cc00340ed8be2001a075c5ef000d03a62f5800681cf17a400340e58bce001a071c5bd000503862db800281bf16cc00140dd8b62000a06dc503000d0366280800681af13fc00340d389fa001a062c4fb000d030e27c8006818313dc00340bf89ea001a05ec4f3000d02ee2788006816f12f4001409d8972000a04dc4b5000502662598002812f12b400340958956001a049c4a9000d02462538006811f128c003408d8942001a045c49f000d022624e8006810f126c003407d88ce000a03dc465000501e6231800280eb1184001407188be000a037c45d000501ae22d800280d3001c22c800480cf001c22b800480cb001c22a800480c7001c229800480c3001c228800480bf001c227800480bb000c226800080b7000c225800080b3000c224800080a7000c2238000809b000c22280008093000c2218000808f002421b800a808b002421a800a80870024219800a80770024218800a807310b4004403784a20002019c24f000100c61268000805f091c004402d82720012015c119000100a608b8000804f0454000402580d60002011c05b000900860028027000d007e0028025000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12ee2a98a56897321c452f429f92020a7a095c5e514a604aa12bc00104ad12de4398a5e895f000c25744b58fba296a259c7db14b512c60b0811a895b05c42fd44ab82be01b2063c0c714ad03260648a568197032c52b40cf819e295a01ac15b00690ace1598a5a87370e6c5304395872a29821ccc39914c112a61cb8a60894f05842df42bb8576296a15bc2b714b512961ce8a6089471f5452d44a1834a290a24fc9e314c512764f38a6289370024524447f93be298a231c9e914c510be4f28a6287c32784531424787c2298a115c15f0981072e004842e8083010423f8a5a814b091c0528c1b183a304c60881a70396029460d8c110b22304a0e5ca5701f22ff46008bed039606d65e8852717a50296231822b17fa06d41158bfd0936118c05281cb17de2f54112843d039a081c0ed844f04062d9c5418b68893708ac5fe846314ae2fa45f680a5039506d65f38bed036a072a052cbd1014a2f4a24bc17d04660862248c8dd0a2e0802241c291052604fa201ca6314221a042014479918a2c54465446d991e19446484469869a04fa233c15b0f42124c234444f889e2dea115c22b1809110e2218e9a88cb110c74c44638456301a0e6c1cd174d10f621e8bb688c318f452c43c78fae296a1d9c3c7076629b222fcda505b2369a22eccdb0d82337222dcde7112a37a222cccdb0d8e337222bc7ab118d115668b872b1a29114e6748cdb156e3372228cda5103a369a20ec4ef01061aaa1d0ca5701922a4c063439394c20d5c188c3b904750ab614b841d02ad05ce0b98a5884770e6c5608392845f0a0c46540d19122223453740cd94ae034454080cc843b13b415641dd88e61f520ecc19b033204fa0e7c4ed0af507161888a62838729642f183a08383056c23441b98bb61aec35740d5908620fc0a040b991922c64462400b88a2114c0dc81c1039231040e2822f043a002c0e181cf03b2308c6088c2517a2077406a8bd317a2304c6088ba3174a02e42968a5681ab2eac5df80d517a6304c2ae8bb481ab2f345dd8bcb17c22fd406a8c08843b08745ed823b034e2fc2117c23b034e08bc5fa8c0b00163092229c1bd18d511466368c7a849306f463441c9849211441158c0b039208bc5fb4451984208ac6028bfd183e304c54f8c10845707245f98bf103ba072e0df8bd6839306fc10e8bdc837f08ac22884530392072c22781be88a707345d44451887a2ee2227cb7709322de2226cd23000e3492225cd5d000a357a224cd6b0f5635b2223ce13121a3852222ce6b135a39b2221ce9707e63a52220ceb7034a3ae211acebf00123b02117c21d17c208d421e81cf177908761178441039a0872220c43d177507365d181cd14ae01dc5d2443f857205043d388c4887b2ecc2778bb48877367c6d88db31b4a369c6cc8ac51b1d0af62f18715057910e62378550886f298c4f389e910aa0b720b4c15702d2050a21ac2670522095a219ca6310820f6a218c7a9059910b63b38876885711d431444278bb2190220ec7630fb91066283846f08d10bbe177881d14b5105e270857d01ae1ac2205ca590c7e102c04b815688272534586894e8823030406c857c881f21b452f440b94b20e84073863e88130bc41758142880f296439185dd0741100e53189df1636279a0fdca61076e07ea1f2c3e514c50fde52c80e501d618f21f9c9f907e6298a1fac57f079206062c5815682ff05fc0c0813e87b727d448d89e887b3155c52b43d7830201b21eac0a7015204fa1e9c35f06ba04fa1e8ca5f0ed2236442083cf93ea0f121e5ca5f10e62c3443a43c98afe02f42bd43c590de297a1e1c5a70b5229ba1dec98f131626244c681570b42168c53743bb9ca2264472943af914a22ac0ab43a5919a2bd44674131820204c453741b383662a240db43a18c7629621c8ca6107362b0c1ca438f91ea2404537438d946a215c29488c48713249c1a14387899615421c2c6650cc229ba1c1c6630cd229ba15cc85705710e063d1814086f71b243618a6e86ef190c570864086eb1b345374313920a0c4a1b8cc951951078666d81e119b90a8e2fe82a286cb17841b2436f95c616121b5ca6106a60edc1a1436990ee297a1b3c09b01be0502170c72309ce1a1417042c189860b0218fc8e3063d0d96508829906c725fc587898286c318141a3c5c70b7d0c4e3968312868b29841c98acb072d0d0e1c98a60867f02ec0618580867b39fc0cb8e808643238c190433b9566083a19ac79f11990cce4f18b0713d10cbe6e18dd2864b387c0bd8e20863b3a8418e432386a60f7a190c50b0f3e233458f82cc863f145c51a879f119106760ce8eaa863b0674754431b9316262453743198a16154a18ac99914dd0c4e5178a4886230fa455883de861b0c342c0430f84222abc106430d95c2160a185ca31141a1c7c52443098c4603ac31042e985d2296a183c97d164a2602182c50509810c0e2e681568603060c1f242ff8a2e28d446542fd8bfe1c2c17dc64b0c850be6325864f14dd0ba63f387f30fad0b9e52d87d516261f4a172c89b14dd0676752819d1d4d0b7e318862f05bd0b8e344868702810b8650885e30d550b4642982d085bf15ec577857c85bb1a14341814085b7295c37b85090aa10b5e288855085a321440a0417582ea2962166c50b0597240c46440ed81ae03b40ab42c98c762bfc31e42c7902e)) (q (ReplayFast.packedGroup 6 0x1aec2e24103982630440818109028518fe25381408c7b055c13f8773111518ee6ef8df08c6b37c46ff46339a7e17a46a04631846e18be0a5820c8c5b0edc252462b8aaa38cc30d86219c7a18767248e568c37156c131819d089e080c18e82508c331af40ab46178bfa18040a046159976333a234c46914c1184e53083b90bdd180e48486028c1b00040a0460389da12542bd40ef929203bc4a845fb8ed217e62518091096917de2c484e30b0117b62f68a608beb296c23d89a9094517ce274822a8be3295c26b8701097917be530814b068517b60a583c1068516fe37b85be8bd726f425445e98ed6297a2f3c8d711ca0c6a2e5c9bd0782201a2e4c1410b6e07022e2c5db0d65170627780810af516fe2ff86ea8b7b26f41db88068ac7298c20281c4821b0a5c3648562821704340858a6c8b7729644dd81c28b7311c40e045b78c1618240a045b594ae0ef42b9847509b1021627780850af516ce3ad876d097d16c61e4857f012a15ca205c23104310446403880b0222102a2d7c6070c0a05022d6c473038116ae15b8abb057516a605f80d70b01169e30283468abb297c3b4855c8b4b295c26985890509168e2918a5711ba134c2c486f7050916860ab82970eea20422cdc5cf02ad04664a781191291161e48e891f028115e63af84be855b0ab452d457789c21af42bac6b515fa1ac22b5c75d09e505fe48e856a823704fc0bf811a8ae726344c781568adf136c26041c7838e295a2b5c76109e511a61ca8aa909490f5e1a5846886b7048c258435986b60d6409f4083810601cc1eb4569807a053c01a45678a3608aa2b2c923124a05022b1c2c70d860a5a2b0c8df14bd157e6f98ddb1b8e372a2aeca5f11b20f12232cdc91bb911366e48dd8889736a46de44499afe3652126cd7f1b35081e103824c888f338467a444599c233ea129c2531995110665b8cca887b32dc668424b849632a2212cc71191110366388c8285e30bac2268ce285d7094c2258ccc84a7094c2248cb884a7092c2228caa849706f41298c96837b06f41258c84837b08fc0de8c7282d30bc4411882905d605a21b2c059009a0d92160c15f09ba0b021b0c161124a1a1c1b0425d8e621a32097c40d025d015e2128056837f06fc12e41db837e30040ed8441183108fe0df823f087a300a221c44708850cf619e84648ab7111c23245599c9e39722abce4f1cb515567268e5a8aa738d472145519c6a39022a7ce0304bd152e6f28df68a93378c6fb453d9bca37d229dcde31be914de6e18dd48a6b37146e945339b4236d2296cda31b69141e6d08db68a0b368c6db450383ca362a0f1cd0103c5140668181e289ff336467644fd99ae33b227dccd919dd13e66588cc28017002c650425d980208fa0dfc25d037e2f6212ecbd517dd08d6757823484a33ab411a42499d5e3aca101cead1d6502960528c8a801702940058c8c8393080c63a40a589f2092412e8251014a072461f44f9840631e223ec20318ed08d67588234833b3a8c0ce44439d26110a232ce91088511567478464889f3a34232433d9cd20cf2223ce670679098e731826284c33984130425f9c22097a12cce0f04b10c967068325088e3862192c3251c4907966a681e484ab352c12a424f9a92093a126cd450499078e68981e28483344412042259a1e0892103cd0b040d1136664844b996a112665384459926094e640824b837a31ba11fcc1703b506f622081bd04a6092c61c8c15047d06f60de8c6288832ffc21ecbd517d507365b481cc84cb2d9c0e6423584ca08d42208ebc846b08d4762426584ca10f42208eba887b08d4761433d867a39f42228e72867b0cf4743426384c639ec2228e7084c70cf4742426184c239e42228e6e84c30cf4741425f84be111c70e425f864a38a212cc259088e386a12cc3251c4d079612c825f03ca356a12fc44b1ad109662248d7684ab095412c81e51ab109662258d6684ab11246ba424f849e09540f28d5684ab112c6b2424f889235ca126c24d049e07946aa424f8896358a126c4491ae1078e0f1824d08aa3482126c44d1a5d0906131824108aa347a120c44d1a590896130822508aa3472112c44d1a55081e12f820708aa346a103c44d1a51080e1018259014a30f41274203837a319a0edc1db04aa09341208c3a83b706f463241cd844a10f40e6820703b6080c227404188fa010452b44f79cea26f473b44f59c12381c46f8a5e8447087c1118438873b2964389857f020218f2139ca63080209ca1cbca63080a09ca014ca61146e0e5c1ce81530051046e0b081470246046a279c0010f4e1dec3aa44c182be131c260442d94be2274216442794b21924213406d82be01cc0364435800210d2215c64d085510660ad841889e3297c3b589f510e10d1e0b0834687b7057c041806c87af057c1eb43c387b6298a1dec98913160f0c1de438782c20514092811a8627295c28783868013002418942a385462962182c15f06090c2e004830a84871cac12142f794c60bdc13a42a1843e0a820f3c00503cd09e60b08278847708ec53044d994ae154c573827c89ab231c57988ce87d3083c553821287c7298c1f48ab507c50bf617e8a5889a318fc52c43e787ce298a1efc3df14c5001e003873e899f190452c44c58c86296225fc0010ea9065e0cb89c6885300143cd41a5834a10a225ec55114ad) (q (ReplayFast.packedGroup 6 0x15aa2b4c28f0ad117ce42785f28ffb208c204882902e11c3642a870c88cf11cc2334399873229822d5c5ab14b505fe41f817e8fe310841f989cd07c9109613284248fdb237428588ca8fbb108c530411993ea04623edca13085d1f6653183d3048d1cfe16e873e8faf0f4c12b47d593ea298a2dfc7150d0216fa3e9c76914b51f463d5827b0f12233228cca631076283c35040ab919a0e9410885190156295a3e7ca6104f61f361d3839484b337fc12c4035809e00d23e0c221043629b2058c0a3016209ac52b426986b209a23ddc49302211ee64c6877712fd1ede0898156860b132c18247b58c9a133a067c0cf152a031a1a8c34f06a204fa135c8dd04d51ece05680af027d0c9619285508f6335ec6c142ef85da0bbc53647af91ba232a3d6c7a70f521e723a3cded05e31d1c6fe82f088af0a243c484568f47295c1428adb07b11a36326868c8f3b19fc33e81408943280425046358c6a0962177cda505de369a3cdc761097d0bb66d38da505da1e662288a5a8f2f36945628da68f2b211452f43818f4a0e023c9ca63048e2b1c1f34791892a202a3c7c9030af51b4628884c90cde1b423c6ccc708ba333c67240f994ae2fa407c478b84c618863a286208f13236452d46c78d8e297a230ca590bb226ec2308b01099d1e1e2e689488f0b212c42781408da3213c275822a88b3336c66e84590da229ba3bcc153001a0a3c01e877888a733ac2298cc7199d1e0e10a8a9504191bbe42086ee8ef304fc1ea80348ee7124c300877188de07023b7c67b0caa055a233c60108cd1d2e3a588c48ed70e9c52d4765810212aa3afcdf11cae37fc72482590ebb1d1471e475b89a6055a294c52b0a5205023acc5d3128d1d5e26587558ec205020bdc17b14dd1d4e4c28afb12fd12de4fa891b0ea1071e52f84b7098101de03b81c68ea3252c57b89508e9f1a0450889ea8007000c19481428e9b07dc47d874b8f5210fa386c9230af31e8c2bc45f99b1e36b46d784511af6112225ac4b50bf204840ab45f38a3a17ca325ca590e26192a13aca63032a09d20c0c58903011b6e2bf8ae90b051b063cf88e3119103de24a857e81eb03d407b8a6c8c3726b44d484a90512296a119c72b046616022acc423083e0f8207cc1a7047e03e45fe42bb8a3e181c24785ac8567296c1598ac10575153e4818523118905c60b881568a97297c36084b889ef13dc72585590e1a186a27ac4f709ea1b6c6d98dc11b5a152a23ec4f70c35110e27b8442864b13d42a7426189ee0982178c4f506490996132847c840f18cc103424f8c66093a0e6c265039a0bc467d42558c660952281c6330a05072613281c8814b0994052425384ca073412942eb84ca07341754749839a09941788cf4849709940e6824a837b09940e681bc847f09940e6823e834f09940e681a689f3002c27c455b89ee156a19ec4f70679098e27b82628aa71b6c2a945518db6154212cc4f504b1097e27a8e0504bd1d1e36d8e308e8b1b6c71945138a1e144c0a042a184660a820a4c51d10ae23120a2c145029204fa39dc15102a604fa1ccc399155612921fac063090e0fd2215c42b08ea193439d474382ae15cc3ba89808e8326f41a1473f94221a864fa86a08e7b18a439dcaf70c4505a66d281691b4d1ce653083c1029e0d0a363c8dd0d8d1cde24a89bb100d1cd666d81ef19b91cce5318681142611fa398c21f07d10c06531840506011646609859118211cbe2b9891b06c51c9e48d8573129d1c8621188ca8daf159436b81408e3b052c11882148e1b0eec72b470b8ece055a381c2330146084a37ec1cd04ca06f41b8824b08da31fa37cc395159e12a216ac56111990b4e16982d514d91bbe46c88c68903120423581c08ddb117c6cc8d791b0506ce1f8818903651b863568b030d5506fe38b867f037d1b5e4fa87611291002e1328c6d0dae002a36dce2b124238b2132cc350ba630da0e6c1cd0082099236bc1c901491b4e28e84e704551b3e1db839e882f148424685ac8557138420b86ab091e0aaa07ccc1301f23042089c113130501be04c806f02811b3628e85210281190e52f864314b51b26037806b0af502262c080890af516362c6858f14dd1b1e26b83c48d832b9c1b446bf82ae12241fa46bd8b1213842c046b989ce0c1235bc14b046e0c3a134c26904ad0b261648a588d0f296432485d908c1044e089897a8b2b16542c98a6e88231a1c20841f194b219242eb81f0855b296c14b82ac8a9736fc6e88ddf0a951a9e52d829702ae1d9425a46a19236127a34eca110211190632084b48d3326f4405462f846218ba347c0bf01ae15f2346c64902ad192e32584d08d131d6425f4687818602ec2be4179991e05e4648467b99b61b2c66e41db88da31fc20641bf89ce1aaa0d3c1bf034e076a33ccd831b3119a6647865f192119962738140865b379c1968de881e729642ec898301e61312331ce391c8d022e52c81c30bc6022a330cccf0cb332cc65d465787e20faa32accdb0d9e33721d7cde7075e37a225bc0c1017612da329c0db018a12da074c6b101d21aaa1e6c36901a60f120c9c3cd14b106460c88193027d19160c28187027d18ae244880a843b284c276821d01d21ac2045c08b0989152e2a5855f0a9e37fc2a882590c55190e3b184b502420da2156c157055a1d8c320cadf0965104620884b68213) (ReplayFast.packedGroup 6 0x7ac66e412b848604ac097824492a706041fa848715d616124a5c573130a0d8c3ba89478bb6055a4a2c5db06c50d1e2f083468ca709bc329815682f705ec53649439bce0c9c6f449418cde1ae2363c7610d8d24fe4118156922320dc47d88cc920f09c421a444f889e0c72448c8dd106e142c47f88cc8dfb20dc47f87ec88772244488843a89ef244427b44f59122244427a41b5920e06d437e447d922211f2225c891089507360da8907039914de4488536865f22441974253836a241c12942eb836a241c1754749836a241c3a441bd836a06f20d3c1b5034d0dc6483837089f3241c27c400b920e002c6588cc4833b24440ce431d92220c7249dc8911b7d24d64838cae925b241c656492b912237021b7c36f0b0124a6484848f100d24663bf8984917721fc42c47bb8bb2263c45246198d761862377c1e1198d037e52f876901be050406a809b0ab9037e06f80e31291199653181c5031a09c2305c94b10ce1b4a304cce7196611022a7c9f514bd111624a83c90221092e48381b518da092a20bc44504490496481889c821f082c0878a5914c2246430987ab024a298c51a852504120ee411d8a5b0dde297a092c20903fe043c05480a7040a082c2928125146a02a4053835914b2298430983b90f5608ec52d86ef14bd0cde24c816c824b0d642008a5907be0f9c139862107e604941c38a5f0ba62984309839307721eac52d8173073624a446c83ab0db21b9c31387690cbe23b41e684b4821f043c530419387e60db43b48950821f043c48c80a9040a082c104852503260584139854f066d064e051871b1206149424a857b09ce240c104820b040a029c0548919021e064c47c8903021e24641058209146a214411d841714b5153e3d58342866f28d448180b914bd064e5318401103e188452f823b113a296a087c0a30e36240c29284950af6064c373860b0c12139c47c81410b7a043c2a7419383260ee41db8903092a15ec1e487bb11761e9c33240f7920603da0e5c3370395199620386649253236437784d50f2a0f7a493c4e711f124661ab835507a9245e1e488ba922b1da447649139b1e1e5a488ce9d14363a7a229ccd508a507be1428add04f907ae0f781eb0285243e0c484fe920f328c0c58ca491fb1d7472448f98f4e1ea40a048f7931a2542223c447040d0f6e09f83d504e20f6a47ac5150f521dca479c98d0ea123c63ba880c847f0eac25440f9836a08fc07c48a7997a333c45346758e0e3672339c6730cea0502089c5e3022626ea477c34909fd103e52f840f163212e211fc591047d12ce52d84710f4a238c25948ed94be23641b448eb82be050220bc7a5082d239e276888a91bf03d4085857e91a3052c20548cf80ee12e23abca5f0a961d5c1e5438786b20e1a452c9811622260a194c5730b9a104a0b8c329114a05c2204cda50812369a463c22519ca33e23fecda50d871ff46d345538d8612b2112c5530449081e2a982068483154c12045018aa614020f1c55303c522f64f6858c82e305c40a1476b8f3e1dac5304699876e1a621c2c3850c3d22ee48181109173062410f882a9167107c4564621908a297a190c9030641127e53189fb1076127a29ac3c1068910ee6c18d9f087614146e085351b9e14ec6ef83251be2155412c862108f9218e0c782f5010201b2430c45b1bad1966674845308ba19623dac0d310c6218425a448b94b2122c3da48b187560e9c20948ad8e3a2a5431748a190ca2c8445047bb94b21ea43dd48a98e2a1e740a085dd0d69199e6478667192120a66d288291b4d229e0f08ce48a630eac1d389468a5f14c4297873c8c071c8c30141a587de0692432c86510c6251a451c7a90926201a450c86510c625221d5c3ab1356296a44fc97b164225f244ec8d90f3e0e92447c6cd02821e94466452b91b2225a140ca35009a0124295874c816b0a0452f405780ae02d23adc00502ad0a063ad82809067297c4478832910b013402c85fd0b8e1774442489b946a1d3a44bc8fb066920be290882e87b3295c1ec8adb0b49154e68382291a0902962a980a5112a321a052c0a5193922566478c9118fe2ab463e48919b7636e44228a5e910b159431f48838ba21da443cc94710ef2c844a448758126055a439c5970b3a055a438c9bd068521be4de83b7130521b63958717061d21ae247814090b713b4044463394c6246c319462d86a618b228fc94b1616253a28dc51b0a3e050242cc4cb04550cee4bc8e4484230cec1084853942e126a428c52705722312425ca59092a20c2205c17d0815211e38b85090b0108c639582310d6120e628486ea906b087c1ea820e85cb225c17246498c92173431348338ece152a1ecc3d914ad20c652c872303850f66269858907b11c2e4fa85730e4e12dc2e6870a904b2104412482f909a23fc462482d99b607ac66e482b841e2a6410a482593ea18ca27fca6307e21e4a27dc4ff09f6336c66e8cd3156e331a40fc41f07a60f7a40ec4bb018612f2405c21f031208623a2ca5913760a8a319ca6307c22c1423145518aa2108c5304551946a083a12fc095011a160a12ac25f04a9093e12f8550844b08941274553814a327a12ac7450aa5079612a863303ca3632400c2551b111c1e12a8d86832727040c9422984521c1c52b4269802a09a220bc601082d0fd603083f48d431a84531456b907e)))) (q (q (ReplayFast.packedGroup 6 0xad643483c114e617ba0c1c183080a0ad2434c8ed006e2b441af8a7a8d8705fc2d387170a46056c025879d0282139c3c785670ff60e922b3c56f0ace022443485730ea10ffe4c4898b0d85072e1ff81ca91db148c5488a950f560a2422b8a5b14722a5c4d488ec952f06340c7848291db296c46c85e90f2613fc1f988ed0aba293c2e688a0952b107c1e085ee952723641c088cc834b0ea40d241db884a27440ed892c839f1c5c0e74a919082291253dc14b14f52a1620f80a315092a3e0a68342951b0f0439c8a8906852a2e52b85170dee168c4a085729513051c09f4a8785060f32542c14b046e202a414c42f164a0f82411ca631236100a283cd8f0a66141c6d28da71052367441187070ede2a0e67282409503261457e89808ebf36743af4a7f887620b420b45cf80c2173c15e475f9bae1d7a53ec71712ad29ee1ea880a94f3247c2f0898288ef11dc25d4543891e07042a186da94ef36c429b4a7588a235ea3afca5b1af211446c18db10a6e1d7a539c41f1082298a3e9c7d3094529c63b487de922f0d243e7440794b21c542918495080e249c48b4a6d80be0eba24fca630ce2127a535cdcb05de1372534c6451069094e24a878e846b094c20b419d833a08d2533c8dd0a162442532c8dd132529760cf8cda94ab139c2bd4a538efe242439b4a51892a0f22527c3cd096a0da2112c0610449293614b85a109120a7248bca590e36240c48b4a4b900236723b2c2710ec929261e98226948f057c1e94905863629bc4cf894c8c7f16dc31f48539466241442945798b0e15e40a04a4593ea226a0f7ca570de207ba30cc5270c31264e285899294870fcc4fa87928c33240c46642bd8cd6186434a40f38b86129a045ca590e360af42f1808b142213840794a4187e627d412349199422256c38b86b912ad094650789188407080c1284a3d8bc624aa518c4170875256e4ad89e294571e8402583d2924f249c3c74a2789960f12512c4010cca09ca452c7bb11fe229411285f70ae51e363c689c090e7304c4398c1086f30dfc1bc83de9447069c2064a219b6224d24d8cc13021630424d7c3f91361226e48d889a933723ec44e492b94321dfc44f432b996632ec21e832a910b37846f8420799660bac22386ef040d143e287899a89a3121c268438787aa1bf452b41998332004c1c3477980ba1a0c44245018022003c3bc41e58a0207920f1c1e303c9140e28085028493078c281419d833a0922101c19d040514de495853692fb24ac6e849359256373a052c0a51269090667f8240925b326c496444b8306112a1edc19107b5207e40f8a62920f241c5314979907a25e24a0c9af14ad091648e82448143028452f43fd87fa298a0c9c9ab032518b63168a6084d300441344825904a298a345c18b0d15133642184cc90c713244a047a1813e218a15dc7a10575169e33e891f0bc2169a02ac49900a9229e4538608858f25f44cc82c6943f124c0e149e9890e15fa081cc13182227a40814a1d914a03742094749931e175445246fb87e2091a0f7ca57077a15cc26981ee840f1d2410346f18df61bc418d4a138cd61baa4a9cce5082d18d66f08634885309fc2b9842902ad08960318952839b07341124a038a2214540a049fd80ea05024fcc371087927ce274830c88531ddc3b3842893df1174672408186720202084c5770212055a4f4c00510e5279e4c68775130927961fa81568b37166c20949e380d2018c033874293c3282c2c6493f9b4a369c414893e92771dec39b479789121b6a047c08f097917e649d87970bf10cae30481e119c90c9e6f38de9064e0cac536475f9b1e11443af490f921e298a0b5cc7f02d631f24efccfd048122de45b841093ab10840c4882a93a3326449649cb855e22aa337c3ed07d5020617a8080899b133433748ab84e209a409f44dd9b5a24ea260c4dd09811b0e0f485728cf7236426a466f8cde1b4a150c0a305410206040831689eb19fc0dd443b9b3a14141978d7b1bae360c21d8d991bce37a427a88ab1b4a3674282832f1af6296c6eb8d830876366419686c309e911f6416867b0007375c0b480031b6214ec49583251b9e15546ef847c8ffb0dc465e445586e211020b8cde71bd20cb40b841eb89c207aa18ec4550639112e20287b6889311243fe844a82e322ac0b849c79bb627166d6893b1b95270e09780050edd1d7e6cc84f48c1332f4304447d8ebe11f2304ccc70f1a333c30449c199f208924dfc26704ad241e1fd83ed07c91ede1a8865681e703cc3db461d8aaa1d7430e847c81431da44fa83cc8097012c05085688663146c0a0848f0381089e483813e834b089c19881a4892f028c10f849687fb0ff44d8c3ed07cd268e224844a8cdb19b433781408e8b296424a87448edb071c4d146898eda1a224d7c4750b1613624d1c26f02ad264635c8990933b08b410d8214933719fc4bc49978e561e0a4adcafd12b526562e984129327240c466499192b6255a047c08f0509261e46e84bc92f313ac42c496784fe134c1e54961813605024afc5e50ba612c2485c95d08251c760be871c8937242c24d495b80c6019c4a549578d7a1afa4aac0630d7d000e6f38de9065a000c1d746b980c201944a541bb89961ae20dbc4b1037606da2c2c76711ed09163b0877b097d090e41980b483d7019c03281810b0a2b8c35e412f99b6) (ReplayFast.packedGroup 6 0x6de55981b68b5b0e042d643e3809a0f8a01ac0110069173e03485ce935f2894531449d8dee1272362c13b0d89159e2b38a60922b26bc531483d922a297a199c33314c51b4e42b86d2828b0bcc0a2450f907a143a0ccc00f0331007600e801902f1130e2b981570eee1d4a251c4c30945147e2e1851e930717a452f83c5031229021e7c5e9079e297a324c6f70c91257e4a7895f13052a9652b86f7011d2a8e0c58a1b13a60f7a550c5890f4507ce4d0858c836f07cc0fc81b6917b27c445e4a9f8b9a077a54ec495059117d62fa8a568b6b1bfc2da4a9b8e760d0a414c82914c527f63d58a1492c3162405d85828f9f0d2c3e7476b8f561dac23440e381c6258224ec2290e390dc6033849c81c303844fe41778f920a5c3e1881c82072fa452b8bfd06e206d46478c910cd205dc08146778b9a1c9a24ec18102ae138c2c142b78cee27dc24e417380820ada011c173004605b254bc523151b240c05c47db8dee17fc21546498bfe1922399c84d0fb62c8c3994a4594c20e4c1aa813e947b07643d98630828f29840a3835f047528ae53083a7069211a23ebc7d7027d23ce51a88f290a71c5c4db8852932717444fb894e8f0f1eac4c941278f0e049c4a842798b8e09e250aca6107560e52369c6850da5284e531867114220a6a4f7c9bb113d25ee4f7832a896b297c52d88d913ea26a448a80a10969245e6f782f089e70a640a082b909e523ce42084908e331c6414f463f8e2e1b8221ac9bd076e0f044bd85df14b10f8e2ef863e830721040c18a6286b3298c200835907c505161ae8434806b051401a48779976335432c4651937628f20bbc65102ee29622d6c1410d9a16b2434c57307fe12242bf47d3876212a23afcd8f10021d7a3d3c90909c6222a381ca5711d20c4a377c7090d661b16362810c89bf29841a083b90735128e26f822a82f3323c648846d14b205e443b4187830e1cc2250c91714c1125e10f817d0e05115e3d3852885d7236c25041cd81f2099464389d1081a0dc41958cb305d60734377841688071cec24b4399905a040a100c52311e5032610082890192148c22b8a5b0ed226a42d384a285b7296c4d487d2840321a406482011242100a100c2db0782080452d83a7073108064348a631082032429188d90401060e42288410305135646c838109a921a616d834910d1266e41b899a8c6f1cac31b48f38e2e284a434c41f0bd920e63b388f290471c5c340883881cf039c44f44bd83021e8a16dc2db0192208a16dc41f10d20b6c52b89210192145c2d384bd092123b64208a4491430cbc29d4869878217ba20ac4cb0f450b6e20f890305b6105451587170a46169c06480b90ff6249a20ac3c102960d0a0d2c4150349219e2e3891f1291159e00980170acd126e50a849a8acf0d7c54642db94b6089c09242478b9a263c20940c994720f04064814b0c35032612388bf0b4e159c12385a70192057c47c40c9946a298c064824705b60f4c02785008acf295c27a88f886530ca421442db94b61e7a123c9030ace181c51a8a6301920d742b3815b06be09c416d83a511ba295c1e988d914b628ac2d3886709de0f54123486780a6012438b86c90661159e16d83a511b228d453180c914b6237452b8a2b0692248457a817f0e2e169c0a0879d09ce1b4c433856685b7032451a8a630692169c06a815b07a6210c41f85af12422bd424082db0f4228d40648a63108620fc2d785a701aa21141ae815b07a60d7c43484ef07aa091a434c7170d920cc225ec843107e16bc06a8b1914ae1bdc049846f11da217425e42db8b460b6c548422794b61da443440c9946a298c51c80c9044e13fc51c83c1153628d45318a3911b21da44d48a9d0f560a2454b8a430b4e128c54c83690aba17344504a9d94720f042f74a9b94b60a242f74227831e2a5c0c68739044d2a662518a4e952b1a3432347898f560a243c483a4896b296c3b489f50fa612d423985650f0d17ee2fd8a5a910728144414a918ae6253c2c28302910726a44414a8b91d211ec17340c981922a2c41148398dee20e2162c9a90b8e24941624a8b819228d453147db94c61a043ed487782ee050a0eeca5b0f4a0772298c8770a612a2648188f9017129ee0a78a888c83190452d46378bca18dc0b64a7387a60e7a4d7c353135d291e63681da929b397c13148ed91ba0354237881d097a15cc42f8750812711d426c80930e7917d62da83bd09a61e8a123c18f00d9032620f8a910192091c019834909fe0bd454b8a8c848f0fc41a4841f0312091a284c5cd131e2532064c0c914ae17a446e85f5083e14222fac7ab051217d2284c0c90bda248448185e914ae23742d38a8b0ea20b6c27a8509119a23e2361c4ed04fe1ddc50c888a85b7295c46e80d510be0b6a1b3c8f90b5e0504237833085b711bc16d42b592920d9c1e240c992060ad406488450e56148c36185a701aa056c1e9818f00e607fc25585c1091d1b0e06485e90782107c0a585a70c3608ec25140c9920629cc56888ed05120ad42f483c10296087c0ff84a9054a0aa41a489210d86291c1e983a500e623740644a478692169c49086c3148e23e2539c8ed083e0a242f648ed94b6227448142b5856a2b4401b835f14f521a652d89a90b4e128e52d8b19108603541c081dc856b21a458c85e9056a1eac1448a5b1352128c23985a701a9)) (q (ReplayFast.packedGroup 6 0x28c52b88dd14bd00ae530877f11f6283c4268813053a26f44dd823b14b208dc028816d02de1adc2f2837d01461ee41b18a57131e262c1de85e711ae0e0c37f84af04fa034c0ab4027804e213450788fb0efe05f40118075058606445308155146e28a4517807b14b61ea402980490c2e29642e5839b09520a24403880f136604a402a802b15ee183c27686db0082222c12f83ff0242015c0ab402b825228d45308155146e28a45178a0f09da1b6c189825f0056295a02bc37b095901560948a37145228bc47d8a0f109a137c3bf82c309da1b6c445857b04be048407d815714de176c4cc8362808328dc51a8a29145e283c42684ed0db60c4c2ed888b14ae04840c0402b917a00aa013c19114c201ec52d8ac1146e28d401180750f521dfc47d817d074e0eac5148a2f008223ec0be8191146a008c03a8053009201ec52d8a610c2e29641848155146e0c3c56087a90efe172c2f783a70756213450782c300e228a4517815b004e295c02a817d11f613b412f4055805613b436d888b117a048409981570b9a151430f4041902626cc4268a0f11f61dfc16184ed0db6222c2bd812d01f60c545378a57113204d42c5867702ad00ae2b987510e4e04541814027825223ec50781f7104e0c4a011ca610ac205f403d8a5b0f521dfc47d884d00820a040be88fb05420afc011819114c2052c51b807b14b60a0456082bf07360a84146817d046e028c3d98a57004e0b92011c48f06120644530807b14b60a243d48a53146a052c51b8ac10736056c093802702da004c01580270f06008c059805700a9049e03d8a6114b61ea4247828d07aa106452b404194b2124c4dd81c1100e204c020828901220b640b985ab05660eac2f4846f14ae087c09383a10c05049e03b854f119e12e409343098e5613b42bd42e58f5211bc47a833703810afe03d8a5b14c20a0414487a90efe26f449442a180f6296c0c88a6105020a240a58a370f521dfc1508191146a28dc03d8a5b14c20a04144814b145228bc0be87a90efe23ec50786b7091e24a40e0880f0db626cc09485410626295a150c23b137a24a2140c19114c228d451b8a29145e05f403d8a5b0f521dfc47d884d02b6123c0e085cb0bde11bc2358a5703ee1adc530814b0efe283c16182a10ae626140c38a4483ef29840a5877f11f6283c42680a3014e0b0c5228573130a0c5409686da832305f402680490e9905ce52d88071026070416c817282fb014c02686cc80f7014c02686cd02fa0a0403d89bb14b208dc4268a610296064452b80a30f5207dc51b830e80f71ea4417807b109a23ec530819114ae05f414087a90efe283c5178a29146e0b940a58a590926204c2dd842710320afa172c0a305ca028c35b42e594b2124c2dd872b061d0afe387829709ca0b94445407b909a29840be82810322295c05187a900f607dc51b84670d6e2962158c0a30c62180452c419191c6145444b40d381a602ec445417d85021ea43bf88fb141e21340ad80530092013441786cd0642223c2478a2f145228dc52b88d514c20b0c15889bd137626cc52c814b062a05f40a582bf05220644276888b0af61cac38886370f0629bc0c581370d5d05f64078297071e05f445642b194c2123c3bf8a0f02b624a440988190f8a1ef43e181c102aa0a5c15884670712296414885db03220c221c4c345071214221c7c5db06110c5653089bb14b2052c4d989bd11f6283c3a08389062713b42bd872b0e221e0c537818b07ba27b414d430986f613b42bd86af0e56062c3c14191832222b2163c5e5029617bc1c4837d03f90b0e3d384e301b2160a158c807078216f452c85d9073a0c5418342a1937629640a584ed0af61cac1874227892e2aac15041ef81d6295c3cf88e908f626a4538418384f628aa0bbca630692107c4874101943610042f0836281d7295c4798a63083e0c2407587cb044d03ae52b851711d2205c40d851f11e6298c3cf8491074a28b43f487e5058e03ac1a981ef13022bf44c240eb858e295c2488a2d0f3e23a41d2830901d61e7c52b88e9074a1fac24885170ddd03ae37b856b0f921efc40c881710361e7c52b851711d205dc18984bb028204042b587eb14ae147c4798a6309fe060c0c582c30cca128452c846101d60f8a080c2b109b2170c08089ff071d0b1e3cf8a5711d20e943f584910a2e0c243778a5709221b6416346ef8dce16e2163ca5711d21f24189858685871f943f485db1436100437782c6830723cc53183f1030610141618a3909210c260bf8a5708f60c22311ca1b0802227a28fc5171466240436043098f3e295c28b86f70e0616bc52b88e9103a0c2431182970e721d8c3ef44d982fe295c28b88e90e06207428f8140871f24141c78a3311910ac60bf8a570a2e267c4d288e90e060ac426c881d02ee05042b985c30baa147c25689ff10be03fc1c783a489431e7c3b48aad14c2053c007800d14ae23a437b89a905b61c0c3ef84a11552091c14b84d305611ce626c881d10e90a4e53082930e712abe53083b906a60e6a28fc2970ae6147a556c41f14c12aa60ad8586954f03245304a9994c20d5c1a144bd94ae237426584bc8df71bec53140c181b6030435644b994be017c032827f107612e2520c50b11fe0c322e4c141091a172251dc0a518da0722286ca61084628ea059ca570a1a02ca512ca9914bd) (q (ReplayFast.packedGroup 6 0x9c39b88110e2e10143118c7f148e205466385db1982334c2d0887309f6196427085a90a0615d42998655198e28ec6608cd319d219ac6598cbb199e33941208bfd0ebe105c22086e3049607ac5f4412194c6298411d83430736296c3d583ab0e6e1c5c0908499091205b42f280e51436075456381bf0b0e25fc2b984e10b52034a090c29d102a1e4c1f9871702e615ec2d884e70262161c2bc8141020e03ba072c3df14be211444e409794c2123c3d485cb04760aec52d408794c2082c10482050a4a025c05480a3010e0d0c3a080e50242043c0518525123a07ba090c2850242123c3d485ca824305043ce812114bd0a16098898d131e29f20f7c71701c22a02090c84303750396104820b010e025c0878741014614940724087812e029c530820b041214943d5808703de0c7c1c68a3514b6231411d827b10aa172c0b0886a810f025c08780a30f5629841058209040a14940438a5b047626f42e58811091e1224090806714f904860ab8121022a03944ad87930b0e0fcc27388470a7e103a0f7c98f014602a410582050a4a04c40f7848f0a861b6c3738547119107be0f780d514bd07be30c88dd14bd04c65318161123e09c408083de810f028c10582090a4a1b0436f86bd149a26f404340e1931a04c204bc25f0416082410281ff0a4a07d404b81ef0e2e29844de83b901ca03842f0891f1302278c09840e181c2297a0f7ca610476296c0f78a5e8263263c4ab40e59236246204bca6104be082c104820503fe14940fa80af01ca0c7c51a8a5b047626f41dc8a110e32246c44f8a810bc2262c04b86f705fe1d3c3a588e511ae24e449982c10262252a072ca5f14c20a1453189bd01c205842f0827101c90a1611d81ef14b504c623a8384812f0ee44de8a11113e178448d8a810e3228d434082b9012e1ea438485e71191039631183de81c329841dc89bd0f260fcc07388dd01c2298442180d511f2123c2e540e18dee124405586e7145a28cc4fe87a911f21d5c04984cb038e2a4413783c5050a055c49885db0c4e227c32e8a0b0261025e51a82b910ae21543d485cb1192038446b80e4810f298411d83430736296c3d583ab11c60a5c353880f010e0f1a020c4890081024624482e510121b7436a8091012e1cf2172c063091205cc40442c3906e297a072c6f10dd502c647d8a5f05ca028c52b88dd106e0394161820b040a149405886e70db2024c521824285cb297c41b80e50a4a1c5c27688ff011209fc50c888b0efd0b6e530878906d50236046881085b3246c4f342cb8a8214e41e540e594be23ec072852501ce1c5c2768a1901d1039e37287ad017103963bf8a1901ca295c161820b0412039c11d89bd021e176c44f40e794b6266c52f40e58586082c104820501ca0fcc073898f0596296c11d89bd0f262c8c12842cb9336297a072c0e501cf0b0c1058a5f01ce082c1618a5f0412299c4fe864881cf296430987ab14cd0396072825f131e0b0c105820901ce170c47c8a6714bd039e07387ab14ce297a073ca15129e247c47c8a6714bd03963bf82c304160824292815f11f6213c16c82db0596298437b80e701ca227c3a087d114bd0b6e2ec89ee81cf0b2c53088fb05b2213c47d815f0586082c104852514be1dfc533826b0fa227f4373874101ce189a16cc84f009201642928a5f11ba09ac3ab86e511750b2e3bf8a590586082c10482050a4a05841ad85d30dee23ec52f8a6704d6237441b87ab13fa1ea447c86e50dce1d5c3a088590c4e21fc07340f38baa03ca163c7bb14b10b0e50c8525058e23fc0e78717058e2984165835d06be23fc1ea8a5706a60b0c490820903fe14942fb877f091215cc4bf89850bca0afa165ca63146a1ccc53142c794c202bc05683d314c628d439942c394b224842928a6105860b1c37286df0596298c1ae835f07aa1ecc52b822511fe28b451985f705b2016402e85df07c622942e189b502ae1ee4504858d1112290216cca1914c20b2c531835f06ba1ecc2928a59058e1b7c1ea8a57044a23fc2fb857312420b0c37386e50ea61df43bb82d9091a1e14246814109d20c1452f42d994b21a3413b42cb946a0b1e53082c714c21ccc1ae835f070e297a163ca6306ba0d7c1c38a5e85870d4c5318a350e650afe24c89bd0c7205b2159c3c10c35097e12f8a6106960d341ea8a570692298c4798a5e84bf0acc12f87ab146a2a5c52f42b3841608143c983f114c50a864de839a852b0e9c367425f84be297a140c79f059509f63e68a6084bf082c102825f14c20e9c52d8125108a210437d425f841608241ca41f7851217fc52c83c1151d064638d852304a505f60a6834282e70f242bf809502ad05be144853482ab0d4409f8271026b096c4df413388020a52093c401064502fe35980bf0d5503ee29189030791034e35a8aa30d5902ce5458a5a80f711cc16d4075935a14c2038c9b90615015e52c84870c9a09da02ac63f132e1b82023ca61090617b201ec4e51126222a01ac0a9007a00d2022c047008a0ecc0e5404190360a72015c8a719ca0e641254027903618aa011c84d11f61ea40be88cd1236064451a8a61146e1ea43bf88fb004601d401380410f5201ec52d817d032228bc5148a35146e008c038807514c20554013802b11f60a243f7860114c21dfc52c85cb046e0144163816c8083201c4dd8a590d6e) (ReplayFast.packedGroup 6 0x25042d181568247237452f40f394b61e7c36088e301561b9c36c80e1028211c42dc881d0fce121417484b3125e252a070c84314bd02165308a63000a082c10481ff0a4a07d43ba80850f5200143f9877b0eea14943ce813d0c0a00aa042c0e112420d7c1ae83d5010a297a070c0050ef62c3c3ba80250262082c102852507be09d450d871701c229f453c85db037e05042478a5f15121b9c20c408591ba02e405586e50dce1b7c36c85a50d7e03cc06a848f083100965308a6314b20014105820903fe14940fa8025158e0bcc52f862111ba232c05586e50dce1b7c36c87750fe6024c042813d14c6082c104820503fe02bc3d983d302461e4c1ad81a103ad024e00287f30eea297c46e825f041608241028525027a028c05787b307a6058452189fd11f2024c26581c7078a055c54889310bb625ac31380f10d6504f653e802b0bb6170c48f84a682632964002820b041208144b1897114c2298c1dc83530f26297c11d839b0326296a07ec7f3005503ae3d582890e6d039e46d88d305f1024652b871b0a4a1af2002c0e714c2097c002892104160824102852501fa298c1a9835f06ba0f5452b8a5f11ba03ac048800501fa298c530835f06ba0f5452f8a570dce169c093817f14ae23e40a0846f066102463f68091017210c43d580d502620f941f9871714ae298409e81430b86175445885eb1301050e35e86bf0ece1d4209ec0e114ad04c6080871701c104a60308954824f210c27a40eb94ae237452d80eb0ed21e7c32041218b1a1b6a085c9b30b1903f64768a5e81cf14940518a5714c202bc00280ad07a6298c51a8a5f01bb21043d740918c420242063c6bd012f15cc54040918fda297a045c13d0b260ffa03fc4db061901c62b7870a807f049c5314005840a082c01f879307e6298c038800514b208244dd808705e6188439b89fd0bfe101c52f852501461ecc52b81610fb6124446e864911f21b94265876c807f001452c89bb007e001403f403f8416082410281ff0a4a07d42ff803e80ff043c52b8a590a4a28d42df4071812201fc52d8a61041608240638343076e001403f8a5b012228d4104820b14c2031c1a180971236149403887a508f20ae4508843480e3296c0388a350a4a2322038c70d146a246c52c852511c623544708b1514ae028c23c838d0b6e1c6c038808b01ba0c6c01383c9091a0b8c15c81ed0bbe03f426240dd8e360c1c2ef86a902821b242e440c7800a296429287ab05220e3451a870d1192238c52b83d502c217242398140812f001452c820b0412149443887ab05220e3451a870d1192238c52b83d502c2172423981408123297c12f807f14b61da4102820b0f260fcc530820907220eac46c81dd0122219c06a4091800a29642ff820b041208145318a6103fe14940fa82db0f1221c401f408794c60f7c2f1862280ff29841058209000a08140ff852503ea08ec0fb89bd076e00fe52c87150386169c2f184c505fa227c3278a1b1422282c50b83df0f26297c42283f3045e0a0c51686e501560be403c842d0d1a13043aa83cc804f15cc1ff89e8800b001452f80c914c100160028a35004e1e7c15d85a710a1009e0438a5704be0014051820b0412149452d823b137a009c52f402b8e2e249a013c91b146a27d40bf8841017227f43d4858505c627ac123809102ae15bc47c836101ba242a002c08717d203e413280a50016097c0588a57021e0eec72280a317fa37e40548e5f14c2363c71b820b041208140ff852514c63a2c3c98097024226f41df83b1004e04c46bd8175026214940ff82050416097c71b80b1010e295c05480a317d203e40878e45041237e404b8121137a009c53083b1077e1e4c1f98e8b14c62ff472f81f50bca05b41ef8a5f108a09c40bf81610962050401586a907da0fbc0d581a1023a1c5c2ed80e7098202440eb858102ae15cc03f810b000a1d9c3ac814313fa00fc16a80c68057081410485e50162021c52b80a914c6082c12f8e371cbe2fa46fc80a317fa043c7228e8b0f2614940ff80f9012e298409083bf076226f4013813102da0f7c13884b102c2297c0bf8141108a35ec1f98265014a002c1dd8cc70e2e214c2ed85e301ce130426682e518fe291c0ab8573196633043b3875907da0fbc43b8cbb09f627f44d88503199e204430c89a7049600ac22082410e0e04a46c7856f02ae20846e38459146105d644f862307be297c6e3827102fe05840a081eb14c60f7c1388a5f108a371c1ad85d302461e4c7458a6301f20994052800b07762ff46fc8d8f07da0fbc0d6811d0e2e039c27384c10d3e31b44d88cb30112094c2bd857303b606d465f849910ee32ec21e832b09f605d4281850704820cbc3838d9d03aa000a0f5ccc70e2e139c2668253196631fc52383ed07de32fc43b8cbb136213ec2818ccf049625ec283844104820cbc3838d9d087611f420b41d58cbe12b20b6cd7b01f20994052800b0776363c20283fb0bc2331c2ed85e318fe291c66084fb19a619642818a5f02fe05042668cb307de32ec4d88ccf049600ac22082410e0e141c6ce8dc7065e29fc00141318a4a07fc102820b04be38dc058808714ae02a40518be901f2043c7228209012e04844de802714c61e7c07288110c461f1c2f0861901aa297a013ce8b14c60994052800b077637e472f8d8f14b635e4228879f01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x154a0d3cccf150504760d389d1125a225451140e189f20382080c295055e13ec171811c806700442f483cf00660f141f9835880e32124038405980b2040217ecdb312690be66d9897c85ef36cc29b42e99b6225f2172c8011b3d048e383812285771c1c6cf424199ce090215bcce71381002e51d800a814b029465f42af814a330214ac0a5001506d60da843c851706d42204287836a32f207cc0f90849099607c8264834f069c2124045875626f42524037806600dc4c1402b88ae00aa01dc03b0089060e0c18a6082ab0abc0aa42278a3a12f20fac2b714c504d6143813482df05bc53041ed91de298a0ddc237061100d61458034819f033c52b413b909206ea045c13b0115078e48180028327246c50940e189f6038208ec9df03c503860c981e281af28ec005811d196607b4124850319e2035c659821f03da09246788a61044e0a5453181f501c1035e66382bb01ae298208eccbf09f60924281887719e20ba46788a6105ca2ff45428a590bfe0472174ca6305d22fa407c8a4685d3240c2918a3510461814303843f05721b4c2a682fe85cb069c52342d5834e099206bc2d505ca2a145318a3501ae291a172cbfd034e291a16aca590bfe0472070ca630cd61bcc291890304021814303843f0572139c0708828852b052c10f841f0816240c001422794b217fc08e8a5883db32cc16a8295044e087c0f68a6314c2107c1728bfd1206069c001826511a20682113ca61044e2ff40d38a4685cb2a140d08c6d039107b651a8a4701af19ac37980f901ae2fa438b81ed1206181430382b910c610fa171ccc708ba01d216dc0a505ab002c66084fa857733046698658852b331c00584fd09f611746598cbe850b0fec337427594b226ec245425f8bc21aaa125c41d00d902ee05d80c50d6108fe3b08a5e846b210417b422b82061712105c11d14b108263d588cc840b022c18d41ff81461ada046c08d100d07ee2fc84dc83ef03bc52741f5946a28dc38e8a6083df298420f8a9a83d7178c4f741dd883e0d4c1f5401d888e007433389c283b729840a9836a83af1474273825283771a140dd41d59432239a0e6c9030669071e4d48246833b080c211819c8387262406841c1936e1c7c519849a820315cc2c38100837f191403641ab890e12ba0d0ca5918fa11b407e419390ee277a0bac9ad03f505b644987a68293108446541439206052209ec23f14c104c60018902825311bc39e41238a0a14b44898d9c823b26ec425410f81f21032086c6f509ae28142e741039032205c3628375021903f664389d081e7146c52a814081e3035444e40ed94ae2374288841481c31a44349822a81af03e42858be8817f0a3412b40bd937a05f2055c98714ad024e52b81810631024652f883706d10216144829480ff2374488407599a633a2035c7130e5a29ba002c527106e14aa001ca61000601ac531807506be0d743d983d50122001404289750006178c38d8775092a01fa042c06b14c601d41a980030bc60d741af83d514ae1ecc292871b07ea15cc490836280eb000c002820b041207fc29281f513761dd403a87ff010a028c38d83c90bc601fa042c7f50ef6024c52b4075800a1dec1058003041207fc29281f500ea021452b80938ee6024c2d381408127016452f88dd01aa02aa042c0050eea000c4dd852501461c6c24a8791079205cc2ec807f8bfe2a5203ac0050eea000c4dd820b041214944fe87a90fe617fc04280050eea1dec03580030416081429287db0c92055c03f80a901460a1403a408594ae028c38d83c90d1a178c323407580ea050203fc6f714be237426987a3103a02f406b80d905960bdc42188a880eb055c0c0807e80d701ac4208a5e80d728d448d874f13ea297a001c00311da297a012c05f0251000e63f8a590162097c71b820b041208140128a5717d202a405180a7021e03e47228a4700d6298c20283bb14c2397c1e9839706b6039452f8a5b019208ec1df83b11b8e297c531840501ca2ff46fc8d8f1af6296c1cb87931476002c66084fb1d16298c1fe83ef023a06b463689b11966092c43b8cbb065610f428182410a0e1c1c1978d9d0876000c33481cc80d700143bd8775004a2fa407c8a470162295c0878e45014637e405380a914c631fc52c825f1c6e082c10482050a4a1c5c2d38a6107a61e4c1f980fd00d6123c244879d0282139c2ba85810b5203b42b9815714be03a406a896b0c161862035ce5f0b4e28ec6608cc719a6196438b800b09f62ff45f480f914ae0eec2bd80fb09ce16bc0a085ad0902296c6bd876f02ae08ec281866907820efc1d88d8f18da1034081860904821c1c7458a6307da0fbc52f8dc7136208d421d4025804a29840988a63000a1e0412f820b041208140ff852503ea021405180af015a0f4c40f87d904ea286c3ba8b0f0ef601d403588dd14bd01ae0fa852503fe082410580050262298401280850146298c05780ad07a6081440f8a1b04ea005c0498161017e05843bd86e50dce1b7c36c88bf01c205040798b0f0eea121403584bb103a252c0ab896f0d6603b4078862881e711bc0e040bf9192038447c409381561bdc46587ad0dce1b7c0494075824602fc53183d304f61f5c52f85e904f60fcc1ca86f700ea173409e40bf94b603cc28f86c1123e04042f0867d0dbe1b6451686b9077a02fc23b8742827b) (ReplayFast.packedGroup 6 0x1e0c1168239062a39140ca8e5f05fa33c41ef823b0542286c1d8815d02d6323c07e82af02020b8c4ef82ff00aa107c1ef83fb1bf20eec0bb8e37110635ec0d2808c85d3240c6c78237077605fc18583730d9a123c1958e3711060a7436d8dd71af60254184831305d1023633a8dd705de0c9c53b83091b8e288202ac903106e13b401e8055011a18f21a6ca6107461f4a1a0c07307b50cf647f885a80ab13b450c8054866f23fc41b86c2807b286401e41b9931626240dc8868866b276c4eb892512461b34462433183d2055a17ecc6d039106e627082fc80ab176c0dc818b00a906560ca88b286572424290848f037505c60b8863a8647298420f831594c20c160a582ec85f307ec31d42e99496360c17c8d99064a13742aa8315060900f63bf88fb007905d6174832302e9067e53b819f064711443d8432198da0472184c53b0c760c94184430583e60964101878b01090bfe6c7853314ea048a178c75d0aad0af66f08df28577377c2a442959bbe37ca143c29509f50806744833c83eb3a2422741f39d16156a042ce8b089d00ce00a803280b3013402c40438682021201dc0430075078e2e682fe839f1be453041b5834e06d201ac00d006906be15d81fa834f037c143410d865e14f2055c523039d027e663845d034d00ae100802a8097269c0f9402b94c2298c01585a706920c141ae835f124202ac2918717013e0f540258a610192297a025c9030096249c3c7857f053a13bc04a8a5f0ba21bcc502883906160af40ad818900ee04fc13884aa813f2984531802b069224840868a5e80970d7402581d9013d043652b85170ba21bcc502883911ba135c55282bc815700ac5308a630692296c4418a5e80fb05cc14e402b8402298452f817f0b4e14a40a5807d1106296c0fa823b077e0ec41828a630156087c54281a5031200ac3c981e312061c5c18583ed035e0c8c46f80cc81ab202458b880c8157295c28b8a5f09ae237455280ab140a1744379817f0ce61a5452f88dd09ae281408685a701aa194a100ca350de6080430382f081e7240c079431f863e297a0fac1f514c101f603e8a35064101f652f8a6100fa05da191c6070ee10c860bb8a6083cf1dd440a81e6832313bc0c841f59472107c0fa431f908a049218ec3d304750c6650285850ae6166a17fc5db05fd05e6334866702f10c566eb855f02ea377a17ccdd70a92377c6e3819882eb0ba40ba82f8862700640b84297852e23c40ab41fb9b1e292c18841a19b0a36640fd402199ba1b2c66d401f8042007c0d0401b80be018449f40198032006c0d04311944229d40cc41f594c628440fa41798eb605e2185c4cd02fe0502178c5a705e10c2612c8e8b0c390c1652f817f091e13342d38140813f0f4c1af809f00e61d92046c77f0119045e08b81d4860726ac55740d389c2034a17ec5950b010bc615c89f711350b9626e82f88577292c15d41999b060b940cc42ed94c20d4c18841f594c6246c0fa4261863a397c13040ab809a014c055407d923601f2173c84113d50b2e66386710cc10aee51086ed05f907860f088c6849b116c6eb8dda848b0b8c6598876820f360c15d41059b0a093202ec05d020e04141228a5e80bb014c02d805d09e507ae50881ea83bb0fe41f681dc84df23fc291826d8e2e216a109c2171556084a0d0c4090f31067e53b817505ed066651082fd02eb244c6cc40f994be212451340eb883e0d241cf40e3935205d452d40df81f227444968895021d036e4fc88c7056e02de0f08306810331b408e407d93ea21043a7407b80f6296a03cc40104da0202005c91d123e1b340058a611236298c4b889691642248420f807909ce002a03cc58702b602dc06d8a6314c2107c3d5807d00f2184c41840db88020714531840114c2107c17a879505e609c452f81d90e76290c1f3823b0736296c1d5836d107a15743b48a930eb21ed4432856d0ae206641fb40c58bd221e205bc3b9076e296448188a28157144c37b84388017298448d8a63083e002c530891b14c6248420080ab12e2297c48e891f0d9a240c0058a611236298c3d580b70f2a0bd43e888cd11b2296c075814714b102de48d8a63080224840e240ab8686071417982f50e7501be06280db081d002e530891b14c6107c1bf891b123e2474490800b14b602ac1bc83e714be0fcc3b4884511b2157405b82e700de073205bc9a914b502ae48d818914c5002e4818a61077229644b880eb14c20ee44b98a5900160edc4b4830312360dfc4b689711146161c52c8a631242071452f82f303221c5433f815f01561aac2018a56801729841dc8a5912d225c41db8921123625cc1bf83031146161c0af8d8f18fa0ed41d68e5f1d16298c48e8b2118da07240d080b705e6297c6fc873b142a09f40c483e7122a002c0558a570f061cac54e40b79242246c1bf81c48157144442c400b9242297c5218e371b8e002c0e482af09f611b467880df01c602dc6bd8249060a08a40cf87c1043e06a40558cdb05da250c52b8be701da32cc29988dd08ea043c1658cbb10ee0cbc13783c513f203644ef8931118e055c3468a4b1b0612b45108d990a7a13741928dcb1bc237c412c875d09ee38e41788ded08ca268c223869b060d0c16415830504290c1e6638454860b1cac129430386fe246c4908795038902363d5828911f6023217fc98f0cb6)) (q (ReplayFast.packedGroup 6 0x142c1ec8903036a02cc04f8a6105a20c140a581271242069c4ce890703ca0d340bd80fd027a094c12389ff1402055c4ad89b71366201409040fd94ae237428583d9120606d4059809f14c20b44182814b024e24840d38cf11bae04f4548824706320fcc1808df901f905ee52b81b514c226f41df81e11296256c50d8a0b02ae0f940f1824707de269c4d0817a83cb0f6452b87ab0f0e0b340f289ff1402217c3f887a31436042c4a541e587b215cc52b883915221d440ab89a71342217414687a3142e2782085c9b70215069e52b8a1110821c2c4a58787135a17aa093cdc7013e295c2858903036a0acc3c983ef148605fc46e83d917ce09942c88bfd06420abc1dd8e371bae298405983050296094c722823b07620efc0f288451bf229944fe8c6d1522069c48f8127056e33c44ce8cb301b6277c19380e1038d079604f8a610166052c11d83bf07620c147228a570a16240c0da8a4311ba0f6412982b30f260fbc0bf8be704ca16445fe832105b60abc1dd8e371bae158c1ef824500b2049c678899d13be0c9c0f282ff11420adc16981fb0c7637e404242d182fe295c2d38126838f07ec0e342b794ae237428582d10615049e09383668567295c46e850b07b229840a588410e161e1c50a426190061fec466425394c202cc144820394c2052c15982530bd9078652b8729142e26420e3c2e3032b18ec04240fd9b8e297c5f38265196602945fe8a570b220c8443b89df01c238dc1dd8e4502ae0ebc4ad88a113760c9463f82d30aaa00740fd8dc71c6e02cc0ca8ddb057a096447e82fd05ee080c1308e550cc61d1c07e83af038e35ea097c1e1060e0ada00fc01f003204ba0d5c475035503f66e380fc841b017c1b8419b833602b410642e98a2a0b4216bc37714b109562c481d8826b0d3c179813483e70b5c43082e881fb07cc03280fc832b363c0ca41f39b8e297c3a38a6d01fb363c07e419d8d1a2a7c0ab408584b209542aa81f3033a23f417e80848613018c03483368403395c10042fd9cae25320f9ce5f03e50bde72f8442857729dc15d42e985ee0aea171c32f05750b5e17b853c834f069c229403b883600ea131c3b704c5059e0b38a60847b079417f40e193be038417f403b847a00ea168c2d114ad00ce09f803313950a4e5028a5714be237426b87010ba20b5c33686950d76194c23a842b0526185a0d0c1a114bd0b5e52f8a05107e1b1a021c73b00850b4e5f38bfd01b50b4623785f0858f0d54309409388ea024a156ca190519081e531820708fd0a865318a0f123627d441d8332840f2c8c21741d3840e05020e8c1d103a60c5a0c9ca6313ee064a0e5c23903950a4e52b84c905ad0a3e00188d0851b263c4a2428b91fe17da131c9bd07820b1a129c921152105e639a81788167295c52f80b2840f0b7416884a2803b32cc6368cc705160074103424f84521bdc415424180fe297a10dc7b30d6d05a60b4863a837b047c0c284b0836b162c3cb41af843606ba06dccb318da037c65d81b5037a036a0fac7dd02de052c53040db918e1cd465980db118e05e632a81788357162c32681aa82e305c412c41d989c60c320d7c22105a506b611489408343259c0ab40d989a60f2c06c87a282d3363c4ef867506222884463802102d102de54180b70481067e265808e832b06846e5413b908204ec5324187899617ca0baca5913761a1a0b3c1511531058e0b6893e827704ec47c40b394b61da44d480b282132964222410194ae1254285890314ae258455040fd8e8e245c19684490899027e52c85e31376125439182c8811b07d40ce403d906e00f202ac72304a500ae0158a610296107c0ca805514b602341e08a5f110623641a4834505260e443b58291075607643c1872b013e2844338884113f603f452d88d90c8503f62fd8108813f298402a8a5b14be05dc441408d80aa296c530841f14be220c1a4876b005629840a5841f03121e0c395805514b6297c0ca809f0ce21a742bb890311b2023204fca6100aa296c52f81771105023602082ac80ab00ac530841f00aa00d414485ed07a6029c0c34055805629840a5841f03121e0c3958315032a015450886710d3a15dc52f89fb013e298414687ab00aa00ac0a5841f03121e0c39581950ce215dc34e8237062a02344de81471069027e515891b05ce027c1ae835f1069027e514802b14c2052c3c1872b053e240c11b8a150e82264c04688c30371023648d8a11120600ac16c894b0912087c14e83e90a4e05ca02ac02b14c2052c20f818900aa0d741af883480ab297c0158a61083e015451588831af6035c0ca84cd1b1e052c0c48783046e2ff418a8e451cbe0bf46788793047605740b1816b02ce31b464780fd0a02288c15787fd05c6027c3c682ff0cea067c04682711bf2371c0b084b1035e23e4174408d9b1e297c0158a61083e015451588831af633c40ca814b03121e0c11d815d191e0bf40b580fd046e2ff46368a230ffa1e346c18d9901ae0abc171809f05fe19d40cf8239069a08b41ca83a9064e0eec71b83151c8a397c1ef83fb05de13740ba853d1b8e372c442824f0aaa07cc0ce808504c6395c47e8df904b101560158a610296107c0c48783051e015417a827107a6051c3c98163035a12c202aca61051a00ac0a5841f031201541af883480ab29845608a5f1b1e00ac0a5841f0312) (q (ReplayFast.packedGroup 6 0x277c07083a71c6e0eac6bd88411bf227d40b083bb0b0a091c439802900323914319809f0fba0e4a03ec09d046500a606d813b17d100666c7867514be298c33c8019011a283c3bf8162801f297c412818502a209143ee87830e56298c00e8a5f020e05e452d8161001e073c1c987ab038d003e122818502a2297c08387dd0f060074531817914b6087c2a88527001e26f4395884100521ea406f40299206298c4208a1101be256c03e400f8fba1e0c395890314c621044fa8017001e004c014823b0f560d5c1eb88391422037c03ec28d091e01f200eca6314be05444208017001e004c0b08113020a298c48d801d14c6297c42089f502c2048c3ee809b0ab1048e0c28151048a298c52f801d043e083c0a441058442296c46c891b020a1f7401483910f560f5c093410594c6297c42089f50209041e531821f01461544412410581360f8200eca5b074e35ec06b845f051205440898a63030a091410f891b04b6298c52f89f50756246c2c28247003632cc63681c9014a38dc0a88185048a2104678821f003a391419d8a990fba10ca00ec01d0bca298c48d83ab0fba0e2c1e184b112ba265200ec82b17fa21cc08e887713be041c0918c6d048a006c0c2821f02a220ac5fe811d0776298c52f88411bf233c40b0808d04b21a8435282cb0bc61a5c63f8cdd118e041400e425b84ca1f742a88a2f145220ac0b387830a4e1cac12c825b06c509965318a5f108227d4319425b920606e2083ccf1196631b40e480a5023a21dc4ef8161020e036c09d8be884b32844531411387820edc531891b14b2297c0a88185048a21044fa821f142218cc2f181130fba15445178a2910de20ac3c18527131e26244c5872b03c603da129c5e9096d093653186811422210451a8206848b298c52f8841048a1a04531424594c628d45088206844b26a402b870a844723e40e342218512246c52f89f51082005c00982211422088a04dca5f07a2026c26a42238052118a110c151001e004c20f8a728423006c04741f58fba29842528355005105e610f879f02b215440a4c79f1082236430c401d97fa04ec5f4801c816f32cc5418179016d049e52d89f51352296c3b481f682371cac38a821280cf297c025883714ae237403280670341018e0318a5681b3012c48481f4811f08440258a5f011e298c011811a811f012c47d8a6114be20dc52b88dd029202cc09383050096194452c804b11f6298452f883714ae23740a480b3060a012c52f8a5709ae20dc46e83cb0e020364047827f0da2161c15642118a16295a106c21509da08c2049c72b0679018e03180928403130c02541f58096295c032820c81db012c0598a570dfa23fc0fa80ec83e7231c17c41f191f620dc1d240558d9a0152087c10f14c107b630085fd0dad079653083a3075a1292021c41f0085078e2ca833083c30bcc12d8268839b249447c8334834f069c16441c79206296424a893b0e6e1dd436681c6831b23640e6408d9b8e288452f81f3138a0634046845b0c69071e14e817502e506a6179825b017d069e2eb81728033363c33a8dc714be07ec33c80188223107c45c87a10e75042652c864d09a1020e17a80828057042408888c1116d006e015809e8033006400d818c8347029c05486190f2a207a0cac90314a102165308e45077602120c9c723067905c652c872303e100660f98dd7031a023400c817081a71c8c069418f94b21c3c17d418d9bae0b9415d808d04b20a546e389c6811b2984192808c8307296c52f8841058a0e0425a417b8a4e2a320b2c885049a0af20acc8410cf500ae0158192825f1b34544412794b2297c06c804b106e0a4a090c72b0449046e0258a63141e295c24f86d10531043e1a4827c821724f449b862481fb1cec108408d91fa0bc404640ed94ae142c0598a61051227d446e884107b21c84101849d1281012e52f804b14c6246c5088a5713ea0a6c341813a81bf298c0bf873e81b3295c46e82e8811b0bf4100808c815f1c9414f409794c202cc00b87ce80132834004404b94c2107c025809f012e297c530804b013e07b44208a5714c20d243b58a64812f02cc0c7818d0305012e0c48a5f05a2027c530814b133a012c35b80af015a0f4c059852714ae093c11d83bf105608841d88327078226f41828e4517ce099463680df055e37e467883bb1c6e375c6e3809705e609c40b080d902fe295c46e8a11123625044a584d3058203b206cc793034606a4258811b196605940ac8cc7048a038463f8c8f0c2a277c450810f025e07ec0ca40979b8e027c530814b133a012c35b80af015a0f4c059823b077e20ac11083b1064e0f041828e4517ce099463680df055e37e467883bb1c6e036448d879314ba025a06cc09f19e2298402586b70a4e37e452b814b049e02bc05683d3148602cc1828e4504760f044ce83bf105608841d883271b8e25044de8be704ca31b406f82af11ba0eec71b88390ede025c508884101b2252a076c2230281025e6eb87930ac606a46638245196618544ef80e1118e071a025ca5f013e298405983050296049c490835f01fa295c2858903036a23741ec8a6101660bd4422827b14ca03b44de81e11296025c4ad8a0b0fe6055c36d804b048d03b652b88dd0a160f642b98a61016612a409e88b11522091c2e389ff1402055c47c895b021603b207eca5711ba) (ReplayFast.packedGroup 6 0x185c2978087145228bc25b85b5011d011e0238a58811f0bcc48d8a5f13ea004400a83d314ae237405981a9017e17a43a881c3012102362158229011a048410a4045811e004400a83d30fba26f42f78a59136a02f402281390312297c52b88dd005220dc00b80950856193411487050dfe077c06885d3079601dc0d883f3012217a4524409594be06745218832810b0a2c4f2407f801a0054534407b8a4e148c10740758a4e1ba41074035851200d41e985ec807f06240a8815304e20f4c5218053149217a40a58a59029a178c03a8401007e038c3db8a59137609d425b870b015e063c4c4898b150d01d60f589bb010d014e530841f000600ac52b804b013e142c03a835d06be086c2d3805300fe297a03ac04b083e027c0a58a570312142c47d80b3009a01d4182892b049e17842ed88f909d6297c46e819f024501d60258a570a1601fc52f40538f5a23e44bc8a5e809b26f411d402b94c2000c542809e803f0464346400380ea296400f821f0312000c530841f0e46075c01585270a461484107873b0ef21832015c003120601d452c872303ae0734530802106a6107c52f884113ea01ec52c8a5f10821c8c48181d706a6107c02680530f522a245498a5b00560534105402b94b21c8c0eb8495120608ec4de8617005501ee3bc8a590e46075c24a8903028223e454980010b66296c39d823b137a069c34c407594c2007c0018021083e06240a58a5f02f204ea010c01f043e0624001890314c2107c02e807b02960084508808100ea025424782dd010901d6530841f003e062403d814b12060204001891b14220a3403a805d0ae6252c397815706ca26f44db89b30bca1b34052848f0fee0afc16e814105720e340a184e7119a1cc4514823106de04b405480ff07a629bc11d8137020d029648189270af60a7427388150282296c0ad831c810b0aac05d86d281031cac38b878280f701d40018a6100ba007c0c4841f14b2020403d8084812b240c07d83c90a4e083a042ca591376125448d890302ea0a8c36681c707921eac3cf857302ae296c3ba82d9021e03544e481150ea102060a6820a80eb01d404f407b8e561c6c3c14075803e0624530841f00b2122400189030db6025403a88ed14bd01d6481829d0f56298420f879f14b628ac0a5801f0312000c398878301521cac1e9829f124e27f43a0816106ca202409f82710372171c3c0825713e2031202cc5270a461cc2010c21f051e22b200fc00314c2107c52b80b30096027c285805d12361dfc0118a0f02960c140108a61013e007c0014021847626f444f89850042142c48181b4804315cc2f081d2803f107c0a580b3060a0d2452f80058312012c507877f109a246c52b850b120623cc06e88dd112205b45178a29004a085411489410bea026c128400394c2297c04f800312420d4c1ae835f07a6010452b804b14be20dc46e850b120606d418482ad0341000e04f8a61083e000c0028a5b060a298452f809f0006001452d82111b8e33c420f814b031226746bd801f0e62149c45687830e5601640a58903083e13b419e81230bb60c14010823a80b3375c5fe82d51966029414382491b1e069411c879307da0bbc2998cc71bf208440bb8e3704720b5465980a5029608ec1d88059064e020441688a110ee18540b48084804b1cac0dd80250fee031a020c15b02fe06240a58903083e20d41ea886d0f3a010452d879f01e22a5c2f086e70b8e129a020c15b0a0212642d380f2804326f4495401f97fa0b541088cb3014a06240a5841f1b1e37e452b8be70096164446e82c308b62244190830504761e1c3b5887701c20efc2348e3701b6277c1d481fb0cf20434042879302ca0fb453540058312297c20f879f003e0014448873114ad007e52f876911b2107c3cf89030082052c1088189133a33c40bf8bfd1b8e375c02581770f26290c39888ad0f06068c1f7852702f61864663872b14361004421801f0282123c1e4829d00ea23643cf814b1bf204e414b802100b208ec03d4075902a05cc03a89a50b9a21e203ac141091e0a7440a81730206176c359868b0a1a097451f405985aa084465980a5050e01d44ef823d047205dc71b83b1064e0204450861503e6021200fca1b1206178402c80c1067e103a001ca5f02fe06244818a61083e148c001879f0082039409280b9143608d442186e5145a1b7c51982ab00b20504247829d102a08ac0b9400394c2240c52f809f024e148c0a5841f14b608ec4de8163013e298420f8a5f0296296c11d83bf076226f46bd8903024e000c5fe82d5042232cc0528dc71b1e37e410f880b034a035c468822d02d605746638081191e185443b8177064e141c71b8c6d144602dc22a8675003e0434042863b007a375a0b1ca570096224413588dd03821ea43b589fd0db21b9451685f5030e23e42c38a1c807b00f4137892b0612251a093c189083e049c09dc30514b5049e20080e48247286441b803d0c79007e0cc8a21003e254a08ec24704c6186a089c92106a626ec3dd410783ce296a082c72b0e360a9a049c0930429027652d89a910f2219c2e68a2481371eac4de87e1027a0ca2046c24f085500a602f8066803b29643f187fb0ff2109c0d5842880330184031400f94c6246c1228cf1003632cc0c2815114be041c5fe82d5014a298c00e817914b6003c636811d10ee)))) (q (q (ReplayFast.packedGroup 6 0x25a000c131004e00ac0138a5f0146029c05485270312002c20f82f3089627d4010891b0262051445985e914b2000441c87510f060534016872300ad00b64c58989131e29640048021028a17a452f884102ae0f3446d88d3040a01ac07b402b8146087c0c4841f116600c2013ca5b004e297c0a44027804e05340a5841f14b2041400f873b05e6296c0a98a5f08960282013c18914b6297c0bc401f814e020a005ca5f003e002c20f83530f56184c52c805302be1de447c401f803e002c420841f004e01e43d5836b0fea00fa013c02714b21c8c481841f00161eac1db835302fa009c52c802b01c627d442080570e16125420888b50791009e00587ab06a6107c309401f805a107c1a989f5076e002c3d58841003e017c0338893043e00bc52c81db02ce18b41388027028a17a427882a505520f34467854b018622d41d08038804f07bc01987a10bc61c8c24a88ff0d1e034a00fc02d004e007a01cc8ff03b100ce1a081ee805f1eac309401f8056107c1a980e300160c1452c88f90bfa1fec3d488f90ff215942ee85c7003e133a013c15f0056107c1a980e313ea0edc00587ab03b6059c52485e9123623dc0178189083e002c3d581db076e059c13881dd005a18b40af8a4905520a942f483a9060a29641a981e50056038c4fa80ef0ea2055c01988b511b6234c46e88af14ae087c01c80a30076009a01cc9f309d21664044872d063500ce015815f083e002c3d583b702ce076c52485e913ea1d44016862d05520a941828a5900b601241a980e3108200cc1b480f9056a01dc04c887b111a220452b82e7019e087c5148a2f07420c6c2cf89f280630004055402f898e12e2016c00b14b61e7a015c00b07e2062420f813305ea0bcc0218a5b0f3d009e07a80ca8017107c01880710062240c016821f0312210420f8039066a01bc0828055083e00b4037810506a610040c480390cae00c410f83b7051201140058057001200bc03689cf0aa2076c0b3802b002a009c00d895912ca0b5a015c1890e7600ac125406d920602e419a89f5108200bc13c82e70d9a25dc3cd405580a6125453280730f4201b406684ef0b8215f403d80590b2e16740a6877902e2055c344805480e329640a582ec80df240c1a984010312107c01c8657066a27d401680311082149c05480a7119a02e402988db11a628bc1db8289006a059c0be88ab0bd21d4424a831b12b2192a01cc031120600b410f8189083e0bcc17a873b00f602e451a89d50aa202ac18280008063240c016821f0312210420f8a5b11b20564466851d00ea05440a9818906a6107c20082710cae060a017c903005a27644ee8401043e06241a98841083e02e403d815102a609c432b802f047e12fc4b184b6805f148416e402d94ae2244025400b801627d4420841f02960bb452d88d90ed20c0c3cf81f680570edc1448353083e17bc2f18a58804f0bcc0f0825304d1006e52f8841026a29242f489f5096e262c2b980e70799001e3a282228003029c015841f03f20a241b58289083e02a405383d303f2246c0038189016e000441a85270036009c1d383f1023e06cc07581bd036e00bc01680390255009e52f872b00ae29644fa8a1515220652003c189083e02dc0fc8001106a058414480a9014e0f4c2938a5f108229643958aff0c0202f448d836b021e285400489f5000e297c52c890313ea20e4123800910821cac01889d3139e281c038856f1196121c46d81730afe009c0cb81e8800f07b40a085d30c221d8425884b70bca26244c582c9090e1c2c03783cd11b60a0c2ca800680630b844fa800910821cac0c4895f017e262c4c489f5108208bc173808b00f9000614480a9014e0f4c0fc8527083e0bcc05d891b021e28544df8a5f13ea20e452c80010c2e0b841238aff05e61cac2f48031096e252430880c1121a23fc0e840c194be27d40048841017e262c4c48a5f05d608bc01381e300de001a05dc0a9014e0f4c0fc841f017626f411d40bb8176149c395810914be0e9c1d58a590e16065205fca2913b215bc01340bb8152029c1e981f9083e0e4205bca5f015f28d405740a1908223640508224815f27d4508868112360b9a055c2130f0605441ea40a5906e28643bf88fb04da02ac24781d509da1c5c13f879d01d1025e10f80fc812b297c4fa88328127052c3ee89211236247448f823b14c60f04029815f140623e4120400993720022047c189011e298a048c565086d023e0c58a11040d021e0538052808f0f040a5841f0ace0d0c1ae8834808b05342ff820e806f142c0c9401d94be20dc00a87dd14ae02cc01488dd006e298c50789f5123620cc023868d003a025c1a583a7029a1294131824308ea042c2f1886e803b295c52f8837006e298c4fa883300521f74023868d123614640008087011e024452b87dd14be00a401b851914c6246c41b89f51066011c043818b05420114448801c8123297c014803714c6283c48d8a57106e27d441988dd002a1c2c2b980b50756098c2ed81f506c5023e09482dc810f00040a68617023a089a023c02914ae297c53189f5054214640c580b314b2052c0b782030a162504022c14b0a1608a41278092806f005c00880150fba0f4c02380450312004400a83d314be295c46e8029016620dc00b80010fba09c41338a4902aa290c2f4803710660244265868d10fa) (ReplayFast.packedGroup 6 0x2c52f400194be0004126401d800200b2007c001001d006e00080228033000401540178002246c531401580022092009c0010d41004600083c280170004005400980020022006c0010fa9001600080048007000400140078096006452f400194be0034009800700020044490826f09da0ab40174011802200540008a61083e001c4cd8a5b14b2006c17982f514f601340068013000e00f4000401582fe00040098523014a001a006c001000e266c52d8a61002229641a983b9001a051c11d814f003d004e0108a6100222a1452c400794c2107c003400d883e2982003c00d00022984009835f06ba24840c4804b043e004452c814b026208643958059154e012c0008a61002229645428053063e01040af803509de001a006c001009604c4530801114b2296c00a800d004e014a00ac00114c2012c009835f002229640c4821f029604c410c872b00b20f4c138815f006a13bc0648007800229840088a59150a001c0bf878f0dca1b9c24780290281004e0c4804b043e004452c800114c2052c09882190e56016446880c900a6240c006815f05ea00d400b84ef0b82286c247817f002900060088a59002602cc530841f0001004e009841f14c1004e0c4801114b2004c398808714c20a2401b401394be012c0094011804a087c530841f031200c400e86030ca201ec1a9815102a60042018ca61003a027c52f8a850025009652f8020803b027c02580310fba298401d80010072032452f400194b6087c0c4800102960fa401980a907a600743cf83f314be2364012403b94be298401c82890096032401b4039831200c43ee804b013e00e40438730806300c452d803b14be236414040318062298420f8189009600fc1af835d106a052c04f403f94c2107c52f8007051217b404f403b94c2012c018821f0a4e062420f83e9041e05341054031806200e60258053001a0bd43d08191006900c652f8a610192027a00ac1410f3a097a003c021043e062420f8053010e00540af800700a6057c0bf85a7025d001e15383e90e56044400340258ed20272010c0130095006600980210055004e04f8019137600ec01c818914ae23740bf883711f6298420f80b3029600fc285805312221ebc0068013002a057c0498323147a23e430b81010bbe00c43a140198072062452b88dd106e23ec530841f016629640a5850b12221ebc1048093145600fc0298019001a004c00a87f7147a06ec06c8215035a026a00cc03914b202cc47d8a5714c2107c0c4814b0a160c8c46e88370f5e024c488803b0efe014c009801502be086c47c802507b2085411480190bc21d0a01fc8fb14ae298420f80390312052c28588dd106e0824488803b0fc6159c13085ed03760d7410a821b0452036400c84288077295c46e817f106e23ec530841f01660184032803b131e173452b88dd106e23ec530841f0166044c04f814b0a1624443d7876b13fa024c209403b94b2052c28589110f5e08243d4809314560c8c04d811d0e9223ac029403994ae23740f8850f0b4e23e201bca610312011a01ac0a7002a06fa019c01300fd00c63ed808c805f23ec091402d80460244531402b8016037a014c91f068d009e0278568804728445314001800205da010c02314c5007e00089ae803b00043c9401b8002158a00bc0010389004600082728017210453140099236298a002ca2f14c5000e5148a628003298452f88ed14be240c420841f013e0624000804b0e62029c00280590012233446c8a5b006a000a004c1890e62029c3d5804700050006002800913b2000404f81890296107c0058081043a016419e88ff1422087c10685a902ae0c2452f400b8012275c4e6800511fe2134276809f0296107c52b80b30a1600443c38a2b002e002c1e0813d12a2253c2e6801b030216043958009139a02cc04f80170016275c20f884d14ae00443c38a2b02960f0409e894f0b9a062410a822900c6090a00dc777022d005e04f8009083e052c002884d14ae004428589cd145e28a447f84ed03120ef44c6898f0b021cac10a822900c602d2008ca5711ba297a005c41f013e02cc182800500060174011836511d50026002841f013e213447f800914ae1bf452f400983121cc402c80a7118a000c3d58046800b027c0028a85016500160028009013e0f0420f800b000a027c0648a5e8017051c10d4009883e027c002835d05e60f04148833900a2099c16780090192297a004c3c103fe06240a581cb01660a140d7882a800b027c542823714be107c52b809f11e6014c0a5819a8003002c000891b0096283c4268a570a1602cc0c4841f002202c400280530512002452f8029012a1bf400e873b021e04741008017035a275200bc04b11fe295c2858201010a1cac0d6821480130004002805314b203b452f40058022002c000891b009602cc20f815f015a002452c814b00ba008c0a085e103fa01341a4800514bd002600880ad0016000448d804b11fe283c52b850b0012095400b80ad04aa057c48d8a0f00c201a42ec87bb131e26d44bf877d110e185c18682df0b9a06742c784ad134e0dea00bc037040100460c4841f002218bc04f40118002012c47f8a570a1628d406e8a5e8003000452f801f14be02bc20f821f0002234400a801100a60624013801714b20414004820f029a015c00d849504ed007e00f841f015e)) (q (ReplayFast.packedGroup 2 0x3e0078006803b00340058a5f03190036003809f0002149c10f802107d21f74290851d003a003452f40218316297c00fc00b0036004a008ca6114be002c00d80130316001c000801f14b2028c10f811b0016006c008801913761f741588a1e803f001c051814b046e001c005821f042e0c3c3ee808e8017) (q (ReplayFast.packedGroup 1 0x1c000809f02961f74019801d14b6003c13d80170006001400680110036020441a82c7120606e41b18a5f001a0044005801b0032004c24786a30f1d) (ReplayFast.packedGroup 0 0x53080090002005452f40018002062c00f8a5e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008008000008020008000000000000000049000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008008000008020008000000000000000049000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008008000008020008000000000000000049000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 84, 87, 90, 159, 173, 183, 207, 219, 229, 231, 234] 0x4a008008000008020008000000000000000049000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
