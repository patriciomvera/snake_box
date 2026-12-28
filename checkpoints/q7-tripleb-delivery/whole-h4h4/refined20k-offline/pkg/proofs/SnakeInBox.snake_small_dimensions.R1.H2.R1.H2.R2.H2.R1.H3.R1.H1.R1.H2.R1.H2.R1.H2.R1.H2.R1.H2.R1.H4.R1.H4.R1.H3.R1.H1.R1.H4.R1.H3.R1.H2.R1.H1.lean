import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021f43d86d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc48831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59833)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c436869) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2ac4782f)) (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c632c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb615429843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a616c2b853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x79072)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1642a815) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16e29c4b837)) (.fork (leaf 0xf61742d81b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1622bc5388f)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622b454831)) (.fork (leaf 0x1ae1642b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45d89d)) (.fork (leaf 0x10aa13) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea15429845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de2bc5388f)) (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043e879) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0x104169) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b839)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744d895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1de2c45782f)) (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114a27)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642b849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234448851)) (.fork (leaf 0xf61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xe615c29813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10d1f7)) (.fork (leaf 0x17a2744681d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1762dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x133836))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c2c857)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b61742d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1622bc5588f)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1131c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x101163) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de2fc578a7)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f841) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x102169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc56831)) (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722dc59897)) (.fork (leaf 0x1b21642b819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc3583b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16e2d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xf61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10613f) (leaf 0x10ea1b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d459835)) (.fork (leaf 0xf21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x10c145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822c457891)) (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10117b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xae15429813) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1622b448831)) (.fork (leaf 0xb215c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c428831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de2bc5382f)) (.fork (leaf 0xb615c29813) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x102145) (leaf 0x73066)) (.fork (leaf 0x14227c4e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61742d853) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x15629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de2bc5588f)) (.fork (leaf 0xe615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346584d)) (.fork (leaf 0x1de1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x13224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1622b45288d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e22c457891)) (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623445883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x221460f888086ff1b3c51789fa86fb2d4c471834086f72d3c3fa8c0d0fe50de65868b1316c90dde0cf820486eb0b845a9437385ba2d4a1b0c85f11790d6e47988b886b3263c0ff435787ba2f2c1ec43558f2e2d52173cb53063a0b9a1a4c2e716a50d1e1c6838703f90d165ac885706872c04572434184560b9a19fc46108ba080219ecae916b10cd64e38334867728345028b64866f066c4d4833593960812199c12d025e0802198cb5105222e94146419b934a066c4d4432f881a10240fe432d92de27f2195c3e307d20802194cffd201909fe13f8e56864f09fc72a432584fe394a190c27f1ca10c7e13f8e4e849309246b54313849235a2188c2491acd0c3e1248d64861b09246b1425184a23572184c2511ab50c0e1288d5885ff09446ab42fd84a2355212cc2591a7d0bee12c8d3c85f3096469d42f584b234e2175c2591a6d0b560058d2e85a7098c66e42c984c6336a161c26319b10b061318cd6857b053465d425d84ba32aa15dc25d1951097e12f8c9c84cf097c64d424f991a099c1278c7e8573099c63d42af969a2482058cb4b016101765a5805c854f24745aa42a193f2309c4fe4289882e07f2141c54b05030dbc1ea427f9c9600047264279949e29440ff4261969e1fec5f787f884b732cc3508cb4815f1acc0578b5084b334cc10b8d3484a335446a9817f8f422d440bf8b56849b35045cf8d42849735b46b781b383661ee45a742499abe08c46b0414f9a42347c5cc8cf68217042c685400b8016346c68582470016095c1318d1b029e333466e8cef0016098c0a68d1b029e34746818d0519ee33ac66d82791995091e6708b9519c5053e6858cc317163312005c27f029e098c66f825719a20984660825d1962092c124824d04a20964123800b20164024620400b8016313a123c24718b9096612c8c6684a3094463a424d849a3212124c2491929092e12d8ca2829f098c12b814d04ba097c6798cf519c633746668ccf198a32f46558c9d0502093c1258c7d18fe31e4636814f18d50a06646873d191109fe1318257029a341c6848cf704d233bc66e8ccf04f332ec6598b83196909a667b8ce11722338a133c26718d2081c6354267849631b2131ccd3043a335212bc14d04c232fa0a6c26304ce095c127824b191e32446448c7d18fe31e4636814d18d5099e12f8c9e84c70974656426184c2097c12d8ca084c30974657425f992e000c64c425d994a084c653425b8492095c6494249849a0924641424d84a20934639425184b20944632425984b2096c8049007187d096e0058c4c84b3091c62d42578492093c6404249849a0924638424d84a20934631425184a2095c80390051879095e0058c4a84a3091c62c424f8492092c6374249849a0924630424d849a093c80290031875093e0058c48849b091c62b424b8492317c125824d20023ffc61b424d80163112125c24718a50926124824b2006400461c424b8016311a124cc55048f2d2c628400b968e310a004c00917da002a122c00917d6002a11fc00917d2002a11ec00917ce002a11cc00917be002a003c009178a002a002c00516ea001a118c00516e6001a10ec00516e2001a001c00516de001a000c00116da000a10bc00116d6000a109c00116d2000a103c00116ce000a102cb4d16922d82100cb4b168e2d7a0ffcb49169a2d720fecb4716962d6a0fbc00b168a00220fac00b168600220f2c00b168200220f1c00b167e00220f0cb3b0015076659c800a83ab2cdc00541d39666002a0e6cb310015072e597800a83932c9400541c79642002a0e2cb1f0015069e51f800a833f24b4003419d9256001a0cdc929000d06664938006832f249400341959222000a0c9c90d00050646482800a831f240c005418d8f5a001a0c5c7a9000d06263d28006830f1e8c00341858efa000a0c1c77b000506063bc800282f31b0c00341738d7e001a0b7c6bb000d05ae35c800682d31ad400341638d0e000a0acc6850005055e341800282ab19e400341538ce6001a0a8c671000d053e31e8002829b18ec001414b800e18dc0024149800e18d40024147800e18bc0024145800618b40004141800618ac0004139800618a400041378006189c00041358006189400041338006188c00041318012186c00541218012185c005411d8012184c005411b8ba6002208cc5670011043e2b08008821b157c00441078996002207cc383000903de1c0800481e30dfc00240e986f60012072c379000903861b9800481930d2400040c7868e0002062c3430001030e19f80008183067400240bf8336001205ec199000902ee0cb80048173065400240b783260012059c1910009026e0c78004810f063400240818316001203fc159000101f60aa800080f7054400040798296000203bc0c9000901d6063800480e70314002407181860012037c0c1000901b605f800480d702f4002406981760012033c0b90009018e05b800480bf0204000405980fa000201ac077000900ce03a8004806301bc002402f80da0012016c06b000900ae0338004805300cc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27e46028a0083db126c122853b0bbe18120f5cb4f03d62e740f6460391fe00245658a3b1679180645c8b528197087406544f589ea2d5a2fec001122517ee5368b548bf3091430245f591762d4a2f9c8b716a502c605780b0869700041a545f180061a022f5c21702b517a610980828bcf081c01b4385800a0e1227bc4f716ad179627f8b5689fb13f45ab44fb89f62d5a0f8c1f1169d17760f58b4e83cf079c5a741ef83de2d3a2edc2170f050a2e1458b50851b0a345a84339800e0ce2147c28f16a117665388b548baf1fe45a745d58ff62d3a2e9c7f5169d17465398b548b9f091459a45cb95d22d622e0c009167916fe5718b588b7b22f45a945bb94d22d522dccaeb16b116de5738b588b6b2b945ac42e385c62d4a172c2e516a516ce109868c8b3722e45a942f9916a2d4a161c0090c15097e5a787b7156a1fe206ac2f901aa34a468f875f1a41091e67086eb19c503562cd82c31a16091c1618d0b0b36035412f8cfd19ca0b042ad825b0576099c2b882b918ee2de463c424799ee33ec123825e81ab338406a8ce28b6308ac18b82e88b572d4c45b8c13117510b65a988cb085907a60f48b4e8b53283c36d82a08b4f0e6c1d081fc84af2d5c2e38b5702fa095a2d2cda11066368a2d1c2c90cda082c41345a193a227645b2459f9542309454c45718ae2322a161c2c31a2515962b28fd08b3b15947e7459b8586345212dc25b196d156e2ad8cc68b3306b40da8288806b011401a83b68b2f2d440568323050d16565538aab0729164e7d58fad0ab22d5a2c8c91b1359163e75d83eb1d79153e109840d0a9d16366f988911be9162e78589cd1e1916261da80e5076d161e4a4839d13f116164208227040a160e00282008b0338c41648e2e8aff38047018df31bea379c5e08dde8afb274c5b2457b91e622d22bcc6e7116915de1b784fe8aeb0ef45bb83b88ae72abc29344f9871212dc26b44d5958e069c54c43f796a202b41aac5c7050d0c6e5a981b105de0b9216ac7bd0f8a07fa164c8f716a60c6c47e8b50857b2d4c17b82de84d306c416f4263969e059c18081e884b313e45ab42578aae1352128c2070c8d09363e887c903fd059e0b38355169d092622f845b16c5053675d83f71d79042e4fd8c2b13ed002e12685730492094412e8d4f04b20b2415e800b029a095c1318d2f1a3e34c467082690216338c69086f11969042e65d8ccf0216338c690872f1989042e66e8ccb19b633c4681810b1a2d0af615e8ceb05aa053c67f42c985aa053c1648d031a32002c6984573849635e2126cd8d1b1615cc6bd824d1af915ce12e8d4b06120c4c17dc24b1aed097617d85730586346412e82c91a0915ce69682c31a26342c6958d211736347a161c25d1a0233fc134825f849e339a12ec24f057a33b2127c2c30ae615d412e825f0ae2093a2bac25b197115ce2ad8cc88ae332243368c868adf38f40038e3e8adb39dc0028e788ad73a144a48e868ad33cfc25f8f408acf159c5aa8fa1157a3e8a2b3cb4f1f42150c7d1456596aa3f342648fca8ac73fb41228fee85a73fd40048ff685930af467882d30ab6095c66642bd8592158c12d82bc8ac7156c665424b9ada092c5a987d91add15867358b5706e239a2143c28716a1157e1ac81ff127627da2adccc3015e33122a7c08f010515265ac8afd109e2ba229fc36907360d2a293caa118522a6a291c6cb0c9e191a28ec17f015e21e414345158d921b2c0ff45059f0a14147c34513934630b44d5451196aa29bc6118a708a0f05ac0bc874a8a0708a45b14187903a061c410450196a20a3c14380a504020a8c14f8b6289e72d442e3844709db2d4422284e7814a0802223cb5102ea111a271cf0b13b63c32270cb5915c630b4574428988260a22148c29116a1137e54d8c15154513762648b5489b71b9c26cc8f30e91135e1958201009e0d5a26ac36f09e9133e5228a4703fd13363fb8b4e899701541ea41b383661f0c5a944c995fe2d62263c75904091316116822f03f9130e29c853b16c513065c2827089730a5c0b28272895f04244658047169d0b765a98241038217dc18b82dc895316b414d826e893f05ec14341d3845e020a0afc297045a057c13941a7927a250c0ff4191834e06440e98b64892b035c06d81fc890312fc1ef44799236282c4bd846b95f62692232c9a9184626aa225c32b076d11265358b54888f0a5c1474445850e0a3404d84438532080221dcaaf16a910ce4eb89dd040910be1368b8104e10d9e1b3846d089d0d664c88358885b2d4c3dd8867116d109e49881fe8847263c49889f8883b2d4c465841c88431b544c889f88823152c208441f904a2fc441143f391e60fca20ecb530f661b3447988b88837369c6de44159be60a746fa441186de0f82207c159030207fa1cacb0f07290b7e16f8b52847b3ed411e8fb68817232c471837d16a610165dc82de87ff3c2c2318f0c87f7232c5a9831506f90fd676f8ef284733d2c11c8f4c87a73f5c1e943f391961b343e083a911810eb61d68fe087a70eb47ef43d187a21d3a170cb5305c22ed41b943d197e21d421e6c7c115410ec6364868c875f20b44188b64875b3f6c11f8fdc875719ac1d243a990d2219c0ff43a78e922ffc3a543a591e61b343a44395962a2d921c7c86510c607fa1b0c5f716a6232c3d9836087071edc552438196a2)) (q (ReplayFast.packedGroup 6 0x62a3b9c241048607f23b8c235046e07f23b7c0a101951db65a982f703460dd23b5cda11072368a283c50713511da62ed81fe8ecf3c0c78c4085810a17a23b2ce59054e396a3b1c1bd06e51abe02b86ae82ab174c0aa85d48b832b142e047618f621ed40ff47419ba2379a39fc6930b65062e224818b0ba11cf65a9837317520b8a326c64d04a11cee3a98bfd0e991ce648d8b0b13491cde35685b28e671edc3e982bd169d1c6e465871a81b3036406e81fc8e6314f402383b48e5f0a2c5d0828c8e5b07fc38082508e4f17242df4723918e1c6e3d988c08e2307145b247098382070c14447078f9e06c417c470585f2303c2fa47038ca209420b8cb51052e05c435b47018f961f1c0ff46fd835a07f237cc0af015a1d2237bc31505d11bd63df87bb03fd194e32982508de7294c5ac46f1859202bc3a44699882e036434c41a182c206842f546c98f9a2b1c54c46c796a20a64052828a8d8b1a743ab8728833b17640ce84488d8724542fe46c1918e1afe3e088c08d7b17342df415b8482056a35dc2f101be08ac17446b995fa16d235bcb51051e2e3414844c9899216d235ac7c1155e2a92359c35106951abe01d80dd034a179a354c36d06951a964788b508353068c0d482f88423084410a82008d37254c4aa84488d3302ac0e9c08b03a513262648b548d2f2d3c180816103d11a465ac8afb148616d2347c4d30d051a3636f85b28d17292c52681fe8d13251c4fb46879e323c6c1ff8eff1dc63baa342cb530f66231c2de468396ae171c0bd84f48c6b3d947bb43219eb63cdc190462b8ac23c02314cee71e01189e7738efa8c4b3b0476b42bb85763aaa311ce971d5515be74b8eb08ad715bc2b546219bf2383a30fcdf91c290c361868de28c3b37346f1461b9b9a37a217ec2fd1b7902360468d988c3336046cc4617811a364a2ffcd811b2516162c0862b1e4916062b686291e2515b62b086271df915862b086251dd1158618f86231db10c7e17f85811d850bfe15d856d1d590aee2b082bb05fe0c7c73045618ac23a6215dc5670576188471345678ace187c70845678ace18746fd4567861a186c6f2430d861a18646e7430d85fa185c6df42fd84960c346d4424b811a0bf46ca408d85d6092c6c14037801e00341038055068e00da041c21301ae023412180828acb20e410f85848ac72d4c3e588f30dc622d22aecacd124501962ae806480c317fc030424f849e18d2133c24f1a1e099c2b38d2685d7093c17585631a2108f611e85648c6308f4318462d8c5a18c2340cf831f2519fe7c08f928cfb3e0c7c8467b9f023e4233ccf611ee119de7b08f6e8ceb3cbc19346739e123c7a338cf071e3d19be7848f1c8cc73c1c78e465d9dbe3bd232bceb71d99192e75c8ecc8c8f3ae4767464586223a8a13fce1b04fd190e70e827e8c8337c4702463f9bde381231ecdf11c0d18ee6e28dd88c73371c6ed400b801636d231bc00b1b6518d668782ea849f18d41278ce88c6b339467e42d39fca0b4a189cfe305a50c267f28fe885f73f8c7f440d581aa367215cc0d51b35002e06a800b1b3d097615c8d8481ab18d417d83130612035412e8d4c8c6b0ae46c446338572361a169cfe705a50eb67ec83ac8acb3f242b246319f8e15922cecfc50b3918be7e1859c847b3e7c11e462d9f3a08f22b8cf9b0ae115a67cc85708ab73e5c2ad43279e7a0c9a192cf3b064908e679c82390ad23d1211cc2391ea118ae78786299df2189e77286259daa188e75f85819d5215b62b08e948623399c188430f9cca0c3a181ce63060515ae72f82fe8ac30c7c2b5856d1cba1584736456d8ada39ea2b5c56b1d1109fe716827e85eb38ac17a42c19c520b022b7ce2505750c7e310831f0ade388c2c08e328adf15bc72046219c1a187e6fb861d9bc2186e6e586199b76185e6d2830d9b220bf61258d7e85d73494133424b8ace092c18682fd1a8a348c175424b849635c22b3cd0d0ac7339467c425b98f2096a194cc7704b50b4e19482d30ac63fca169c2d31ff50ca619485670ac63fc22b3c2d31ff108f611e8fb30ace3ea211ec23d1f7915c62b88fb10ace3e9a2b8c23d1f75156e2ad8faf0ace3e922adc23d1f710c9e19385691e910c9e11c8f54864b0c942b48f46864b08e47a94321864215a47a1432184723d3a188c3110642158473a43218ada3a0a188c56b1d210c3e18783110ac239ca188c56d1d010c3e2b58e8e86070c0c18785611ce10c3e2b68e7e860715ac74642ff85fe0c0c2b08e6e860715b473e42ff8ad63a2a13fc27f05fe160471d42ff8ade392217ac32705ea160471c42f58ade391a160c3250582160471b42c18ade391215dc3210576160471a42bb8ade390a15cc2b9062203546a483028573092c6ba426784ce0c3c17f82f51a8d099e1258d7284b70b042ad825b0576099c15c85708c2b29343c788570bb5184e79a8a111e65148e0e781d1017a112a222c2d5034e07fc3338522837311145a8415b842e06e40bb815a8afb3c2c78684e30af91846109808b0105183e5a988f30af118362ac8aa08a7f000429f40cd84260334053808289830a5c0b284c10971182e0758241062e17dc0e082e88c13081c29144ff96ae2b241b784fe83a7084c0e9400980122cf21d8c21307610df6465837c8c0f2d4c17883408c0b34843af8d1e8bbf1c9c5fc872c848b) (q (ReplayFast.packedGroup 6 0x2d4418b81b892bf1ca45f7872a82df20bc0b7495d91e223024adc949101e0ef242dc85d10b607fa4acc99f134211224aac18d04091dbe010801f0032110c3b748459ec63d9c7bf86810c5a0eb43f583d30c5e21142b4495392fe283c4fc494f960a173a4a5c59b183a17ca497c4cf122e17f2496cebb17a63af2213c937084d24ae5178748925328bc493ca0f140507be5a781f116f607ba2decb5305f230042de46dd8dba338c0a78d0b10e6034467b82ea924b06ac0d781fc9247093454c492181e20802037c26b00de09c248fcde71bf91e5e7be8796842b010410a81f2923b280460189f68f272c043c9491384f225142fe400991fe00223b7c3330edd110e14b84428f6b2d543c88448872f070c0068397007a1ed2488cb5303fe0ea437682f88aff380c2bf8ddd1bcd0dce1728b8f06e5243e1ed8bc907b1243626886a88f6b07f424a85e68cd319a43da864f04a1142e2858b62921725ec50789f892131ed4304449f96a2171c24f435b86b62d4a441cdf3110637d2483cb4f05ee1772482c3b9178e0eda481c4a116c524062c48035040123f636b8f6a91f7025c23c48f78f722d5c0bd825891eb1a74102454d96ae153427a48e98a1a2d5a472c6ef0dda07fa2ddc1670b75237e34a891703fd11462298bc908a1234e4698b5491872d3c29e88c280071ee4001820091b727f4150848091a717ec60485d0919f000c23682009187011c0f4444b8716112a45fc91715f626b2344ca4b0d1122ee5a8828f170e0a2a361c4a50e611a2649886c2844b27dc34488ba844308841128248917b251c45dc945075122e602183b68e0b2d4c164832310ee1c12342c68516a522de58b88b68d0b23bc34248b796ae225c5a847378dc21cda45acb530bee037c3b142278802037c25887a8843f36846d1821f044e0802458c4bd115b02b422644c78eae131a454cafd16a902de0f480b70bb91d463a68bfb0ea102e613580b904dd229e1a983bc914b19ac3a648a388060db435948a181f2080244fcb4f0f2a2abc2e9472391e61c8a44ec03f035e07a23f8ca2f0dce27da3cbcf8d0ad218ba1adc6e706b51e2611882048ceb2c043cb46138f12269a2d5cb530db616aa2c9c6130ce90c863f886130641156e2c9855a8473184c11c4633865218ca2b5c7650ad50c0e3b28302861f1d9418746458eca191215cc32905710976194825c811b096c194808c81ab0ca406a456184b61d9419485611df50bfe194876504b60bfa15dc25b06521d9415d430d8652096c186456d84b61d94194856c863f096c1948765063e3b5a30bc25b0652185a2b3c32904b6159a17ec32904b60bf2125c32904b6092a175c32904b60baa0a7c32904b6053a31dc00b0c7518e600586388c570ca43b2825b0c5518b62c9862c847b164c11e46318b2618c22b8c5930ae115a62c985688cf31fc433c46778fe219da192c61306490c9e3098f31064d226e3f88f5c8daf1fc47af46d38da61b5c0ff489782f617aa44acb53062e181a449c6e1132227da448c1fd05120db4226488f91922202018c1e9006207ba446c1b7037607f22bdc57b16a5222e5a982e5172e0d22365c6cb0fa20942381c6cb0fa21c0a444c1c1038607f2443c4151c0122165538aab16c9220e45388a50409220647987cd11810dc61b88b5690ff269c61089a890fb26044c181fe8f27283c3c9446f9be60adc6fa446788ce11bc5b1487b87d2010c1dd48798c1a2d5a393c7270b8e21de42f8b5090e734843af8d1e90e3059c3ca827290df17dc4fe47e78d161f9c0ff486d96a606f4426c31505c921167c78f751ef120a65a7864f11b2174a412cf850f723e1a40fcb53062e0344171481784b60ca412585a50835205650786d913f1204e52185b890232d4c17b81b10691203e1f283e716c52036195836507bd10fe153843f0d42269204cc09701322692405c091053209ca404c315069120162c78ec88fff163c76247fd875a18bc1e987ea8ff7143c5ab47f98962100422647f7897e28bc1ea47f5955a2a8a3f3cb5515f618de48b844880170ca431b87f51b1e1fcc3f3800a8feb0ae400547f3843235ea3f8cf570de63d62194cd4102ce350a12dc7f104b6196c19447f1969e0ca4025825a8fd73fac16947e784ba03522d9c6e10d5616ca3f2cb5301a20c743b647e181a206bc3d147d983621f5e2a585368f8b16946be47c396ae0dbc3dec54b09e900e602680390bcd1ee65408a7f04091ebe508849904891eb60ff824d0dc91eae25f8a2d08ad1b96372866504a11ea624c84908f4f0dbc25884568f4b1b8437281fe8f4701543ce47a194862bb23cec03b0bcd05463a781510e911e6e5ac8b170b6d1e663ad875d16c91a9e3ab86a70ea51e5e15387938d3e26923c4cbf913590ec635583b08f0f2d4c0de8507863a0b8204fc36b0695021604f808482d305a4283476396a60bdc0d8837484cf0fc4100424f96a60c543b1416f905608120b4c16f02d21d2a0a7c24f029e099a3c2cec50f073a6c75747819b4221146d1477f9f0a2a047c342199b4208646d144fd9e1611cc786425996ae09645e584fc8efb3d9c7bc477b9b4221046d147799b9237420e7c25d1b2e36ac6d68da10bfe073c3028329049d1dde6f9889d1be910ce78584331e1905ae0b5816913511dd64ee89a882e726b40b989a483172d54521891b155a) (ReplayFast.packedGroup 6 0x19a2588c443040202541394b0988aa2e3422b4b0786d20f52582cdc9082a374448f4b0396a60c5c075873c95ff0c0440545c19462170257cc4bd00b6154c1c583d495e7091c685887304950a46221829085d7091c1754ab19ba6379c5584af191363aca574c933127207fa573c1fd01561132572cb55155a1742156c32b055a203a4d1c9a31856269a175c87305d52b8e41f84b115912b861b184bb07bd237e30988df08c926f618288ab05c9126e0b384488927124c24d4815902a26f23c4c46d13ae1e22456c5c7115922c61b785c711612b7e0568ada95bb0b046fe8e1295ab100c0fe405f95aa017c4c8892880fb01f41434adb889a2f54227434196a60bbc1a0476582ce07a212dca0f04b516065a98317065308ac445425b8d3e26ba11cc6d704720ca43b2825b0b023ca2160c6d705810c4636b83108ad71b5c2b542f58dae0bd2321c6d70c8509fe36b827e85ff1b5c17f42bb8dae0aea18fc6d7063d2b66241848708992b5e577879895ab263c494c6cf1251090624f824116a12b4626e85b88f131e241004acf8f9a23cc4104acd88060d7c1a54923958e093455246158f3e185202fcac71245016602c805f089901ae22b806b08992b2e2e485ca9593125c20084908def0bbc37b4ac39d6a20121a1cb5912f60d0a523c6cd119223023c7ca470f1d1fae7758f050ce6164c33d862d075a1fac1e9862f0ad23e347be88fd133e3c6434387798b163bda2bfce010afe16343bc4abd89ba2bf41354ab791d21fec1004ab3942212744bd89f8908f36844238da2956310546fe40038ff6000a2eac15512aa1752342c8490d09099e75d8ebd029a099a07ac91911a5018603080f495530014102472390aa1c8a001c8e900052a7e0488108851b2d4418b828d01360a1a51bcb570f62152c4b0c0b30bc923d633c85fe866f23d419b476f81221dba3dec9c7146d1ec63de8b568ed304d409c87b10f1a1e7c3b4454d8142258214dcb5702fa153214ac29b052a2d8a548c7d30f6e2d4c17282ef169d22ee5a8829702ea22ea545c54b10f12a161ef8b7d07b52a0e5548ac11549215e42b885903fd2a062ab805b07a929fe2ac8517154129ee5ac897b0b7d29e62a18b55155e2d3a53bc0ad0966113253acb591486289a36bce21060a387a06ac6d701aa29cc6cb40d581aa36ba539cda11b462ec46c74a719da625fc76847698d161da2537c2ef01d606c42d84a6d845a134c44b4a6b96a629a63e685bc94cf00b401581f089931324532ca4316a91a9616482e905c208ac3524a6396b22bbc3d1464d926e1932067c1b5019d1b7e36f86e303fd297602d84b707a925a61008443012a01c6036807112d2032a52dcaa318222a6252cc5f7037a0ba210ccd7d0c322d3c6d58dad0432363c2ff440596a6037c17b8b53080a0dd252bca11135129565a982ef0ee20b7a37bc22b0ded294e47886cd0e9d1afe47886cd0d7d293636688c094933c5478b858b1dee189a520cac7070528fe5a982f1092a0b7a51ecb4f10561e442ea406f84e201bc05e832a9477012c12848eb91d61d6c3a94a379232184a51acaef16c90b5609b82d48937126c5b14a3396a60bc406f82de94571344269883e945309c45c28272944f25ec3204a2396a603ac3c34a21930e28b44fb42d585aa1822502cdf3056637d22fcc5af0bf127fe4a28947071d0b965a982df17260b92320cafb12b518f6320863d1be637d46f58ddf178237724f8ca0b12f6280a4f3c94715351c460ec871093c7004400b828906d212c42264995897e0da4226495b96b216d460f85b890132d4c0de88088cf3342c123814e8cef24d44ad4327864e19e2181c3270ced0b06160830285730ae46d746d781aa36c233cc6d70cf1161636b8f6c864308e47888f2886230c843b2825b06521612187c30f0eca0c4475248e3861e3a8244dc30f1d3d08e611c889a864b3cb4192483f81da265241dc433107e20ec2be45598ab22d5a182c30511c62d3a497c141125d26865a982f10ee20b8a3f3c7e716a9223e366888e839f091c19481ce931317dc17880df037a1bda409c4b1097e2742004cac500111c1618e87048f47204c5ac40cf819e1e8a484cb5706de156427a47338f9a1cca473c6cd11ce1d6c3a64703873626820d2c9390e05014e02981a487230e4426888a28e6f1994484468993121cda285c98f0d1114167c28f870a0a142a1b9c37316a51866319861893b31004258836f08a92756201845893a3283c36789fc939f10043d349cd922e26ba4e5c21703f9262e4c58b509393251c4a281fe938b251c13c49bd884209e24ddc4d109a607f24dcc8550b6926c657d8b5893571b6c477885f0e352686268809e933f3cac192434596b229441a2499d8cd620724cdc0570bcd0cb6075832c93332d644a382790b7d0cb6375832c932f290c57d85b8932b03bc0fe499381be04224c6cb4f0c9e227a3c7c78f0bb51c0e33287028d971994365498b862e0cc24c2cb090b9d25f625b849092f303b42f4432d941e0cb24bbc0e301ce07f22c9c5930ced25d61b78b5685f32d4c47789470f9a0be20d2c0cf034a1e7217ec24b05fa106c10c8d8e92e314f4407890492db283c4fe496980c601a413749679e2a259644d8f2704710be642d82f892c729dc7c3472f8e5e2d42038c07100ee09ba036c06d00e609ba4b0c0210032)))) (q (q (ReplayFast.packedGroup 6 0x8ec70b82f511363acc7648b4b0cba2d4c5a8822b1f7e2d647ba8b570d223d8c17e449387c6229a17ecf2116a2171c6ef8f951292251c4a2804510ae2c1470982c10f0a2d742738f851f0e13a43638ab68263163c7498e0b1afa097406a82b716b633dc1758219169a375c31e827f0c8a3a9c32b86410476385c17a889b1d663b245a5865d16a62d4411584151bbe3efc5ac8f7516ae155c6c788130aaa151c5a782ef1dee15647ca8a790a822dec5aa8f630d22290c5508aa30fa61f443e4804d0b02222c68582c9061621cc1238493156204c4709850505821e145ae8ef11e0619cc3438945139227d44f7830310ae058c3a4867b1b92200c3168da3075a0aec184886105a60c943cb404d92923d8c5a9822b0b8e0dbc1778e0b1f2a3c844a289c910ae084c5828e1305821e145ae8ef105fa139c7718f851f0e2b6c26084e511d202945ee88a3065608040fe804d06ad19065aa850f96b2290c32042fd9ec63bdc78186730b262d5477586871dfe267c7b182fd11fa3e147c3877f102e143c467896697bb058444b45e781de179a5edc36f0512027c5734bd98aca368a149c0a505252f5e7628b5c920f2d6458088590b690f3e023890687830f041d943cb87960f3c2ba43f987f20a525eac5ff083501a6034807708a11e5e47e879707a5179e1c685e69207203c4814bd3897e0f1c4fe8a111751240e4818ba8912b2d4c0688894870b0f8c1c240a98152113242ec85d16e5165e5a8822d02ee165a5cec85f0b7909b61368b9d04dd2f4620d8dd2979b106c30e4bcb8802114e19f8452979302cc1454bc79e163c3427e87888b3b16741e9478993ba1e2259ccb3905152f1630e8b1a97873abc77f8bc19d8a2efe5ae8eea87e33aec1f88ebc8fff1ffc5ae4b7195f62dc20b5c75702d61d4a572c91b15c92ef65a782ef034607ba5ddcda11b46087c10e883894d32d4c4778a68913b22745a744e79dee3bc43fe445388ae114c1b184e69773384c16048a18836374c6f343b988ae01ac4504045808a0fa41dc428d815a0a32186ccf71a1621cc18647fd9e0619cc3438593133e19ec47e8f7d1f1a15a43fe4bb796b2215c1a14bb5927e017a02ec66d00b90d2e1b4834a89270e24249880f07752ece035832a976311f41da4bab8f0a2d725d4c3bd16f60eea2b3c5670ad5298653089ac8a0f2d4c0758506974f246c57d817290573e143dc8f868baf20ac3c885d68d6b290c35a4ba3833e26b2430ceed1dfe29244308f1484a31b7c0ff866704a1197e06882f10b61193632f864c974323cc2bd8c190b350aee15d858f0c492e7e3118624973712741da4b9996a61f0442a85f287630e3c1d84b9782e213b25cac005098d2e4e0508200972327244854b8f875222022efc6550eb2177a35fc85f0d7d2e3610384448bb71e7c2ed4b8b969e1edc5578a3c971323bc4604b87969e20bc32a84cc96eb363c5ba4b858466217c16f82ef16a51e167538e930b1e1e123c7c7c90f3e1e3a5c1ca0f0e492dd630b8b7497030c2c1744b7d8ae21ff239cc69f0e7121b65a9822b10d92de627e820116ef3c2c2368f0c96eb106c3e282468fff3a9c74e8eaf0ffd233e7858f0d09fa233c2194b738d2a0ec25b8c91b13492dbe239820096db245c4d24839907221041024a6d82c229b25b5c5cd0b712da618288cb01790ace6f982b31be92d9e4e48b61945a280a5afc1610bd524a649f892894e33c2c2348f0c8bcf00fc2f383c9077121861ff8ee2908b18bc1e947eb92de28b44e84639918a2d9217ec6390fd5091e430824705f908e65388861048e08e2188ca71048e218418848178c72211236bc861048e205a312ca710c491976538865c87eb29c41fa408d848e02322b0ca71048e218436b85608577091c43082ba861b091c430830c8adb29c443082470dae15b230bc2470c2d159e12388610acd092e123824a829f091c0a7441b90c2106a31dc8610c75002e430800b1b8a376a315ca7110c2091c36b862a875b18e41d643d38c720f4a5aeca711db52d6e4308dc2969b21846e04b4b94e23b7239cca1d0e7100de01f803696931b6c460431f893a1cc217fc86114e2091c17f8625110e0c7a3fec6390c621ff205ecb4f02ca07bc05e82708f732adc10e87b88de32d440ba8b51052e111c378828a968b2d545a28b59128a251c1d48b3e968f001c5b14acf8cc2210456745bb82ce17ec61985ba968b2d6406f86e912152d0e55787c115352d0655b84f6967f2d644bd86908537171c14d4b3d945e24fc4fd4b3b8cd62b1c410461f8c3e0b0259cc17f10392cde53c8a9a93732d6457e89b8966b2f3c1d94b33897e28b42274b3184020cac1a683ba965f2ab45218a9a94f716dc61a8a7a914b28bc45240c181f2030410046c191e22124360492180ea00cc49040f181e213ca25dc4bb05851aae355893a965b2d440be86b6965702fc05d81f09653171c43b8b58910f24b4753463996ae3f4c2e48fd4856f21846e1863885670adc159820090c336dc1198db884772d446ef8deb110d08ce11d8b5310c208cc5a84b2796a623cc2cd4b25808a0fa44824b23808a112a590c9f313d226b24a0c8fd1ef924ee49d894103fd2c7e02583b48dfb06d437e4b1d89822c4258dc6210ad52c6625f89fc8097196c0258b4e810702ac20380828a8b0e2c4078b630a8a0f7a334c6d91282) (q (ReplayFast.packedGroup 6 0x255a5d0cb4f0602230a2bec77708de218a238cf0d08e215f25cfc04703561a5a2a0cea70b1e15025c4c8ef0f9a2e225cdcaa3153a1f4413c498996b21a2c4c4492b8cd624aa184ce9b17850b4e18482d2971323245a4421b843608025bdcf1506492dbe5a9831506512d9e4308324912f23cc44b4b4b96a606c42024a6d91c63aca489cf17064906b60d68b5e832f065c1024007800e2d92426c1ad14d920de7538e9d1d5e163c5eb411b95f62d62083c10702350c7e1c9831e86272bec5ac42fb85f60c4a2d5cb5310aa23242d54835907e1bda355c6ab12551ff641a883716c918d60a785fe8c2b3acc2cecec916b5029e05385e88ab72d4c0d1884c87fb2124523423d9ed23de47c78569047a0c24169859d0ab63e2c7b1863481f32d4407c84431792080207cc0f906c6113a1fcc6ed11ca1c0430a433796ba1ff2156cf051e31088e6d082231b450aae14a83fd07f106e615682ab101d052601080a1814206e20a3c149028e0cda431cbd91b4108b60d5822c80073e140018f869073368441c8da28ed3198441043b1828204cc1d846bf91961afa321c1370282244a0a2c14510c61da21cbc011001e0e5a187c643061d09fe13f830e8c8b190c32243ad84fe1912184c3ad06110bee1d682fa8cbb2d2c32e4b5d96963bc25adcb4b1ddd0ae615c8b5a81ab03545ad42f59c320bd25a6cdad16992d1e2e48b5695c70e2457147ad93921eb2257c305095d1e5e3cb8b52845b08b45ee45798af22d4a17ec2fd16a52b9e5d08b52959b25ec49445d78bae2d3a14dc29b16ad29ee53d8b5894df17dc5374a278dce1c8a16ac13305a90be64a282f8932b11842e38401096202941b78458925f04dc4974989944e2d624c2ca2d132923761158988909723744c2478f90961e3a2e0c8ff0b8126f611989bc8b7716ec5aa434f869e2b3253fca7914fd1a163428b52855f0dc415740c180ee030201bc1af006d2ac64b286291e29033604580cc943f287c4a746f783461bda53bc16503cd29c67598ec8812b02540654985943e2612532cdfd0c3d0fe61fc844294c314440b3826a94bf2d54556891b0891240e51689fc86532d4c1778328914f12345d846d58daa1b640ff435d865608041ae83dc914708ac581441b8836186a12dcb0b04b5225e332881c910728b43d289fc90d7283c3678b66902b297c53048058d5a0f422beca71168e15f210cc21916991fd67638b5c8f2f1b345d047898f9a2e2208dc11b16c50d9e1b38b6e87972d641e5895a8f0b07f43b988968e57131c28a872a8e931e145df46f186de2eca33cc67905d61f9467b46c586562ea2320c4dd134918be40a8bb4806f039c01b45e78b6a2c045ac456b8bce15aa2c1c47313510aa667b8d7d169e342c4398246854b37cc6fa888305520a942c146259be637d415482a50655188649f84e48af323c42bc45f58b0a3df22f3cbcd0c4116067498ea70b1e2e7a2a0ceaf17ad01365aa804d16b2156452189350fe90d0618b834088d31dc417440a9896602a222bc46908e22d8a124c4010492115a273c39f0fc10f2e527838f16e609e21e4ce1705e90f067c28ab71f0d0136026855907822d644a2894707521a445aa43c196aa1f3427242fd909223242fa42b788e61e220e7c047173504c645d86f0809b01340e783cb0261017e49f8a4300bd073e026855914f22d545ac8a43127e2a8a026cb53078208ac5aa8b5702622d3c023855916b201343e982c102b23a4c7058b531d4e163c6be825d0aae363c24e84a51dc60f0420a80d516b60adc2878a4309ca377c4a48945128e18fc2ba8045176e09fc1f184f31b92191418b8dd50cae342c6f583f5039e38045a68e1705ea226c759880516960bf21e0cb510a1e2d52186cdab169901365a78131008e01340ac8a11093a0914098804d16aa143c5a888950cf208645a684e682b30f041da404d96b22d5c2aa854706de04c45a78b5305de156453c854105822d543e887c90d22143c57d8a4304662d445b58aa31292013424e80df096228cc4458ba906160f24481879d061a13bc363832b13d225144e48487176e056422b84c108e21192026cea70b1e3a4c7058b4f16aa143c6ef8d7d04ba035415b8b51082a18fc13f86450cae2d6c09888950cf208645a68dd70476385c17a889b1d663b245a5865d16ae29e42ac8b5914862a8c4a4869105821f243e88fbf128a1e945e98f750099139654e8c3315310b0653c8a65154104c64948b571f2a204c7ba8fbf0c8204c4272862507122d442e3836f16a62d3c2c081af03562f6c1448a771ec60b022c0c38916a62d441158b4f05de16042f3830d1ec60b02312c69116a91396098864119ee0bac10c8b4d09ca139c5aa44e5941e09121e9c28915cd0c362e38bdd17b50b062c78e931c1635f412e80d5056e2d6c67b82eb04322d346eb863d04fe191475386570476385c17a889b1d663b245a5865d16a2377c6858557169e21cc5ba8ab11c260b043c28b5d1de23bdc78186730d0e0c0c5a9822b0b8e10546c784ef09ca1b1c7c2867b141e1b3c31683ad06120b4c1e9862f0ad23e347be88fd064a218431286230ad6188430e830d1b9236846d1886b0d8a159217ec7d316a62d441158fbf16b23dd470585590d22290c54c8f6305f9139e5a7858f1d26382c6be825d01aa0adc5ad8dd70c7a09fc3228ea70cae) (ReplayFast.packedGroup 6 0x168c2d98c24813f0c4c4d282a7013e30942d98b5885572d4c3e0894a83072d444f989e9018a251c4a281e1030624fc49a8489091e121423e89490dd62d545578b5914860f84216873510ae0ea43db8aa105562d545218aaf154225144a3842d127e25242a9875b06262d52155c31312be1d643ab8b5514862abc2dc85cd055603b43ac875716aa06c444483d911a614fa1ecc19b098e05bc61442ab8556152c5ab42ab84562d545218aaf0a6e14f429c853b055617345aa8a43155e2fbc32d8b8b040a066c0ce816711a60eec1f488f70a7e20fa155c7250bae0c14102888b03360674164830b0632059c3ee88210cda0f6440782ab0b5a09c247bc5cd0bd622dc0b6845291a72d54153835111a623dc41f475b96a20c5411585b90b9a2d8239ac9f316fd10b65a9842d0f820ea45f943e181be2d4c1d4898883072d645438a8f127e25144a380c513de27a44f9894907c20ea45a9818315a6265c5aa418381be1bac4af8489090a2d5c3ad875d184e1cd40c143e193e62dfa0f0c945128e2d641f086f303c22d5c5158b55155e1edc55043e196a60ea41f045c994920c920f0c6eb129212144f989e9091227bc062893f16b2037c4af8a8716aa1d6c3ae86f316ae30ac39a81e103062b0456b418396aa15640c1895b0f4616d42e4823302621bc4560837895af2bd456b4c2b8dd6252424289f313d227bc062893f16b2037c4af8a8716aa1bcc6138aef15ea2b04562879898531e441304c2796aa15640c1895b0f462d440ea8ac10b9a1d6c3ae83790f32071c1b784650ff20f5433686f88de31bc41b783de96eb156455040c5818a2d4c3d988cb06b525865ba896096ff1a445aa43e196a61ecc1f0494b96a6232c4a54a1b94362d62072c3dd16fe0f7a062c489129203145ab8695184a027c1538b55155e0c4c0724c25907e085c4e445a386a2027a062c947018a28ac5ab418391c2173a062c69f127e121434a89c9042e20fc062869513921a743db89450de61a844f9894916b20fcc0c18b5915f62d520c1c95b0b6a2d44119840f03062d5457b8aaf123221e40b783df07aa09841f483e30b460bbc221832903ae09ca611cb5311e60ea45354b7d94862d522f2cf891f7e2df227dcb570bca2e9427d4b4b96a617dc5a546e3860a21b226cc6650dc61362610c85f16a617dc0d88b84983b2d3c46c889e973b2e745a942fd85fa2d4a60dc6e7145e042a60cc23310be215425c8b5097f72abc0238b4e9687155c02d8bfb1501294e5218b4285230a445a847f195f6294a128c6cd04a2193c2af42518fe224ec4c782508f6b290c5aa43778f6a0ddc2e84c1784560bbc260487795fa2d622dec2c9063a0c8c5a988770b79304e55684de97ab0c342d282188f9f06c43e78b5292c3363c5a78d7b0b4a2f5227ac96109e930463e08b4e8b6721942d940e181c20f8c2ba4c0f8a960dac1ea4c0d96ae0dbc51b4c0b9e2e25923f8c93b0fe130261a983be980f22ec601c20106560d945424b238a7a006400d8b2298032d4c3e6860e87db0fb414a4bff92f616a241bc5a7106d1e4e4bd879297fb2d4c380860e95730c04221807102ca10ba4a7cab9129d07ee0fd81f907a92fee5e783d681cb2d544a389c9099e03921a5c3470695266e446899a9207374411d8ded0afd1ca634f8a0f0e511e9636789028ca707fc3d2865281971184051812d01952fe6336866b050511662e38458915b0a24456406b89620dbc0354ae595ca2d525fbc4d309a203625facb5706da134414d4bf18b8e1a64426889094a72d644bd85b493b72abc54d44578f32294a003c9d308ae276c003447188e23c2a2f4cb5906b216d2047c08f0bd1087e10f85a5169d2f1642f85be903f2d4c178822b103d28366e48b511bbe10545e2494f941a253a5efc0190036007427c40578716015a5ecc4bd05051efe5ac8afb0f7d2d860b883f117bd0d565a8817d06a92626479871a90bb196426647bf8d1616d237ac5810c4d14364b78b6087c3232c5ec42b58dce1b0202bcb5516b22bec36687bf0de6015c485897b0b6a219c43489c880af12c45ac8b5515f61efc379885d0b72256c5a885cd0b6a21a4119855316ae0dbc26984d102fa13dc363805717e21bd448b88d30a1a1fec15a40578d8e2d440b88287065602ac1f0805703f907b62d781ec90bb25ec5ac47bf96aa1efc12b8b508f7f2d644bd88f110be21744c487bf1499287e263895e94370ea42da43f187c60fc2466cab9143d06e61f183e9037120de06781fc8563233450d41b9856206e21f8c36307bd05365eb883707e205341598b1a947b051c5c38a3d040917161b28200877b203c26183bc8977171425d4071888601c41004bf391962fca526c8cb14992fce36985f297e30b2418a8bea80a301441ec4af796aa2abc52184489437286c57b4bed8dce28b421389f095ef2bdc2e74997932e2d625f5c8cb0d9a180214fc29f101d0ad6100832b00a20f82158c2b5056208024b1c9631f092fa64e48a0280e302440384be78892103c4d24be58cda243a48fcdd1123e2ee25f1c6190b4a0c32072c78d0891038607080e515092f7e2768bdd80a20fa44874bdb896212425ecc6db0be52f4e6fe82f48c2b226c30a4bc98ebe042217ec6cd05f92ece1758bb297873b2432e4bbf94f211225d9c61906190f3e1e78b4e976325ec5ac49579236))) (q (ReplayFast.packedGroup 6 0x886563899c84371174110821a88b712b422d8b0889d712c41f844579b9210542b343ab929224fc42c43a58d260f6208dcb59023603ac540411b94c21f345ab811b0de62d5416882cb0dd223cc1d28ac70d9219ac1d58527127a250c473874d015e2aac55383a90eba115c5a38acb0c062b5a22bc5cb072a2d441aa851d13390e9637482cb05a22d54112811b16ae274407680ef0de629c41d2822516ae298437482cb05a22d5408d86f313a203bc0768a71110223443e6838909620dbc2ac8a8b09d6139455386f90912146c2268b15161e115a540c6e913a1172e3018ad70b95115e0578456874b0e24258836f07aa00bc1f8866d09e60e9450480af089a2d1c2704a718712217c59486f894c32d5c08d86e9145625b251ac8670b4522e645c84428bf328444bd89fc80fb0894165807c8947128c2fc41178226045c56d496d92f625b21e6caaf0799146e4f98945128e146a1c2c33f06a60e124e8c97b13a1285e5aa8afb15c901f64f1807c93a3283c4fe4909928e2e3a27fc9490716139208dc7cd044a2d5416882cb16ae0dbc4e884b116b2290c1c4811b141a01a4059c4ff1212156456380b307be00bc07b83b9141213ca37cc4b111e62d443578447093e02bc37c83ab0cda0cac1ab449f893e2242506cb29159527464e8897b16b1282620c850e8d670da4359451b875216fa16dcbfb14f2146a034c2db05ae037c034848d15322a9453c87d6844b08943f580df141915362a68b5092ef0dac540451b966a22da0d0c177034110ae2158a6087b71bcc28d8b3680a30cac2ab805110190d96195836507b50846011801f169e05941088bbc92bf059436248c187c6257a45bca7917f60ed22e0cae9026508965ac89870de62d5c3938a7106de28b447982d105961ba43e6822516aa2d642e787cd145a261c5ab86f30dd222ac46285c1130e1bcc3ae8a090f4a03ac2d989c30b7d17062e08a871456134c26885bf13fa25dc4e1870b0b65089646088b710ce21a411284470d5e27245158389090a0cac54c855907bd17064c383790b8228d43d045cf9556234450b8af50b9d2a1e5608aa7154129c65ac8b570de61ba44e58a2b127e2882133cea704ce195a52bcea704ce29c24e5c93f0d910d7649f89c906ba272a524c3e307d225a203ec07d107d287e04381f2818f12c45e54029818e00a40fe47a5930e1e92506c6e912de283c51687eb00d2280a4dcc93f1835266e05780ad125723cc373892a931314f41c58b248d0324d4597423d8d0208f24b0c36f09ed1d863b085da92bf0d4c1dd495d96a608cc3e6860e92af171c448413982722d3a4a5c02100460e2c19583650a962a1247bc85916ad234e153831e8fbb0cbc24b87dc919b1edc10c44f981b600f427c48c996a621245a987c10af122de42f895c916725144a38bb68ddf2d4c0d784048ddb1a2c4dc43f98dde1bb434583f9131e26e23dfcb5913021efa234c2ef08d122a65a880ad052121de5ac897b0f7d21ae29e80470b11216625e836f1501205e16488f9051d203640682008fbb03ac4be477796a60bc43b883488eb710043d44095814a025239ac6eb11660d22392cb53103e2eb444a46e3943a196455d89568daf171c1e9420f8646016c1074695941e1a5450f468396ae0dbc34146af96a2008400c822b09e51a5e17589608cb708ac178880a848f1b5c1238b4e8ca70dbc0b6464390be1e222f5c5590a96296a2ebca57054e0ed22e6c4150eee2d422d9c6cf145a0f422d1c1ff0cca1cb22c1c38b163d0ae615c8da101aa09746be8d7b175e368a079c6d101e50ef61c583bc8ab7109c329453f92de21aa03cc13500f113e6008899a891f23245b4447d90aa223a235c8cb0dc510b6366898887fb2fac5a943e190922e220a5c8f107f9051e0a58146858314f416040cb95d62d62049c09301950f664c885b285632afc158434b873e1aba192c8e11199033611780cc819f0e840674313931e190a179cbe3043108b600e8019043d060e011801f043d05b62e3844e8273011c34b41339486304a017c3df005e0f52034c06902722d540998b5682732d644a28947184504ce04f8b4f05de03bc5ac8a43091227cc4a485a3184a20fc3b8822d02c22d441d8895b0d422af2034cee3013e35f412e80d519ee0bac10c8dd7026637244818fbf16b2002c31e8b4f091227a44f9848f126a24fc4a389451d263a9c322858f0cae0fd45aa86911486143c4cb8afb04660ea45a88ddf16a6382c5828415160603b417783c91772342c154855b11363a6c4398a0d1b1e2b0c2a0858116b63bac3148a491e0a3c6c1928673064e3d8c47e806903060a9c1a681e117ce2c842078a8d0bf63e540cf8817177615b411c8779064101a604f8b4f16a60bbc0768b510b9a24d424489e913e6121423e8949107e249410b816116be22dc19489c904fa09dc34a806904e610fc5d4413385e62d6409c813310b205b45aa42f396b227cc4a3894510ae09e445485b482db2d6443b8a430bd1057652189b8814322ec5ef8b51014213e203cc38f0bb501a62288b5100d20fa403c816d11ee160c19540698bd60a2c0ae806906550aae0a28b5483db0bcc0f641e1854e0d442354183802e0d2a03fc2a7013101f603f807c818b2f145ac409f8dd6060c1558b5713e627a406281e116aa060c2448949013e12244f9894916b2) (q (ReplayFast.packedGroup 6 0x263c3d68a51176a23da0e5c2291405065617982eb19ee2d440a78d0b0146034c47c8195169e30840e5839d096e25ec11f84010f5108fe5a787170e422d5457d847903df234c4d241cb8bee29a20cac36105b503a6023853d093a0e4c2c440a385e6053c6858b5905d633dc37d87210e2e09740ca833d0fd608fc051838505e6053c68584bd16b20bac67b86fb0e4202b44bd89f912920fc4074865316ad06565a881ef07b2363c6cb830d1b42368c421818f12f6066c0e5819481d303a4026423f870a2d3c5ac82f305d633dc37d8721029e342c12e823f029e342c5ac82eb19ee1bec39087171b42368c421818f07560f6c5ac43ab96a20f641d581cb12f6066a1d5cb5907b225ec0ca423f861a365c6c781ef92f627e41d58b5683372d644fc89c512b506565ac89fd13f228944ff83951331028e1c28b4f0fd60bcc0a78d0b067a12f45ac82eb19ee1bec12e80a3029e342c1dc8af88147363c6cb830d1b42368c11180ed0146368c0c78b4f029e342c5ac82eb19ee1bec390871711a2066c6d18da11086088c25e8b59131e108c4fe89f90b0e28c4512819516ca08fc1fb83db16a20e54062419b8336252c5ab419b829e342c1758cf70e2e1c8437d83d70e02060c5a7821f17760ccc04884210c1e034425784a50bf22acc4f580cb0335028e5a980d10146053c685894b16ad028e10f80a303de0dbc5ab41ef83de049c5ab8bd91292242a0f7cb5316b21d8c2f08b530ec620442f6823308ce113c0f78b548843217c1ed8b5087ef0d8c43583f10942129c2a8854487b708b410f8bbb08861dbc049847316aa246428943d7932221a4346874313f90f365a983a917f90ee61b78b56866f0da419b438585e6053c685833d04ba16941868d971b1e12f45ab836f16850dfe4fd842104532a6c3a2822904f10cf617982eb19ee1c8449f837e82731bf409c433787360f52191c25516a50b6e17982eb19ee053c685825d11962d4c068878705af363c2d2827085a3240c1e442cb847615fc6f5865f1bb90afe2fb8bb10b5106365a385be831306340c48822855325241c4890a81972bec5aa402d945e224a012c02516ad00ae015802d0bb901a634b861c804f1bcc5a380ca804b00945ac8b55004e2d642468068804f290c374897b004e242a059c94914f2147c26f4069844a1f345aa8a4306de046c25f82d1059627b4034872701650a1e0178200824b2d440be83230456153445d8287024a0142146c6470c96221c759428585d617fa141cd8f04e109563e6860e84a7094c12a81e884f725bc49342719b2e0c32133c28d16a108a64a382d48423025c1378ad083df2d1c4bd8a7a8047008c00e8384822f1cbc59c41138d4223ea079c30b06322d8a076c22910662d3a073c9a710fe234a064c84d03f902f6563893f153902d65638620816320bc2f8407d9bd6380203dc02f0771019655a885c80c3133c4ed405d91da23fc5b24059926a304a018c81b154100a655682da804b2d5401280eb005100963798b57023600942ac8be10f9a21e454c8945128e27ac5ac811b144a28c43798b550dd22e3c462888515de286a014cb5912f62d6437986e91216009e5ac8945128e2bec50d4025823628bc1128b57168a3dd408d84bf1dee3d8c5aa82d705a20b2c37482bf06de00947908031023628945188b57044a0dbc37984bf16aa009c3798b290fe22d62013c059004e1f34543802916b100c65a885c700b2009c5ac8fbf1f2a2d442e38cf705d618cc4398d0b011a2f5406a8dd70476377c1b7800b0c7a1f341eb847d0d020aa46e48b051d26111c35784150c3a0bd432282670656187c44d83df1756295c4a483470cba0cdc1ed807b00620f02014c6f316aa1ba442f85cf0c8623141ca8b6515de0cf2013c4d31376169c0138282804b2d541128b57005228245ac885f06de1bcc08d84bf07120f54017802500d62d1c270402596aa2d5c5ac822514120dbc379811b097e01843368b5701de03b45ac822508fa2d5442f86e911021afc5a78a0911e20dbc01286f3023612fc16882bf015e1d4c3ac86ff00ba2d5c2e3827b050a2c2427b83b9017608c460b8271040a13744eb89191345017605880b500ca0174104807d13da1c9a03ec4f704220ee2030c44d13da1c9a014cb5706de046c25f82d105962d442e3807d014a0e241ef844706550096379822516ae046c25f86e9004a03ac5158489091a27bc4f68b590eae1c9c1b7844d015e23cc3e68753153219b42ac87f6804b2d5c10e86f3044a2d1408d84bf16aa0b5c16882cb0dd20afc5ac802501ce038c4dd836f07ee00a459487f08053044c08b844f15f625ec507869d0ee900961b788f3097e1ba401284d309a22f8429787f717f2009c35381fd16a2171c02c402596b2173c3e68a2514621bcc3748a87004a2ca4506888115de18e2012c6e916b20f5c517836f0eae087437984bf00b2009410b800f00f603cc03087cd043a07bc0148b5908fa23cc22380bd10be1a9c26e86650bd100a619583cd03f2299c02e402586de12fc02c8b590f9a23cc37986e9005200940fe80010192261405787530cca0ea43f843f796b21f3437989cb06de12fc1e68bcf06560f542ac84ef09ca0fdc4f5864312b6137424743d794a6232c4a28908879b0f741eb855909fd009651784bf004e00943fb83dd0ab229fc19583cd016d) (ReplayFast.packedGroup 6 0x35ec6be80bd03c208a468587e31b460c340a78633011a33dc3908717020602f44398305014635ec6be87ed0fb61fa446c88cb0452342c3f18da3061a053c319808d19ee1c3438b86cf018612fc072800107b21d44332807903fd03965fa8b5081870e6c1b485530d9e2d4c19b81fb01ca00bc336820b0412056c2f685e1018608ac5a883d900022d540a287ac8187204407d8101020a08fc47c8753015e030c1ec800100f2156a061c73103720f9c061833904da041c22a415b841600045a981a306e621b40c6823316a2176c1ec87ac8207040c1ec86cf16aa2bec4bd819a8207154c4658b5303460c145a8831507f608ac2358103092a17b42f0816102b605dc28c852b03e608540fc823f121d06561b08b59032a08cc1158b5107b209520cac0a31afa35ec3ed87ef16ae0dbc2ab88731a161f8c6d1830d029e18cc0468cf70e1a1b3c47088d716aa2d5c0ca8a4312922a845438ac51032206c3a68753144a27ac3fb80af16ca082c1aa8b0f15de27fc576425584f22a6c2ed89c880f3294403c423f96a21adc22183ef07d908a625e8b5706de2d0a106c6cf06fd07be42c8b5683c302f40518d7d119635ec0f080cb091623da0f0c0a31af635f44658b5303462dbc5a880bd09621b3c3f18da3061a1fbc3ed87ed10e6342c0a78633011a33dc38b870d01be0d2c5ac83d903c217dc2458b5706c2155c13c8115153619b44f7875083c31db452a820b041a0e64583411589620a02065cb530346141a05ec0a31afa232c6bd87ef0fb61f8c0f780a31afa19a451786cf16b221cc0d48cf71af61f8c6d1830d05d618cc0468d0b022a1fbc3ed80bd019608a438a83d903c2157a114c6cf0cd20a840f0835883df0b5c319814f05d6342c67b81ef11f22cea0f7cb510e4a2b1c49f8a9c83c305145aa41159afa232c5a9831d1af6068c5a883fb045604541aa8b56835335f44658d7b0cd61fbc3ed87170e421c3437d8a2f03521d445a880bd145e2d2c4b641a996a6068c44a8b51063a0f6459e88b50a4e293c0d440a381462d62020c12f008204220e6c0a316b107260518b58837713945aa41a984f229445c64195955e290c26f418f96e22bec0f7418d94862d52065c8cb01960b5a09cca4f09a903c60d182e681972d4c2fb8a228153068c0e88d8f1b4209c2051c0a314862d52051c0a901460bcc1758cf70e421c5c0a78d0b01e225ec0c7841d0b562d3c0c68139019606a45a98937079a0ea43448195015e1af44f141a983260c7a065c2f305d633dc38b8721014602a4078814f1a1625ec0c7841d0b56063409c8b4f16a609740658937079a0ea4067821307b2065426281fd0d46058435e8aff0b2e218c141419383c22d52065cb4f16a6034c18f80e912ba12741538193019602620c9c305095e12e41994139969e0bac67b814f1a160004498819301d2257424e8b23088604e4066808b081a19041364139969e14f41758cf7029e342c09c8836831b10745a78b530df61c744bd87210e2e0c1450187430d3206540c68001106e1bf40b088c2832b21a4346418f85e6053c68585f705b629bc5a7418d96a628d45fe40f192f602a405182f305d633dc37d8721029e342c12e818d097e27bc516838901e2063c0ca848711622d5a0cac4e7015a034c182881f0b621a6445581ab16ae1af4448418f969e08fc16b40f1945a02b451784bf16a609543e6823310be2d5c54c836f02da15643fb8a85005e049c078418d85e60bac67b871d06c202a40a78d0b0146034c37d872104ba0c145018949127e251449a8c23093a063418b893f096e252406988cb0b4a0df4186881f1b2e121c6c780cd00b606ec0db820303fa0da41ea418d969e011c0c682eb19ee053c6858305090e063c0a78d0b05d633dc5a784e701a60c140d18195029e342c25b897716ad06563b982e714362bec5aa418f9b1e365c186822d03062d3c02384e7093a0c5c06980cd031e04b4598418f969e24943bb80cb143506360c6885706850636115881f0b621bdc6c78d9714360c3426e8da1045a060c03881d10b1104b60968a9e823f00045288b5712ee28bc49f84451322280a054c2f305d633dc38e871716a20f640548279128e1b2a054c0a9032a0bcc1758cf716a2028c37d8721029e342c12e897b023e365c1868da11b46063c0c6825d05e6053c68582eb19ee028c0ca80a90df61c5c5a883d912f6047c6cb830d01a625244e484b7093a124410b8b510b4a0be45a784e7051106365018a310e8628943a3884309be07341ca8b65031a201c4008a98831b0e040e485b8823f2d446c7811f12920cf208fc8f91b1e034c37d8721023e2ed406986fb0fca0d2c42f87cd14d606a45ab85bd10b20e64234411f969e232c11f8705073e0e644d040a992f6065417982eb19ee1c5c5a883d90e3a08a41b08279169e028c245814f1a161bec390825d070a120c245848716a224fc17c89ff0b7e0634273833d162e2d5c6c7806b06de2f7c6cb8ad901520c3408f818306b90e1650184df145e07341c282eb19ee1c8437d8a03144a28c46d08da3031e210c1ca8b6514c62d521c2c30d1b2e363c42c8b5686c31f444a386e48453028c245819505e60bac67b871716a20f6438e86fb0e42053c685825d0b4a0c346cb8d8f04520cf439b8279047d0cf649f885916ad08fe5018a5b145e15644ba8a5c8453))))) (q (q (q (ReplayFast.packedGroup 6 0x53c6e48d0b05e208ac0688215035a005407880a91b1e365c1868da103061b3c0964015835a00545a782d7040606dc0a78d0b103e016c2438a5d019a0da40fe405b8d9e053c685805b036e2d3c0d9833d034207f410489fb0e3e0832096c20f16b2011c06882f1093a04b448081a512f62c041e5420f96b225ec09483451721083644f8b5484130da43fb41ad829e342c4a48389070e1b3c0d6892512a603320d6cb4f05ae22340d0c0cd12fe283c4fc406f80a635ec6be82f700de25241c58387034235f41078b588343382c1d68229031a07e43b981a11c160eb4005863d1baa37240298d7b05ee089c6be82150f6e24941098209041a06b20d0cd0b029e18cc46682d703460c541a4849503421bcc4ed8b548453035415c86331b1e053c1148d0a844f2d443b9821701aa0ae43198d8f029e1b740788d0a842f377c5a8800b082a18fa107c38b1292294c5aa418d8016375c31e406f831a35f45ac8217031a2d64037863301aa002c113818d041e2d62113cdc9082a375431e86451c0237ac6ef885f167e2d5210bc9ab16a1083e5138d7c83ff21243738788831b01bc31980d50016382c1d681f90c7a37546e484150c7e377c5ac884f167e2d52092c4030d6501be5ab8d7d0f6e08345ac86cf031a053c6858d7b05ee01bc3918e0b075a07fc15c88591b1d01be6e4863b042e10b435f810507e608cc4348b511bbe0d644e48a4f082a12f42f5863f0c8a38046f58dd50572363c02d812502fa0d5c5b5820f09ba01ba10bc0d100a6382c44a83ad1bba07fc31f82b908de28146c7832b063a155c542836b0eed085670583ad03ff03440fc83170c0d06366be8d7b00a606cc0d881a31b1e0ae4005818d1af606ac6be81b3029e342c06882d903fe1274144897c83ff232c47981ff1691063670583ad03f218f46ea8dc9082a18fc6ef8d7d0d9e08245ac820d031a25ec1d881570e7d06365ac8d7d04f206344a2843b09bd083633289470c11063613c818c8413213c5ac41ff83fe21a45ac41ff8d9a2d640fdc8671721014e1c6805303f6014c31980d500160e340068e0b1c1213e46c78d9717aa375c31e8645120608ec1f08dc883f70eb431980d50016003431e81f91bae375420a82191b9218fc16b8ddf09f21a12029c38d03fe053c68587e100a62d4c7048d8f075a1f343cb81fa83ff1b3c1c6800d169e35ec12e80d503fe0354005838d001a18f40fc8dd71baa105416b8dc90c7e13e44648dde83ff0eb43228e0b1c1213e416b8dd7120608ec3608dc883f70ae46e4800b1baa18f20fccddd16a2002c31f863d0b1a37246ea41f393922a920f7ca370de1079e3e3857a83c3231c5cc409d91de2e72044c089013a1034121897883bf170c16141db952a22ca0ebc2a712360c7a0e5c049008e174a0d7c66511e61cea0d6cb5904f20d0a0cdcda11b4608b4420882a832b15044968bd6812b0a642308094832708cc115879b16a103265ab8bf5019106360ff878b0ec105de5eb87f5110e188a0adc7c7148d04be2938a9b12920452095c233059221d4276412990ca2dca08fc02517b501be0ef806e820b219c4798a4c820717dc519410196ae26ec3e140fb812e12a2072c5f7044d03865a987c910ce15ea067c5590cda25ac08a40cb91320a745a840c39e16274c78640a78ee6029a05ecb4f155e0982051c4e516a901e6753858f0cad011629181e6806304bc027812a802b0c140518d7b1afa1fb43ed87ef11b2232c5a980bd00620b5c319814f05d6342c67b87170e4201140518d7d00620b5c31982eb19ee1c8438b814f1a16232c5a986dd0d9e02f46bd87ef0fd21f6c3f187ed11f22d641ec80c3002a06c40658078802b2d4c11b8015001a0af43bb8127024618444bd848713fa27e43a28949104215645ab836f0fed030e5a987ef0fd21f6c3f187ed018624940008361071e1eb413c87608187038407280cf16ae23e44dd80c311f200041cd80fb0cda2f6207dc8270f3e1eb2061c1fd0ee2085c0d6817f104e19943a280c281cb032c03c40e196a60c1415e89bd06ea08d4093812900f2169c41b8c0f16ad01165a8881f112a1c941b08b59035e076c0d58b51062e08ac3678b5712f60384109892506d603944a48935032601142ba83e309e5039625e820d140628b445640e196a22d5c4bd822b03ae2bfc0ed83170d9e09e40e58879129224d407080e50116033425c84871632135a072c9250326011427940cb86c209e44ff84de81870d64437407986c20952018cb5900f2028c6be88cb16a635ec0d183050186032c03c8a2d014635f44658b531af6068c07280a31afa232c5a980791af600dc18e8987145a068c3678305162e00c43d28a030916120c44589ff0ee2047c2df40e596a20cb41fd40cb81960b943d2822b00622d42061c079014635f44658b531af6068c3f18da3061a21cc685814f0c6602340728cf70d621c845a88b6f0f4900c603c86b1018628b436780a31afa35ec3f787db0fda1c2c38a83d906c223e413c80310ea9039668585b3011a1c3467b40c380f207843d280a31af635f446586cf00f228b44c380c30c6602f43f18da3061a21cc3908cf7071602340f78d0a81872d4c175867919ee1c844374079817a028c6be8d7b0fc6368c18688cb16a61fbc3f487db0fda21cc1148d0b029e18cc0468cf70e2e06545ac88730146) (ReplayFast.packedGroup 6 0xeae1f18c08874b25ec39c439f8e0215ea14fc29f06550df63c0884706f90c763e6831c85973bdc165439b95561e621ccc4b107122b22165c68704263c0a10bcef70ce2198c78183ff1dc60daa109c2130596085a061c4e301860e62173c96305ce2d921ccc7fd10750e364748022870b0294230845087031064348437f8832256a0cace9d1d5e0652065cdf5019637ca1becaa9043d0b9617289648673106c19b42839b2e0a0a174cddf06722d42112c22505d10dd65eb8216868729b41a1436b9d36086219ccbd106710da65e8841a82ef15bc0bb4219841a086208fc5f7023d0d862c7861486bb0dbc25e8b4282932d4400c814886af260457d89cc85f315642a582f8857f089c15f435582ca287a15fcd8f1a1633dc4398617057d0d265a88ddf082a15aa1a1c58f0b390cf620a891e8673379c19bc41515b906ce0d9833703860d6a19bc1c316a606d44658b4e86673a7475387ff1d5e3bac10b8f050ce60c0c78c8f1b065b162c77b8efe863b2d4c3738ae685fb1bb45ac42438a96090a17cc7cd153108f62c28f7d04790bd62038ad485e721cc0e442eb8d722d62171cb5306922eb4171429196a22e4c14841b383661f3c5a742bf9a16181415f42e79f0a29f47c342e59dee218216dcbc30596085216bc4b10aae04541058b6085ab06dc16b8d7c85a30dbc2e384bd15bd089e6c782268433167410c82cb910e3aba093c12703f902ae4a38a3a811f02ac203808e85870c1446382de857f2f443e281ba857b12fc2588a00857314b451f42b587ca12b41ef41b7836e0c345a68a7305090aae58d821f17990a8620d8add03fe0a7620a823481e309740d081ad1af6342c67b830101e10a3668588730c2d0a0e18687f3029d0a065128a07140509fe0d18b6e84f30e24275426d89a20dac3d8426596ae152c27d42618456257212acb0b134d094e3e5889684870dbc25e824284a316840b7424783c208ea121c5a7099607f211fc285179908d66ee8bcc84532d446ef84151bce2f4a0a7c14f061a2d345398634844f06846cb8b4d05ae35f431a421b969e35ec2d28bb280b718ec02d40938016078431e823b012502360d0808c84333b2c5ad42179d962d7210acecb0cb9084e7648b5c841f238c146420d91c63ad2104c89b0519080e6ff82f483ff37fc5dc41f9857237520f3c2b91bad035606a8dd483c303546eb400b81aa002a0e6c2470c350726123861c8377091c6e941b785d618620d6c2eb0c65053e0a78618835310a4215412f8c1a04ba0d3c5f70e122f6a082c3890fb9029e3dd8104801b0034053411d823a086a0c6c6e10d29057636f85a282b7079c5a9409d8f9a0272072c39d01c9052e5a880ad1315040e0818b5281e303c45a94141955a22da09cc7f116b104b60a087be825308cc39a4127871a13e2091c15d16b1046e0f08b52822319b416481270e99035e4c18128819b0b2405781230ea5008e1b18022815321f42f340a38712045202dc63d00b5024e1e4827e80b70b4413f4015802a016c6be825d01aa028c02d8d7d04ba035404983ad0c8a382c06b805b01260eb4322801502362d645a78e0903622e84132853d008e094c0548e0b10920bdc47780cd0432053c68580d10d9a0ba41d2811102b624ec5598108819b2d3c70481b11742099402382f7015235f412e80d51bae0b2c066411b802a024c1d68e0b127e2b1c3e681ba81af37246ea890303921b345ac885f1101028e5a88217075a191406b823b1c12382c0518d7d04ba03546eb8219029e342c5a781b1057e197a051cac70f9a223c705885310a2069c05140d79b92375402940cd8cd6382c47788491c121b340ad8a2f0d562acc452811b179102a67058e0901522d545ac83f902960e943e587c7145e157a054cb55109217dc5ac8afd148616d44f986c88127016c6be825d01aa002c5a7818d03f218f410c8dd5029e372468580cd012608540a78d0b01a208ac180809301e2363c6cb830d1b42060c05486cf035a04b2066cd7d04ba035447c800b0c7a375417e8dc881272124447405b81ae016c00a80930199035e5a988cb0f6623cc366859a819b035c0668b5881af0354319814f145e0ae433486cf1a16363c12e8d7b034622545ac8b51167a1c641ec82ab0abd033621687b3145e041443482508127016c00a82b901aa18cc6c7825d029e342c6bd8b5903520c7406882f701260ae46c780d50c66053c685825d1af62d6418e8233085a22d43db8b550f6a15ca049ca5901e21ecc3668105085a03345c788690271016e00581b7002a035c6e4805b075a024c70540d7842e0eb470580d716b106de6ea863d075a191470580530d7e2d62066c943019906860a7863281af2b1c49f86b516a9024e46381fe80df0a64049405b80b6372400a818d03f20ad403787b7127e2b1c05140cd8cce0b52037c22b05e21c94685814f0c660bcc16b8d7b1012036c06b80c880b738241d682170d0a372200ac0151c120eb402d800b042e18f46ea8dc916a623c417e405b96a6035412e8d7d0f6623cc36688cb0b35014e5a88ddf082a01f200ac01500de097406a805b002a01bc12e80d50016014c6e48dd50c7a191448186cf039a2d6442f888080b72d446ef8217082a19147008deb1baa37245ac8855111d014e1f0801580de097406a800b00a6382c1d6818d03f2085c31e82f31baa)) (q (ReplayFast.packedGroup 6 0x171c18b822b0296099c0568a0f12f62d5c1b784bd0a960e2c3298b5500ee0cac542841111b62ffc1f0804f0da22d3c060873d0a5a0992066ca7516a901ee53a8b5480af2d645aa8afb01ea2d5c52180cd01ea3b8c67b81ad023e372406a8b5702d6086c48188731a1635ec0dd8b4f0b4a2bcc1018445061e2d640c48b51082a04dc10783f50456377c3db8b55155e0e4c2fb8ef71eea0dbc2a584b11ec6015c6c785671d3a083456683df04f200bc3ff833307d613cc77582cb1dfe01ec2988a2b08162e2c5c3843310562dec33d89411f1a0c34169827f0ae23e247bc8f670642189c2c089350dc501ee18c830b07262d5c2a5836f09620f7c1f3802f0b8e17dc13287b1146e01ec13e880d0e12194c3eb853b08cd03364bd8a0f0d9e29d456687a3167e0e2c12289d116a22d1c1198a8d152e2a4c4a38945097e0dbc2a58be717f200bc1f889190542110c27982c9030e045c26380cc80af2d5c1b78057049d062653a8b5482d72d540b58a7516a905ae5a8884d0b8e0bbc0d8853d072617dc5ac8a4315f60dbc3ec84b109a228ac5fc883507220f4c507897b0d4a1b343e68207007e286c0b58917117e0624557845d06ed062644e81eb093616ec5448189033e2b3c102411f96aa03d45ab8b591602047c53a8b510b8e0e2c29e8b591486152c1b7869f12f6283c1d2879303b62b344098345120e119433a8917048a00bc5db87ad0c92160c15b84770f4d047e5a78795155e1edc4bd83f31052215c34840f596aa2d6408f82a501e90f665a986cd16b2035c42f83d8823f2d4c47986cd16ae29ac0708869023e2e4207acb5914862bec5ab897b159a29d436787a307162d444098b4706de152c1158bf915b600bc1f880a509e6080413e80cd0462305c09084c701ea2d3a152cb59054a11f45a942e982ea13dc280850901e50a9653a8b5116b21b3c0ed83391215047e1c48401092e11f43e688f3023e10745ce8b4f16a212c420087cd06de183c1ad823316520c143fc84c11336114a14dcddf1bce2d441748add053608b43bd82a487232d4c115884d107e09a219cc5f716ae0e441b7854b0d1e2b8a14dcdc910e6342c67b83390835093e5ab824f0535135e3fd88ce899f252414944cb968e128202cca4300b112d61198381116202745a844a196b212842df44ad96b2290c2df44a7933e129a254cef7042e0b2c1728b67094f0c9c7b183cc88a7171c2a5836f005e114a235c6270c520c9c253442192260c841e643d98ac604b423543cd9ece0f34210831d1eea0f62201cf750805129e19083d6894330d42db440988121c0a247cafb0b2102c63ac83eb0161100e2fa8f63080512361b7802e87af17d41eb426996a617dc13443a18b8e0e842d3817b0201093e5a98a2b049d11be18a8b2c88d72d4c42d80e2847b3bac77f83b916f60c9c3138321047911a624d826a857f21cc6858cf71ba2023415f445d8d9a232c2ef417196a20c54115817088ab0cbc24b8490883733dc43981b686fb219c3ea85f286cb2d442e386c685432d4418a84f285270dbc40983de826f35ec67b8873026e2d3c56e8a651c16072435f8dde84970d94100417d8b8e08ac18a817d05320a4a0dbcdc91af606dc6e88b4f026e092c56e846f1b920a8456e85cd06f90d6e3e6835a87ff217c2bc414d9d4e07fc3c1814c847308e42b08ee307fe0c82101cdc90836080a228c0cb0b01111606a800a887719b4413442d8fa61f341a043fb9dee3bac16583fa862312dc1b788ac80cb1edc46b882d00c908fe6c7823e853b33dc14e42ff99ee342c17f429196a20c5c115801f004215345d282908557261c516832301c221a45f4428d99ee0a3211ec3110479027e04f83988197372427e8b7701960aaa1cfc58f1785032e0658a05119d0a76685887300d1080e5e9829d040508fe5a78d7b0b4a08fa0cacdc90ece0e7c7858f0d09fa3bfc4ee88631dd60d240ca436796a2171c05684b3117605b456d83670c250fee77f83fa88572abc52042e19486108a077cb530bee070c07782e0881b228c5a94407927e283c4bd862e86830d045a942ff90e60bfa179cb51082a377c6e48cf705e62c6a047c1c1111220fc04743e1958e290c49f8383955e0e0a1ebc3d707c10ce6203840d06721f1409b4423955e1edc55044219eea19fa134cb5305de09a2206c337080f37746f38b5115ba15f415042d5835a0b5211dc04712e1079e0f3823a88073e347b38f7908050f667bc82d31f1e0f62201c3cb0bc9077e25a85ef03bd0ece52189da816702cc1d94009962600221fdcb7b06060bea1fcc27f05a500c625e80ad00610fde7ca856885470a8c14f43f396aa291431b43bf87ca12841df43ed96f60fb21f0c31d07c10fbe1d886270606244c17d408d829e1fcc04643ed92820f8616983db9f1a0f6217dc67b12820c747c682fb07b315a413f42398ada3c5c11c43219e2a0c821ebc5850cf90f362c28f7e879723f433e43b99e0a3c6a1d8cf030ce10e7e7818f1a8017002c31e43878c7618f218ecfbf0c590c367df863084ff3efc4224121968e2d02071c39f16a502ae36c80aa801b038c006411d82420472136c31d16a508be13f8b52839b09b45ab408f845e023a04ec09d16a504de0dd81cc824b0e1c092412d826e04b20ddc1b7037501960328b4e810b02140fe408d811a0c321d6c3f50cdd) (q (ReplayFast.packedGroup 6 0x276c30684ce800f2d6401f8a4316ae001c0258b4f0f6e2abc03588cb025e01541b7800b16b2217c09680608017002c3738b2680d729d45a98b57000e2d4405683170482012c01f8b4f155e1edc5ac8a4306220154097405b905a20c4128404b800e12cc5ac803f14862bec5ab804b0f9a28341c4805b17be0dbc0358b57000e0dbc01b8a75001501ae04e84b516a202b4458897b13c6105c3738367054e245c50d8207093e0304164817b0b360d94465804d180d018642f88ef0e360514369405b80be2d62025c00716ae2d4c1b7803714ea002a015c983120d002e2598b51015a0c5c12088ac800f2d6401f80070f9a23cc015806116ae001c5ac8afb007e290c50687cd071211f4025800b013a1b342bd823305ae363c67b81ad1a1621cc04681e11b92240c70483c91d4e21a407085c11d262bc46e88ddf1bce10746be81c9029a2d4420a8add05e63a74165856f0b1e016c32b82151dee084c1d8858116ce0c9c7768eff11e6166c46888c51f2a3dd44bd8a0f090e27245f4806b05f22894518827905ce087c11c83d680c3001c5ac803f0f9a11f4025800b013a1b342bd8cf7035a342c439808d03c237244818e0907923a9c43480e10b823a4c5788dd11bbe379c20e8d7d039205345a8841515ba0bcc74e82cb0ade163c02d8657042a3bdc10983b10b022d9c19388f30b3623444628f951eea25ec5078be9144a28c41738f6305f500ae5a78a53149a029c43489c88017012c2588b5706de2d6401f800714861f341c48afb141a23cc36682ef14ea2d44115800b05b20b34357844700a20cac1ee83df0cda156453f8423103a061c015851d09e62e543a9400b9ec6001c01f8b59009600944bd869110d2219c4e48a531afa1b345078be91462173c67b8d0b10e6023423e8dc91ba206b40f0890314ea08a47538b51082a377c6f386f7053a299453685c117563a4c74d82cb00160c3c03c83991dc60fd477b83430762363c7ca8f7501ea115c6d1819b01860fea025cacd16b1001e67b81ad1a1621cc04681e116b200fc5218f951dee3dd45ab8b531c16012c2f185ef000e372402d8903079201ec7058cf7035a342c439808d03c2001c6e489030792016c6e88b53009617bc2f18b59007e3bdc5ab8a7516a2377c20a822f1bce2b746c7829d041e0a340308b1b1dc63a741fa8219076201f45668b5880fb3a9c0ca8ef716b22d5c2f185ef00c23b8c3ff8eeb1dfe171c7ca8f7500b2121c2c0806b0f4e2d9c31383271ec60f344a083210cfe3c3418e89dd05a6000c1ed407b969e35ec0db85a50f6e2abc211832515e6083c1c4860d0a4e2b0456282791d4e0dbc2588a6d056a00bc1ef839f05660f9c0dc84710cc629d45a88ddf0692171c1158e9d0ffe11bc27982cb1b1e0c2c15d850504923bb45b38ee308d5013e775807b094d001e5ac8a43013e00fc0258b530bc617bc5ab836f009e2d442e3807d09620e2434f8b59148625ec50780590d9e121c23d88b308ca19d45848a0309be2ea45188aa715560f9c003409f969e1edc557897b11b21e544838345131a1f9a046c08d05a901f61c4869f16b2290c24b89cf12f6283c02c88b308c610d448384df06ae29e4055406185de08ac2e38389092e26544e7805908be10d421b84391752257c14f8274809f12c41b78b5914862bec47c80d70a1e0dfc427878f0a92260456580a90a2a013a025ca751c1621cc685803f1dee2d6467b81ad0b1e03347538061019a3a9c53a8ddf16a2382c5a988731a1600fc67b81ad00fa00fc025407d9b92105411780d5057e01a403e8b1b05aa379c11481ff1d3a1ffc049807914da0b6c16582131ec603d2030cb4f1af6086c2d28af30376091c049829b0792195c536839f00c237241a48e9d0ffe084c1d88e0b19ee2bcc2d2834916a22d4c1158415155e1edc75384b107122d5c1b7858f0b8e377c4398d0b14863e547ba80590d9e2a84749858113b6183406789ef013e00bc13c81311dc60a845bc8d8f047901865a787b7183a193c5ac897b148622cc483806081eb3e5477b8f7516ae2d6402c858101ea3bb45b38ee31dfe189c1d8832707de0f347c28f870efe135c19040f58712171c24b8995139e305c21a86c480971a7c1c48b5914862bec4bd8a0f00b21b3c3d188b3120e280c26f8a25146229e45538aab009623545b281c704b611941ab82a7092e02aa025c6cf141e1a7c3948b830f32012c0e3825b08ca0a9c453839881572edc12683b50cca02aa066cacd16b101ee77f82e508a2259a027c44d049a199405788eb0ea61d742ca8aa110962b041ca403f96b201ec0278b5507b22d4c3668b57083a2d3c5a8884d11e61f34535852d0a6614d429280e10b3621a41828b9116ae171c5a7853d06de28dc3e18257096205fc5fc8221103a1bc45448289040e00fc3b287e680f701ec5aa40c186de12c436b407b96b2013c5a986cd01c223cc5358869172212c45ab854b06de0e4c57d807b16a2171c20e8b4f01ea25ec50787a3159a2fa40ec8a25018214c42cc81ee81832d4c36680e111e629ac4348b9109620dbc1c987cd0c022314182841d169e21345218afb0a7a1f5c26886d7040e00fc61188df03d2245c0e38885093501ee5ac804f0139015e48b86d4809f015c5ab8b59009e015c5ab8b5900f62d4445880ad062e105c2098241159a090a027c0cd16a2) (ReplayFast.packedGroup 6 0xdbc1c485ef0bc6052453f80aa82932d5c0778b51056a09e401782e9040102ae1db8b51065605d405b82c5015504be0bd81230bee061c5aa412d8056135203dc17b169e1edc09185f7030e2d5202fcb5706de05ec258838902462d642fb8b5500be03bc5218afd093a011c460840105ee17bc2f18b510292020c2e38b0904920c2c03d81890ab204b453c82c115461f443e48945025d04b60238159025a0f3a0c4cb5716a2171c07786f1005e05d427b8501059e2caa096c3511249048e5ac818b16b204b44bd812316a904b60bd812d080a1bbc0d582890311062e5a8884f167e2d520c4c17b01be0e2424e8bda825b04b453a8b54825b2d445a787b7025a2d540c3cb59148622cc1d9412d82f6037c5ac8b01071212745ed841916ae171c1b784b1169e1edc2a5817d16aa061c557879507020f840918a43123208cc01785d9025a0b0c0aa418796aa1e5457b418185da2e02096c17b01be14c417882de818709fc09680c282fb0e740d341558baa055410e87b902ed05ee5ac8b55148622cc4bd8a0f048905de5ab825904ca05d42e2416f833e184a0b5c9b71ded05362ba814b854e05ca02ac055072d034641787688063034418b8030823f18d408f40f781ee0a1a0a4c36f08b5051e5ab854b0aed05161138d8f169e35ec2d28635114104de156832d077104c615a83bc825f2d6442b85e8825b3d8c3be411f86d20cdc11a81fe80af2d6402b8b3e81973a9c77b8e9316a210546ef8add06123bdc4b38c0b01961bd2055c2a3051d00ae0158b58814f029c3bc80aa817b25041e580b1017a0fe208ecaab109503d605284730ca503be2a383e707bd03ae3368130809f195402740e187fe2d4a06bc5550632077a066c22703420a0a061cf8f07ed02f67c683f681633e5418e40ab842a0ec2054c3f50761029e10a866e81430c1417885f2813f0b24105843a813b0aac5a9406990fe01a2049c3a116ad02361ad8b5280fb0df45a9406580ca2d3a004ca39001101ee230811c80f32c2c5b6406b96ae13d43784061922e0952025cda11b46088c281403f96b22bbc58685b8801b2a9c01f4007800e00345aa8b590d9a261c5168691117a09ea01fcac103e500de00c8290801b001c3f5838916b22d5457d800712e62d4c5ab850f1486064c5a88b6b007e03ac25b88bb062e0524195800d16a60c5c25b80eb03260e242fb8a6f05ba0b8c0778a9108aa283c5a783050f7a2abc51e400d80d62d3c2068341006e10b40d5800d016a2d52006cbdf014220342ac859f141e121c23d8ba9069a10fc00681fc807f2d540038b5912e62bec01f804b00c101ae1c48aaf0f6e149c5458bdf1805012e0358b5516b200fc5a78aaf16ae290c3db84230a4e2a2c0038b5516b225cc2878b5116a62bec0c98b570d9e28b4025406b807e01ac0038b5916aa2d4c4b9850f06722d42035c00716b225cc5aa8afb00c31ef45a787b7141e051c0b780bd0f221e340c6853e807f382c0308dc916aa001c5ac89730a1e2d4420a8ddf16a62bec0c9858f16ae08bc6c7829d163601ac03c8d7d00fa2d4c0308b55000e2d644b9850f16a2305c03c8d7d16ae2bec0c9806b1f2a382c67b8dc9082a377c6858873011a37446f38add045e0a7458d8e9d132e2c345898a430d22163c7b1807b1d2605dc50789290d9e28b475385810a1a3bb44a2803f000e162c705806119ee06b46e480d516aa2d644b9850f00a60f245a884151bbe342c439808d1ba2379c56e822f053a2c6c74e820d088a0c3c10782db02ee084c33782ad0606363c3488f750fa609341948163100a0b243ab8759074e2094401867b1b460c7431583ec807f2a1c01f89c315160e6c1e8407d800e162c67b81ad1b9203545aa8b5912e6143c02983c916a210546ef8d0b10e602346e88de715ba3a741068445061e083c16d8ee3043219bc57d87bd1f2a1a447b1807b1d2605dc77582ad0606283c49481471d4e20e4315856d084101ee5218afb12e62874099818b14be246c0d289511266060420789af138e1caa03ccb5716a6001c5ac8b5515f625cc0c9806b132e2c345898a43064a2abc3db8aa115821e644e185b280d70e245a985f70a7a09a451587d880c301845aa40698bae269a030ca0f000e1b3c2868b59148622ca028c54d180d013e33080b080970e242e3803f019e04c201fc38906de12c44ca802f1019002e1a88408800f2d5401f8f9516ae2d6467b81ad1486001c790840712f6016453a8b3f1d4e3a4c5a88ddf0466163c02b8b531c16018401f8b59000e101c2c78b3f04662bec4bd87a3168e29d46ef8b5100b23a4c4098ea71e42290c7ca8ef716ae33dc0d68b531c1601441ae80ad05a2052c1338d8f05aa194c771807703ce024c19583c90cae2bc41fa859d0762002c6be82850096372420a8dd11bce2b745d58195009d01467058b53007e2d6400384070b1e29d46ef8b5100b23a4c4bd88131d4e283c7908a431f2a2d5c67b81ad1a1621cc3678245011a0aa44598247012637241e48657082a0afc5788de717862b7474d821717560b2c25382e50b022c6c034817d02e20142030cb4f1af6086c2d287b713b6002c123809311660fa41f186250792195c6e482a109e62bc46e8823f1b1e0c5c5e18de714ca053417f8e9b0951015e36d886903f5012e5ac897b14860d14483879300ae2e42005c7b7155e)))) (q (q (ReplayFast.packedGroup 6 0x63c4f489e509b205443a783a90d1605e40cb85fc800b01040038b59004e21a4433801712561b9c03c8071000a03a45aa8a0b084e11e42478ba7050211b4389899702ba071c28589df13c21574157407196b2009c42f8b51000e010403c839d00e2282c05684b1014a2d5424784730ca62d5a056c201073a005c49584b116ae152c246407196b2217c5a8885509620c04119831f0a7a127402382a716460edc2258071014a1374056820717e22d5a056cb5910aa08cc42f8b5115fe05845aa869909620c0443483a90d1600042dc86fd03fa03645a3879d0c260f1402e4079800e2d6401388550602217c5a8886910ce08cc00b88f30dce28b45f684d90e9e0ea429e849d008e0004225809115fe04fc03c4041800e2d6401388550602217c5a8886910ce08cc26080ad17da0c7c0748989008102b65ac8027000e215442f8b5104660c04260801712560e74258840108a62d5a020c43d12d1009e5ac897b0d222d5200bcb590252005c5a8885f018625ec2db401782520046003869900222d5c42688368023001c5ac839d12f6004401386a1012e005c00381d716a9005e50789a48023104c00b80110d3202b425985b50b6e2d5c379895706da1aa422c89b7054e10d44d387191359009e4bd8001000e0c04069839d10ce21a460c83a911ca1c040978301015a12cc069849900820cfc3b78201069e0d7c01389d4825f04bc24e8040825f25ec00384b3025e25ec209800701d22d541af8a0b084e193424789f1056e26cc584412f84022d543b781d708e6184a094cb5915f62d52091c1b501ba1e72076c49d000d026604c8b5881931d7c084409981322d4407680070d32032204ccb5512f60262076c34b000d031e23f84750c220424057875f07a102ce00c801f004201c204ccafb0186048a042c1bd037e068c1d98b4e80db081c042404d9eea02c2025c00716aa02643f5806d0096026449f8b5900b200ac53a897b14862bec5a88997168e2cfc4a4812f0b4a2d3c1778da31b42060c50780b3009a16945a782ef0056012c5ac8a43025e016453a8b5112f6265c5a380b315f6283c010865b1776059c09e404d843e1594195836302e60a9c026857511b62a14487848103a204a433682c902d102ce2d28b4f008e290c0c1822d094a02cc4b4821f08520e1204cc06d13d22d644bd806d16b2290c57d802b0b4a2d3c3b5877b030608b46d18da10a1e1a444cb8b51168e0264499891b155a24e424d865b0aca05cc0638a5f066a103c4d7409980da25245ac8a4315f616945a78047093a02642d28b4f1b46368401083e3016615940a58ba88133143c5a8806d12922d64521812f15f600ac2d28b4f05de060c1168da1043e2eec038865b02ce077409e843d039d01b60258b59148604bc57d802b0b4a2d3c1778183045a368409984df0a862fec076849d00520e244bd809916b2012c09980ed093a290c26f8aab17f616945a78543025e2bec01582ef1b46368441e8843030608b4014838912f60a9c2c489010a1e265c5dd809114322d445a3899306f2031c0b7806c81330a9c2c489010a1e02645dd8b51132601c4036843d033e2052076ca0f16b225ec122406d80e601b413984dd0b75012e5aa804b132e2ec2025cb470b4a2d3c0d8802b05de060c116853d008e0e2c1318b5516b2290c57d897b018604bc5a8814900961a6c398886b054e2eec03885fb087a067c309404b871625ec2d28b4f03620bbc5aa8afb0a7a290c02382630056060c116804b029216945a78b5515f60e2c023853d1b46368401083e3075603b42b2404b843e2eec038813d087a10a42d785ad077e012c1c24149871625ec2d28b4f03622d5457d853d1486011c131876b0ef62844252813d040a2eec1f180ec827b2d5448c8ba30bf503b64bd8ba7029902ce460835307c602ca025c5a5169e0bbc6d18da101da012c07985ed044a0c6a033c00716ae04f403380f3066104be5ac8233045613840618b50825b261c5ac4085892a0bd4042412390be1e8208fc49d05e212bc0e58992818b2d6406180c4823b004c0078b571376152c5ac897b0a1e1a0c5a8409b96b2217c061897b0941020604d8081145103d653c800714a62fec53b8b4e81430c0460880a081df05fc41340c38186307c09c8b54808b29e45568aaf17f6011200ace930b1e005432b40cf829e363c2d2811e8187290c5aa40b18bea19fc05880c305a50076010801d1ec60f0405e40858ee20212043cb2b03e2021c27b40ab8456202203dc3a3121901e60b080d9021101165a783b70656059405b804504e501de04b83070b5e09ba031c343110e1672030c389093a11240ce85d9054e21ec0aa405f84da00ae0bd802b02462d642fb893502662d52015cb5912f600ac2878b5480bb11cc227806700c60422015c05d0fa21edc5a8807b05ee05ec24e80470d3e048c5ac8b5716aa290c4cb82eb0056171c42b89170962017c4e0831280bf017c03c806101ea2d643db8233182a0e245ab85ef0bc617dc0558a7913d22e6a02ec12f024605ec1a28b51071201ec02382f716b212745ab85ef0bc617dc5aa8a4305d604b42e3823306de12c40778149132a029403b817b16b204744cb8a43068a0e24023869f160200fc4db89c3137e01a403089a90582145450c870f1582033c02e875480ef194c233807706160cc20a4c4b116ae) (q (ReplayFast.packedGroup 6 0x286a008c4b106de0e2401785c7093a08043788091014a12240b680750211003602f8097003221ec02282a7087a11a2005c07316aa01c45ab805700160be413c400b80e2251c4a289f31362286a002c001000e0c1417880a1060201f403f8b4f13920382000c05700e62d5c2a580a316ae001c02b839d000a2d3c07a87c101362d445aa803f11ba002c0088b3f1156253c03f8071008200344e48079132e047455780c50cda004c02484cd0e5a20b400080990181004e01f8b55167e22ac03c8997168e26c402b8b57000e00145a787c100ca026c5a8822b05e22abc038849d01ea004c29882c70a42018422381671016112a009c66d16ae001c02b839d000a2d3c07a80650f82026c5a88b55007e23740058011167e01fc02089c9115601e44cb8b47136204742fb8aaf00e21aec009800109a20734396806102fe1f7c04f40138a7e0302008caaf00e22cfc03f87c1008207cc56288ab129e272445789b100f2265c11582f1004a152c10381b300720e5c00880ad0cda24bc48b816706e21744309880b0332048402d80ee8017001c01f82f100ae17dc039802501362d4424e809700d628b400581b3007a0e5c03386ba801701cc02b8005169e03d43e08b57000e026c5aa8aaf007e004c5a8806b00aa28b4096800b012e08ac17885f7004a152c1ce832f08aa07f404480f9018e02bc02184db0cda092c14b80b910e2048c45581ca80cf03240884013800e0bc45a8822b01f607b45ab800b012e035c2fb80250a960e74009800f09a6057c0e087850a6e04a40b385390986047c255814300ce203202ac2f10bee01543058104807f015c0028b4f0f8200fa035cb570a960e7400384b106de100409985c700d5026e04d8b54818b2d540fa81e503c607dc03c8b3f0676010403f8a2517d1019602b8005169e24d45aa807100f2031406e80d9132e0a040388b4f0f8224d454180650e2104ce5fb852d0eb5015e02b8b5481c72d4404d8b5480e724fc5aa80710d92038c5a780051371019e5a8807300cd009e02f802680bb017400340ab81562d4a097c2e116b104a61158180824713245ac411b85e2264a089c4a5000d01ee209807a81f308dc4bc40f58056046c5ac40f18056196a076c02b182d00ce4828033077503a65a9802b1b9203540fc80f11b1d033e6bd80ce805700ac003405f80be001a073c0f516b102160428b588187030c5ac405980b22d6203ec07d16b1038e1f08b5881c3294c5ac402d805a2d6206eca1716b103661588b5881a72bdc5ac40cb94422d62062c9f116b102b63f38b58813b0e3c5ac409986f22d62046ca4b16b101fe4348b5880f325ec5ac407194862d62020c86716b100fe5a988f307f900ee5cf8b4e80670a9c5df40278b1e3a9c7498b51082a2b743c18bc11b920d2406585810b162ac200bca0f00fe15d2008c3a916b1002631485c8800b2d644bd800516a6001c0d88b5916962d4406185f701be2e142568b54800b00145ac8a4316a90016003800900be03a424e8b23006608cc5ac885f16a22ae426e8b57109a110c433831f054e026447986e7002e0014057839d16d60a2c0bf81750402024457f8b5509361f3400881b1036a166c01380d915120004129891080230264004853d16ae152c00887cd16b200cc42f8b51046600140578007093a2c8c0748443051605d40bf839d11e61b9c3eb82210bee121c241859b0de21c8404e402780be0c0424e804702121c8438b818f0a9e009a008c007001203a424e8b2316ae2d64019885f16a208cc00280af08860a2c0ba820101220cc4426854b060214f41ce8047076e004447986e717ee134427880c9021222944908b330222048c1ea80c703f900ce5ab8009000e1274591805f0a7a03a447986e7002e0e7438380330de603142da8b5109ba098455c4033980217dc3eb400996b2004447986e7002e001405780070066037c06e848500f22d5c3e68323011a03840b18b5117e2213404e800901b22df40008b55001a00fc4888191035d00ce5ab8b5516b200140198b59000e044c180801111e61b9c00b8005015e0e740d9803b0f3a010433680710932032439d874d13b212fc1b7833f15b630642654071873a01c45568041040e001c5ac8017000a02bc23c81d714162bec04d81570c262d4417e868b10ee171c2dc8a1b093608cc4da893115fe0af407c8176806700cc23c809b02ae2d44056813510ce21da056cb590dce00140578007084e2fb44f884bf17e100ce5ac8005015e00cc119816310be219c2a78b51084e21340fe8001015a0ea2019c00716b21b9c00b8005015e12845a380c316a2213419781d3006607f42fb800113c61ab407140ad8ca20572038c54b000e0c045ac801111e61b9c00b8005015e0e743798b55022601c40d9803b0f3a0104056849d019102b633688a50e761d3425f89e506de1c9c3fc844d091e11dc09c805d18322032038cb590de603145a88b5509a2134c06086ad136201c42da407990ce056a038c86717d901060da803880670e74019839d08ea2f6a019c0ed0921009e18f80e90a7a011c1a88905098a07f40198161163900465ac8b5501362d4457d8010802f25ec5ac400596b2005c0138867000a27b426c8358800b2d540038b59004e2154180800518321a8402081650466217c5a88297085e1374073823110d2005c47986e703ae) (ReplayFast.packedGroup 6 0x5400880830126004c1b78017084a10c43d5891c802f001c032800300022d4c115802b05e2025c13787af002a004c0148a2902ce13742248017000e017c0168923169e24543614017842217640e2854b002e09141b7807701f60b8c1858019000e28543614019969e0e0c0ea801902610046032800716ae00045a980830dd6036c4dd801080332d3c32c8a0714260ebc12f4015800e137c21e80288027001c0328b530456040c047835100f50046003806516ae00045a9808300060394049854b06de30340a380cb13ee12fc5178adb014a00e2006c6cf124d000e03c801b127e24d44a2894700323b8c006800116aa3d8c0308b5700223c844f4800700ca127475380151dc6382c5a9802b1b92155c6c781f900a60f2401f800b009615640978d7d04ba09c40028749026e0c0c5a780471eea265c5a3894904561a640098065136208ac7c284e90d8e000c1e0806f02e5004e05e80090b020d2431a8d0b006200dc44a88bb16622492008c065000e3a9c00a8e0b16a600ac6e485571b1e07e402983c9007e002c7b1804b0ab22d540978d7d04ba09c40028749026e0c0c74987831bbe1d045788f750b1e08ac009899f1f0a013400e84e9004e004447a401b801a152c5ab4019803200344a48945126a001c03284a500022d4c015809704560bc45aa80711362007c003806516aa2cfc03884a500022d4c178802b045603ec2d7843d086e10a40a0887b16ea0614010810d0036011c5d480ed0fa623041e383c307ca2c4458480f302ce222c4ac88828043001c252843d0ab20ed4023812f169d007e05c826b1492059c019804700372d542ac812f169d0066032800700022d4c178802b045603ec04b800d1292149449a85290a2e0dcc2a884a509462d541858677101e08ec153806b169e09bc43884dd01a5003649f800d16a9005e03285ed063212ea006c00700ca00045a9802b04560bc400b8097001a0a5c04082730176015c4b08b56801b005c49a894900320194003832b00022d4c0158097094a08ac1788071008a26c400d806b001a001c032832b094a00ac04b822b05e20cfc100836315c20d4c01182b5021e2adc14a81a90b5e110200dc065000e08ac17884a50056025c022807104de09cc21e816710f614441c682008033001c032800116a60bc4015822b01f60064010829900b602cc04a8077027604fc00d8065000e00ac11582f101661374061895b09421bcc0468683013a0494036401b932e2cfc02b8429025613b41c28319145a270c4078be50e95005e0038065126a25240008b5304563b8c02b89b100e229d459f8017003e2a5c549801b004a0fa41f1832b0256110c03a821d01e21b1c052816702fe045c20f815300cd00961498b56803f001c0328a7500ae3b8c49a858f1d4e0054749800116a6009400f81711ec6021a012c065000e005c53a80571dc63a9c49a80151d2625240008b53005637241158e0b1ec600bc1f483e306562de4276807501e215346c781671a1607e40668b5700a600141e48a6d00c61d240128137060600f479089ef13ea045424e8111027e012201ec0071c162d4c0158dc903f2014c1e48ea7019a001453680630e9204dc74987831bbe1d047ba83e90b1e00540258013133e20ac05880270c6a013c6be402f92920a4c5ab401b800e01947538e0b16a600ac6e487251a16068406a8053079200f40398f211bbe08ac178801b003e05c425c83c1005e05147b18749008201fa00bcf6300ca001c0008b53012229d402b894904560224003806500022d4c01580910d4229d46ef89971362015c7718ea7126a00544a48dc904560bc47058725152e2a4c08e80731a163c840d080d500a60f2401e800b0b26005c00287410e9204dc4cf806900ca001c5a9808b01220bc45ee80ab02e2049c07f80fd166101a603e801b052e0f0403f8047036214f41aa80b700d2205c0b580d11dfe2f1c4b384028113022418a881316c10226003806514ea015c77189350b1e3a9c00a8e9312922d5c043832b0525021e0328ea70002382c5a9802b1b92363c0fc805307922bc47ba8b57129208ac00d82670782342c11380050f06004c79089ef13ea03ac08a407f800e01946c780731e423a9c00a8e0b16a600ac6e487251a16068406a8053079200f40058593009635ec31a8027080501f6003809106560a4c5ab401780ca001c00087251a162d4c113814f02e2005c6bd407580ca08ac18a8b9680e701940038b530456037c081849d02f90186061806080df001c4a482a7129a21ea035c065000e129424988b88093001c08d8049008e2fec386837a80cf2a5c5468a930bb206744aa841e8087010c003406596aa29d45a8401386ea004c5e08593026e267c05e4061813a128202fc0710855016e037800680031b9c00040578b8e2d5a00bc0070a7a01e4048832b002d01564858b58808729e45fd83b6808304dc4cf403f9d4e00f67498360807303dc1ef402f819e2d3a012c36b0759004e1ba80a680232d4418b80311151002e0548779075900165a88ddf067900065aa800100ae01c4009807300ae0004071800b000a01c4008812d132e2cfc4df804100fe272413d40118022251c4a289f31362286a008cb570b8e0dbc003804700e2038417c801102ea059427b8087017e1f4c0738a9a80272d3c3e080e1155e279c4a289f31362))) (q (ReplayFast.packedGroup 3 0x4c74982091dc6012c6c780710006137c5578d7d04ba09c4002836b00162fec7ba8b571ec6127403c8997168e26c417884e5071202d42ac814100861d2415383e9026e184c02883031a1618d41a48581001202f4258836f136e01741e0401380b200460008011180a000c03980548023000c00086cf00e6042a007c07916aa019400785c716ad003e032800700e200045a9802b00260a640418097000608ac1788011001e004a008c11309be29e4557803b068e0112007c065000e00045a9808304560bc400882e304ee04043e181cd001e070c15c401380ca001c0008b5304562d5c038800300560bc404b826f0f5e) (q (ReplayFast.packedGroup 2 0xac11582f1132e01c40098b47093a002400284df0f6e1ccc3e98b5714f22fec5a785ef090e178c245888b079e010c2c4830b006a046455c8a2d020e1e9a004c00700ca00245a9400b80f2000c0064009862a0214303400580ca001c00780011c162d4c11580df01d200ac0088a7500a60f246e48387061e) (ReplayFast.packedGroup 0 0x80030d9e0152000cb5500ca001c005800116a6037c00880790006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400820000000008000a0000000000400100080a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400820000000008000a0000000000400100080a0000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400820000000008000a0000000000400100080a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 87, 100, 114, 157, 159, 175, 213, 219, 230, 235, 250] 0x40008400820000000008000a0000000000400100080a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
