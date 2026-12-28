import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xda1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344668c9)) (.fork (leaf 0x102175) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5a034)) (.fork (leaf 0x17a2b45582d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xde1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca1d432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xde19c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0x1021c434831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x6b056)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xde1a433827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2e45a895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x112a23) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x102159) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a839)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x104a07) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xe618c29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a2540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1b432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436869) (leaf 0x124818))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x10a177) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62cc49833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5602c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1a433863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10e1d9)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622a452889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433847) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x112a23)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722a453889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1121ef)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10d1c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043e879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0x1021c436851) (leaf 0x124898))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10f1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5702e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e020c7cfdb031e3f7207ec0fd01fe1d1217ac69917c61a6a176c62b0ccd0bae0e7823a85c326e417041a183422cfa173c85516810b963338be30cc903b6076817e85c72cf43a38bed0e890b864e7833307290b4e09b817e85a32d141688bb1061d0b461898b44859b0f145a242c1967a212c39482c0858713845a642c1967a16945398746857f0b2c1628174826325ac0988970857b048421b42bb8f4a1eac15642b9830a1b6c39286d2848b09145d2823e8337066c59f42b787d20ad628684dc8567144457c8b42855b25e415642b1867a0cfc0ba42ad92fa05fa14ec50d0a1e2042147c911122a05ea146c4f70ff10a2e19a833102e90a2637b850d16850a1e167820a850b0cec19c817485070c6418f817c85033ff48064205840a38da13fc2051c6909f61028e3284f708147184277840a38ba0d1c1a31a89098e0d18d4284b7068c6a04259834634fa12bc1a31a7904960928d3684ab049469a4237824a34ca119c1251a6108be0928d2e83bf077c68c422b83be345a114c1df1a29089e0ef8d128443077c688421d8016342210dc1ed196d08660f68cb4842f07b4659421383da32c2108c1dd1929078e0f18c84841f078c64141e783ce31da0f7c1e718e906ee63381ef03763162106c1ef18a9082e1d3839484131e2c370874c840f1ad435b8b5880af015c02980550d3221bc59f42059c56000471642019a361ba468e41ff9032206c40e881f02fe24144848b58832f065c59f41fb80fe01e20fbcc8d191e07a62f98b4083c318245a441df9a1a061468741259a5634b4091c1230df204945a1412382462cfa0decd1b171a34720dacd471a92052e0a58157167a1c8459f41a39a72062469d419399f633e45c38cd081b7036c672400b801633d46728195001607ac0f68cf50326329c65b8cc9001607b40ee8cf5032633dc66e8cdf19a2331465a81f71949065665d8b831979064e6728c9d16ee327a005c1fb034607b465c81eb195607a464d81e3191607840ca81b5037a077c0c9800b2016402460d400b801630a20c9c193186d077e0ef8c40837b06f462741b5836a317a0cac19518dd07860f08c7c834707b40f581dd03c6079c6668ccf197a32dc6538ca9193e325c6428c7703fe06ec0d18c5718b2314c623809b188907fe633868118c507ee0f681eb03ba33846718cd103e2332465b8ca903ef32546468b75191d07c66688cbb16fa32f20f7c1ef1886060462241ef8346311a0f6ccad030e32ba0f5c1dd03d232620eec1eb03da07740dd81a318d231ac6318c5718b2314c6238099188907b60f38c7883d7078c64341e983d2079c0f08c7a83d3078c64441e798e2000c63941e398fe060c64041e1832a07746364195836a065462e41b5837a06d462641bd83be06f461f41df83be07848049007183107860058c2683bf064c61a41dd832a06ec62d4195836a065462541b5837a06d461e41bd837a07748039005182d07760058c24837b064c61941bb832a068c6244195836a065461d41b5836a06ec8029003182906ee0058c22836b064c61841a3832a30e40d181b520023ffc60841b58016307a0d1c193185906560ca81a32006400460941a3801630820cacc2f03272ce4615400b966a3072004c009179a002a0c8c0091796002a0c7c0091792002a0c6c009178e002a0c5c009177e002a003c0091756002a002c00516d2001a0c4c00516ce001a0c3c00516ca001a001c00516c6001a000c00116c2000a0c2c00116be000a0c1c00116ba000a0c0c00116b6000a0bfcb3b166e2d520becb39166a2d4a0bdcb3716762d420bacb3516722d3a0b8cb2f001505be57f800a82d72bf400541659526002a0b1ca8f00150586544800a82bf2794005415993c6002a0a8c8bb000d053645c8006827722dc0034139916a001a09bc8b3000d04d64588006826722bc0034131915a001a097c8ab000d04b645480068257221c0014129910a000a093c8810005047e43f8002823721f400141198e2a001a08ac713000d04463888006821f1c3c003410d8e1a001a084c70b000d041e3848006820b1c1c00340ff8e0a001a07ec703000d03ee368800281f31b3c00140f78d9a000a076c619000d03ae30a800681d3184c00340e78c22001a072c60d000d038e305800681bf177400140d78bb6000a06ac5d70005034e2ea800281a3173c00340cf8b9a001a064c5cb000d02ee2e48006814f171c00340a58b8a001a051c5c3000d02862e08006813f16fc003409d8b7a001a04dc589000502662c38002812f001c2c28004812b001c2c180048127001c2c080048123001c2bf8004811f001c2be8004811b000c2bb80008117000c2ba80008113000c2b98000810f000c2b88000810b000c2b780008107000c2b6800080fb149c004407b8962002203bc4af001101d6256800880e70b04002407185760012037c2b7000901b615a800480d30ac40024067850e0002032c27b0011018e099800480c304c4002405f813a001202ec0990009013603a8000809701cc000403f80de000201ec06d000100ae03280048053018c002402780c20012012c05f0009008e0158000804300a4000401f804e000200ec0250001006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d3c59e44c980022222262c18d1529130e5048b4a800b001445e41918322156a260c973169112fe4b68b48897b000414844b98006174220ac415169512de0c2810087ab062c1ea44b383121c5a258c18300f100b60c0802c833b067459f441d883a2d2a20bc4171695106e20d8b4a895f0634259419983322cfa035c00300d512b60c286d28407080c5a144ab94162d2a254ca0d1695129e3a58b3c894b1d1459e44a38e9a2cf224fc7471679124e5078b4a892306445944315862a2d12185c30b1689123e4b88b48891b25ac5a4447980122cca239c7f9168111be5028b4a88db137c5a644618306177a114c0090ac5085e59e871f14e61d2a0f3c1850f92073c36986f7168506565a58a7b071e0c7a022c0450b562cf2056c229015a340c67c86af19f502b6230821719ca065410b8ce508c202b40f38cd7197e084c20381f7041e07bc211820d18a22db4629419599a233540ca81e6815b32ec0568cbc88d33bbc0118ef085bf0b5c16f817488cb35fc3c98d808847108c6324217842e33b21d8c3b11fa1118e1d88fce88c3085c67741f783ee3242203c4071941117e5a0881d0ff911767d584a31f59116e24e849116ad0c8674d83211d3911666ea88211bad115e5a0881b0dc22002226ceef12fe3bc2224c5a911f1110e708826b1c1d10d66f18de51baa375c6e48ba71b8110ce4058b428863048421f419f833e2cfa217c97b12ee2d6215ac2b5169910ae1d083bf073910a624d814108d5109e46383c78b3a23ca197c7250e5605ea135c26b10ea2d0a188c24d047908760ec81d702e908661e283c70423181c34c41f1814a033c47841ed86222d120f5c7390e7605ea0efcb4b07be11d420a41dd830216420dec7350e5e05ea0d1cb4110022fa43fe412594d627bc1da40db9d360cbc74e400b837a109c0d1812503c634a40ef82190422002c0ee81eb03da342467c8d0b197607c406d8cbd19f618fc64740db992a32a406d8cbd19f619cc64f40db996e329465a8ccb19ba036c67842118422331410e819319b1086610e819304323374679800b1a15109e0da8d52837b359c6b284271aaa06f46ab442783c6349412a8263045706d46a841e38456109c10b8cf303c6086466f44279a0e085c6768ce51a0a33ec5c48cf8842f078c66d8cd903e2079e0dd8cc083c706ec1088cc68377085c213842903c6079c21181ba885307dc6494427880e328a211cb450846318c2db8c6088472cfc631805b18c1107e70e80071c3d106672b80051cb1104e5a28e6505ba399a208cf2906563caa207cfa114ea3e8a1d8cb4d1f9a0ec47e5440d9fda06447f7421b9fea00247fb42198422332c10d840703d6329a108c219081a07dc108440d880e3292205cb451c960abc72441fd83fa2d0a204c117034a067a203cc9d03c2327a202c8c51372166c479440391ea23ec2d1812d02fd10061d884e687ff17ac40143fd8ffe2d021fdc6e70ffd0fe65368a5a87c718842cc859087c3187c310817a87a729ac52d43d19efe113c7c043cf9696282c5ff8a0c879b1fdc5a043bd83922d5a1ddcdd51bae20b45a043b594ae2fc452f43b189ea0e3c5a543ad89c62d321d1c9eb13da05ea1cbc74916790e3e5728b4086d31a741b4838d8d5205fa1c4c449089605f21c2c0af016605d21c0c47108f62d5a1bfcb4506560c521bec903121a05fa1b4c69d01ca1a6218fca0716950c5e53588c114ad0c3e136813d04890b9e2208b910875076e35f86c116b1038e3d787ab16b100d63d687b316b1007600e8547169900ae45f817a8047263c4c4817e803f2e3c0ce401d8046007400f802b05a100ce4b78b4880632304479402f861e2d12014cd851b3500864ba8bdf12dd007e0188b3d006600bc01a80030046007c0c08a7305ce0084071871f0211008600f8021005e00c40118033005600a401a8003003a06041b4837d167a2d3453982e7060e03f45a18b3f16922d14180860703b62be41bd84a110ea0674188830d086613742728bba81c70cac59e8b4d14e60b8417e80eb05ce0b8c5a480e3063e05ec30180d5062e25ca18fc6db1681038e5a480eb02562304479888b023605fc071897284e30f6418f41db96862034407827103b608ea1becb3d169a0b9c17082fd167a29cc075832b16862cfc5a48607168a128418882af12e60354095817b0e4a1d1c36d8b408257047c09588f286f72cfc0d08b9103350c1e1838b3c86db23fc1b6437981c6039c34f43779f6a06347db4371974208f21b4c021003a00a41b442eb84ca0baa1b6c6ad13cd0da659f812104ca06821b3c39717720e4a1adc71f14b50d4675f8ed4869b3cdc0c58f38866b3f5c19a434b87d213721a2cbbb09c90d0e40a8b4286830f7c26f4317862e17840bf418f831e3f8219ac18f1fbd0cae4ee8b48864f230c479432390de21b443c82eb16850c7e27984e686270c4c34f4319827205344784317825a04bc478431397aa1a82186cb4303b60c4c5a04301967a212c18642a385460c02189c81b10290c3639481088603227c5a54109967a1d24084874685a70c0459e40eb81d60b4a183c111021a1d12169c2d302fd03f607e8b3c860b2d1424a83108607187c2ef4301822a043c3a242ff968a126c18842fd85c20b9c17242d385a604ec47842fb86c22ebc1b142d381d60b4a17ccb3f0936066a17bcf7f089a)) (q (ReplayFast.packedGroup 6 0x182a308cbd311f1183e3738b3c87f7093459e825307f62d02087c10f07f918360c0821c8c17207c5ac46099dce3bf22fbc26d02aa08ea09fc055027d17d6052809d0d3517ce156848e8bc30eac1ca40a7893e029c25145df865e295a10bc2170bbb2f9c1cb45db967a168c539878f072d17667bb8f8a8baf0dbc0be45d58a2210440c7846304560cd412a45d3888a2d5a2e8c0a3019e1a6a2e7c24d061d17360e78b430b162f842b945cb903a05fa2e4c26f16ad171e16d82d5043917161cc8bb70729170e6d98dc88b831ec425245bf8b4629cc2dec8f517f623da2ddc5e908c105460a884c081db2d24303848f026203b434f45b989da13622d7c81d099d16b62f7894e8b5720742ff84ce8b4f000410e45978b4223d42b880cf17ae19b22cac897120223da2c9c31f021e124a2c8c23b172e09022c7c5a311ea163606883968b172d0c37a881b09ad16263518bdf0d39138659e86e109c2206c0888b430946052c175458794d6161644d80bb91e602ec47d45838b421aa433645818d4e17f434f4573839e15cc5a1457f8b4a29ec479457d8c0611822bdc9c70b4a17c442a86668af31c7c39b8311167915de125825f048915d6125825d048115ce37a830c8ad7212c2b54571819e02ec33440e988e603a41fe456f8d4e15b62f5866a816302c405a855c84e3073c138456b8e3621022b4c5fb0d4e1a922b3c59b03b915962ce81dc87bb0f741ed817487e70fcc5a645639696124c25488970dca05fa09cc4a902720c7a2b0c6e509a1157e44884c889fb2114394884084e302dc27e401f967e007c0cd413f806e02d409f802c83ab09c45a641d383aa074c0ba455d87e20fbc0ba44fd84ca093409e8246871f0e3c27e8b4a8a1f3d6c7b7427b9e963c7c13d450b9dea3c22283cec91dc914167648ede8a033a8475b44ff841e3a2a27cce771d15107e73b8e908827107c20944f79bb637ba27acddb1be913be1318dc4888736bc6e244239b5e372a12bc2571b3506d60da8d748833356c6ba440f836a35ba205cd5b1add09de13b850f1e1509de13b850b1ded09de13b85071dc109de13b85051d9509de11985011d7108ce11984431d4508ce10784191d19083e205820f046609dc720440b881639e2107c40d041e13fc703440d876213e46f843b186da13dc6ee436d84c613d46e3426384c613bc6d8426384ae108c6ce4257845e095c6c3422f836a08bc6b841fb8306004c14281fa836b08840da8d5c815f270c0c5836c80f3060c057807f039a01e20ddc1bb04c507de0dd8ce903ee103c6804221837608842068cea86ef0ddc1d8451786ee145a288c5110a2d156e7be8f908ab33dec7c845579efa3e3a2aacf7b1f1d154e7a98f688a9f3d4c7b3453f9e2a09fa29cceed1e0514de7758f028a673bb478045319dd63c02297cebf1dad14b674b8eac8a573a6475645299d323aba293c25b1d0508166fd82048a4b37f410245239ba6379a290cdd11bcd147e6e98de88a3b36946dd400b8016364a28dc00b1b21098e67482208377098c0dd8cc284c732fc66b421b9fca086a12acfe3043508ae7f18fe8815b02b46bc420d815a35da005c0ad001635f20f1c20d1abd02b628d822b04c6095405681e31a4d146e1068d628a3308346b0421b9fce086a0c7cfd9031d0ec67e483b08a2f3f1c1d844639f86118a1bbcf9f06ed14467ce8376880f3e6c20344119f32101a13fcf2704fd09f6792827c869b3c8c1a684111e610d361a68f3e8a1f3bcc285cedd0a0f3b1c282ceb50a033a7c221ce890833102c73a425b9c8e096a12cce4504b108de7218236882738fc119440b84ee104c20c8e3d0816393220cc4191cb5104e2098e68840b383410242279c16089a109ce090425107e702820e84ef13fc13b841f1c06110c709441f883e388227fcded09f3376427bcdc309eb36b4277cd990847360c12bcd6d045f06d46ac422199fe07da0dac40f036a095c1178d1f19fa08820dac1b51a95103e673840d997e334a0f7cc5303dd0a0662881ee84370a0410d840d1fe5086e10d8ffa85030a04207840d1fe1103e10d8ff886ef0ddc7d9840f1f510dde1bb8fbc880f101c7d8840f1f4d101e1bb8fba84ff09fc2088f3484ff0d347a1427d84fa1044799427d869a3d0213dc27b08223cba13dc34d1e79096e12d827b0816395213dc4191cc5096e2098e7084b3096412d840b1ca5096e20c8e6084b3104c7374237846e09642058e5084b3106472f4237882639b2119c233046e102c727423788323972119c4131cd5081610282330886386a119c41f1c51089e13f822708863862113c41f1c4d084e13e82130886385a109c41f1c49083e13d820f08863852107c41f1c450836106825b015a348c11b420d836a353a0fbc1f704b208cc1138d2083ef06d46a641ef8426101c0fb820f03de083421144e78dd62d02166c8c311920b341c943e382920c4214bc18107c50a46000829707b60a42080c185029e0474080430383060c0a186c1cf061908261048b3c856f0adc5a6449999f61abc67c4009893200241e1853d0ac513963348bd90cdd138e11e8b99048113865a0880117b61ffa26fcb4d09ce2e94270413182622d2226ec783167d136e26e8b4c89b3139c5a644d790262d0a26ac80f1685134e3fe8b4089a31fec5a044cf90222d0a266c80d1685001e003887a8997) (q (ReplayFast.packedGroup 6 0xd323c2c05702e91e0e50b8f808f0335fc0dc8d808c971e3c325477f822a05fa376ceef06ea3bc210dcf551ebe3de42ad8511031e086c19a84630dda10423bdc60716911de674d87791d390ca674e8e9b06522d12196c329065a2d5a3bcc32d1689142e285827a805723140154773899e2fac26a47538c5617943dc87528edf05140a381748ecf1b9c536831e8ecb0a3c2dd475f96820e3c32b864d051a0b765fa83cc81eb0b745a240f18ba603c407a83888eb72d0c6df84591b92377a375cb3d0b4a1baa204c409167d115e5a0885508ad07de5a0881b03ed1d665a18151020a03b23aac923124e05ea3a9c9270c0a11823a7c3390e9b0a541628662886b379421a8dbf1b911d2e1218b7904751d2605e802c8e8f1c742cc81dc8e8b11445ab46e99372169433442978e3a0a5a0e2cdd50e06375a0e0c1c1038a2d5a085c10b0dd22cf23a1c7111ec50d7e14f836516e60d7a0c5c18b16b11cfe43584328e7b211c5a04727908e17c433347238d6a000c0be472181d21ad238dca6b0d1d1b2e4dd89b106b9139e13a81968217042c2738b4a8afb23ec05d813b02fd074631a857c838f1b2c0e88b42837f35fc6c081bf038e05f21c6c6a707191a7634e8bdd0d411c66039817c8d8f2cf43738a6d093d0d065a684f30681016e02d8b448bab09ac133869e855f0abc5a24195969622440ca41a5967e045c0d2819c85030a047bc855b0dda17520f1c2011ad62cfc59e8d57035a078c6b98d888c370a0430d453f8502175222ec6c70a7d09ee22e86c704f50d36363834c8a33080428c44138c32104a107c2010c3207bc1078e90846f186411b43b1840207bc1d88df484b3186412c45278c32149a106c20104191c5e10081e2836b07bc10081b4815b080405644ff83de080430c84fe89df08040f784ee86db08040f7836c846707bc100861904663ada207c1ef0402103a206c20103de103238ac1ef04020ec46f74257840207bc12b422f840207bc1174221840207bc1104193840207bc0c94263840207bc1318dca8a3b002c28e4511850214421bbc28106ed145e1408516880f0a042034411850210422a9c45d0aa5153e22e854e84fb1b1c13e427f8d8e3c5c13f471388ba3d3a388c45d1ea11c3e314862d02f51c3642386fa8e17053c0a981748c430484101415d8c421cd42b3415b82b605740ba4709886a36a46d9470794c629a45ac4705812216c41b447039056209c0bf470196821ed437fc81d03451bf618d83d516ad1bee436873310811be60a283108de333ec3578cf88ddf32ec3138cbc850f152c14346ed9f1a3dac7b946eb90aa127a36ecf7f0d6a3e0218ec1ef040208bc014825708ca35aa18dc31b063a2d5a36cc28305520c522fec5fd16911b5e59f82650242067a36ace87168a3aa475586d386423a3c368ce731cf51b3e7528ea7064239cc27c46cd899a2fd421941bb90d61f3c0dd46cb8f7a2d022efca730bbd015e02b802c8d8b29ac52f451b91260c7a005c2010a361b2c6b486c90d8a002a365c20d00151b260d68d5488bb3d141f98f468403346c22e8d1b1a3a1b241008b408d93042c59e445d9696139c68e428188ba2d120f7c1ef0b520a02363cf1b139e3c6210dcfeb04351b160f180ac8c0318d430084608bb709342ed871f16791b0e0a486c1892a11aa31cc6390b661592168c37d05a11afe2328d568d7b094c30784728d6f051c3494049825e04ec260401d8092007401646b59442287c0bf45cf82aa055c52b40a98152173a359c17b037a18e42d981dc83cf05ec36f81bd168205ec1d181e68d630eac1cf46a596961b94448831e8d3718d431c817a8d2f04ec09784be842f2cf43c7871f042d16ae2d58b428d2b2be426c4693806e00b2348c0a101921a6a04dc6db093d026604d80990d31054634f809f0d3104ce09981508d1f2d2c0bf8563112e053447d468d8d5216842c1868b97ae19a22d7cb430bf616ba344c6ab0d5a2d62343c90114ca23ea342c6a70bf61a8a341c67917ae1582340c6a70bf61a7a023c01d008e00b233fcb4b1682023c04986e50ac604641fe467d892e11aa181c601060519ee42a85a505c915865a0881b0ac119e65a0881b0dca0ff2171cb3d14f61b9c17146778532198a09ac8f5026a23ca33ac5a90b4a00b40a38b3c8ce72cfc02a8b3f094204840a9819684132cf438f82088ce3217442a823f027a2cf2086c473021a134a331c2ab097919865358b4a8cbf2d2c14d8a6b063d196e01d802c8cb3181c17a46518d661ac45ac46118c2223ea192c32502f9193e28684e884132cf43c586e104122f4c265464b8f1605fa324c2f71f15191e7b98f86836f35fc0db8d8089f711946b5840a89a313ec0c841f7968213445f384d28377180421941938376064c0fb464582c62d62307c24d0c1e2d022dfcd7f0f52360221fcf7f14423e020d6cd7f035a3602010c021169110ee21d8bb1087d16362d1858d0b7d190e59e86e10f52128a2fec97d0bfa123a320cf5f1ee517762ee84a68bb7094c12685da8c7f36ac6d94613865e184a082c4cf020a10ca31bc89b14d6164a319c253049a2cf45398208839b0b6c16a81748397072c0e681748c3f098411f461d849a04f411f461b9ed60bdc2aa8f771f16175230cce39054638ea30bc3890879174e22385d28c2b09441258b568c271b54256460b9032) (ReplayFast.packedGroup 6 0x8fa275c2490c3d057e0af864488c72d34275850309b10cd62318334850320e412d82810c361fda29fc8330dde16da0f7c8350dde20cc0f74205906a20e4102421b9072086a18ec8330dde0c72280c8390a7d09ee41a8500841f20cc377827b041d0ec63778833076114be41a852e86a320d41a841b58dde06d227fc6ef106613fa277c6ef106613ba1b6c6ef10660db2207c6ef081d1036377883308191c5637788330e29095e377883304ad08be377822e83271bbc0c94029906600a2131c8330dde098a28ec8330a39002e419800b1b4a36f20c7c839031d0cd641c833490eb20d475d486790663682431c8331b3d218641a8ebc90bb271c2d4866690b7294c527884090b32d3426c8ba308d921461e280c10725172e40d85ca909f2c7c3188840846720cc41a86ef1d0e08ca3ffc7ff030e1ad2426cde11b56110a424ca6d0e52295a421c8330dde103c01486c904ad20ee22184f589ea084a27ec86b0f6a13f2089c5a302fd040e0898103096d20e67e985151fa920d675883371d6510d66e784348cd719ac5e8866e821f046408740cf83e2033c60088f882871cdc0a18b3e906736540e38d968e132d0c6e08dcd0e1120be5a684f3066611b21a0cb4d0a860ccc1a0482d9d36240c74e4811969a204426d42279ee63be411348298e863dda1adca7306b5077e5a582a103bd13de27b8412904f2d2c15084f30839209613380c10b2112fe5a48033180e12fa264c17b0eaa1322411c9b9139e0e72110c6ef04411fe66da8dc90ff120863898e92902f20ec6f548159182231c0bd4813969629ac249481197860eb2407c7bf0f8205ea110c6f1044118e64628638901b29746018a5a87370e745c2839a82031574080480b8bd60f323efc2131bbe37ca031c06302f9089e3c38f5e821b117c086405f86ba017c1b2421384f6084a0f7c27b03dd081613d851f1b9e08146f185271bee14b411383510e2614c4749845d1d52155475e87df0a7d104e13d8412901309ec113452584f61492403c27b040913fe13d84fe846709ec11948058c4a26e44d540c79352031c1ca40bf84ca08ea028c0bf00a200b20c8c4ed09e21f9a026c4f1032100fe01f804d03f9200e02a86748dab3a5436a48018c46211c42044ad93da12b231fcde3086a116431f47ff88a611540be45e18b6617823fec70316811fee6bf87b11b011fe66f08da908851fde7aa8f5e8e471154391477f814e1dfc2514325927624dc23740db9d363a7406d83248997132c5e984a28217042c5a0472388a61c8a030c06108391fd60ab82ea83db2d1418a8b6f03d91fce74d837d1d391e2e370881b0f1612ca3f8c1230dee2cfc25084368fdb128415e47c5849a2cf457186bc84f738043b28dfe815b09ec056862d1ae502b60568d8c8c5b35fc6c08d6b173e35a22f0c62d0acd01ce2a183330bc101b6303815080d301a4036836280e301cc0388362854f0a9c25e434b8f6a1f145a18b4d0a1a0ccc2a1834a857b143415e47eb9696130c5fe84a88fd32d1402c83c506151f9e0d581a716ad179e2f384608fc32d242468c05097d1f7e7688f8b1dce3ddc77e87c70e851f766ab8419167a36246c581ad1ad2102a3edc0b7049a0dc61b8823e8f970f140e683668aa70b1c2a9410d821a05fa3e4c86b0c461a7a3d5c26b04ca133a388c62310811b8e59e878b0dc6128a30cc8650d561a8a2dac5b5005d154e1d3839c87db039c3d543eb87d60fb43d6454f9f0e101a291c23d16fe090a28fc5230a3e37546eb8dcd1b822e9c6df40e78cd2039c333416f863e05bc25544e199ca1bbc0c9434d819e028c350409b8d262cf40c0802d02f6011404d427f89c22d0213bc27f04ed08de13f854e8427084c11b420d841a363213dc0ad1b1d09de388855284b71c447b24201869a3bd478741ef84f618640f7820104ed096612c861904b63a123ddc2591d011c4e12c8e7e869b0d34389427d9e2609f23d6c0c30f5914565a48af90a2a2d0a3b2c85d168106f61d181bc8e9f00543dd471d81121d92386c6230e1917360e385cc86630b5419886768e0b271c3e546398e3a18e2341c08f0e09094e12682530c1e127a338c683168119861ed86768537211c3384295852a0a6c14c866111f5197e14c865e8af31ccc2bc42718a8e09c2218c50d086107ee00681fa8e8b0b5c3e4415d918e057235bc3ef0e9d0a5e2d9829683a3249c0e843d19efe3e041e887448bf302cc35b45e38f72178c2fc8460837706ec5a144198a3210623ecc26b10d609123ebc26b04ce1b363668b428fab2334465817a8fa729cc09a47d1913629ac4794485818217120f3c1e7168111fe242847f16ad12c60ec8b4c817302e425847cb8be21f2a3e6c5a111f11f2e44d8ae3129d1f261f586628f8f3c4413e47c382a61ef602a802c837b05ec0de86f70f6e12b23ddc55d0cc51ece5a58481088a10723d7ca730b4a23ca3d6c0c502e91eae09a817e8f532cf42cc86c6895b1b7c256415d8b6605723d2cb4d0a8e0eb2327c1cf0c9d0f9e1f283e702e90b765a082dd08e51af65a088590dce0b7435e4767967a2d2c3b386c70e560e8a3d1c76716951e7e57c84df07b22d323cec3c5073d1e6e06184b08f1f02e405e81748ef30e8c1da445d88ba153a194c3290ef22d5a2dbc22f04ae00a40d68d6880b7016c2db8b3e8f133be43c3c7131e1a)))) (q (q (ReplayFast.packedGroup 6 0x169453d875081570eac05544618f821182438ca6d14ad17b64e385ec8e2b1a243e4421386da084a362cdc10e2913464878b48837f0fa436241b79692276443841b19afe36040df8b3d08ca2cfc0db81b083971eb40e580be890f121c268495986662d3223ec47d0d85255e23b86c292ab2d244ec895396920acc2868b430c0e054245cc32b078a1602323cf6b1ec23dcc7c68517031e0cd4203864711723e222f9cb49020a17ca480c60b120207fa420c63b10810b0e28682c292a30e241548440929b271c2d286648ad721b42b544158b4a0e5a030c0610829252e09885ca8ee309ac3b842b385662d22420c86b108113f631d84fc92930d44298494784f208a20a8c15101d925163f3819e928716fc3fd817e8b93097c2e44941855e0dfa49bcb4b168221f43738ae30bde0f3c09c877e918b25ec462484b8efe12a20b2c1650d111c46425871088a305542a5846a836306c40be402f809e00ba227c451089e2d5a462c977055a168c49b41af835e2d5a1e3c8c5078d24ee48785ac8c8f3dac17b86468ee3048c3b881968f4f1e9c21744fb89f61b2445e493781c60e5a3c1c7831efd24d62fa8691094d109e21383a2899b041c08c84cc9267016c02c869883fb2d0c286812103f918865a1850d0c4124c623e842889f7106445e84fb0e61112e43582108877045c225843a925f1694539881511e524b66ef88089257168435486689243088449049299d5214ba277c4ef124b13dc22c8b408c3b02dc30e4921883222f245dc41d1175247e06d81870fe50e961d285d28c1b18340f3421b9eaa218c773853708ba086a48ecdb30eb521c6303848e87a720541e9486990d21ccc48c447993ae2bdc43884788a4b0b5429248a79b7e229c5a1491b8bf60d0a48cc847109d23665a188690f6a162a3cec09d11f113d610e88c8842713d446c821289bb023c26e427d9df209f2055c0ab0f39245e3dd8e9292273bec13e48dd91ba1fca2c5cb430dea206c2c545ad92fa16b23cbcbe10685076e67d81db19f117b62f6897d129d095608a87ea83e316840f8866c831f063c12a458b86862f842c547958eb6227a351c7950f2e2d6204fcb3f013e1a8a488c099074514067e08f6b10ce3b9c77e87c704ee15542808f8b1eee1d0c4178f54921b2f14236490b858e1e72484c1930815241e754886291ab3b64282433d867a0cfc3d688d491cf0ac415a42819d263aa429785310501233e3da880085033a3c43188b71dce0a02453cb411b52116445348b99eaa143a43cce730c5121d67748efc8fef2bdc3fb41c39afe070c6c04629883e21d474384f88bcf18a42f34227844e3e1a430c76f04891c8e7bf87231f01086e766821a89671b942594525867a198a080c1d70026040212cc52504b1201e40382588a4f1494293422b900e149a0c7c18f045514be430852e90cf2184769486390c23b42106c20d10cd02b60568866901337e440447319b16218a359c8cf169917863ea86b28aa31cc42f040c78aa2031a38ec0830e391d3e008874e87b7247445c43038f6e21e2067c5e50605029605280ce86630f6c198441391ce104a482c0a10989240e48088ff0c151cfe19983ab0b8912f65a186070e7d0a9615284bc8b7718142dd47158e2a104a10dcefd1dc6086a47ec86910831ed442048f183fa017410148e39bbe13d23fcc8e30ff123be76c8ee289bb024426e43b18666082a109c3b104250f9e1f3846c8c5718ac317817a9127276444940c9871a03241b448ed87ce2162474c2ad0e0900a6014842284cf099c0e7859091cf36a438a48e58666154a412c547039e20920f1c1e310c51f763ee886290eb3a9c43a48e391b2377a470cb3f1ad606b411948df86560bd2351c5b10d45107646688cb0379105e5a5841d1716105a46ec18901b5236e344866a91b311646e048d78e960914059821c91ab1dbc11e48d399a2355c59e8ce50de214fa468cb4d039e151c408425b84b63dda123c249048d233e1f3882e89c3138411080a919a112e634884b8919302dc18846c587e61b12079c0f301e11b161ec86c516950a0677e8ecd0f8e3b8c13b8789050122fe6fb8808917b362443148bb94b2302c52a421b8f8e3be43a18787043522e62f48600916f3a9443a48b19bbe22c245ac40b005122ce022804311e518063dc860091633a3c6f982131cf522be3e385d8915b00a46da48ab8052110a454ce7d1d1d229e22184f6914b3a9443a8ecc8d9f1b3c43a48a39136204a426cdb51b7e1d6c6e4884c913f37cc10944ef99a2339437884ee881b103420945d98aaa1d0c2ec8500913b168447a48999efe1ffc7c04895910a1412449c9b1118626aa445cb4b113629ac571831e91130c8473948878652221627c827a90af215c2484883911e22063db87b902f5019611d8065047900b602d802c8f9f2cf42d28a7302111b8e59e871f14da1b8a2fbc0c10bed179e3e785e690ff09ac3a5487d96822b8c43dc6e705b920ce6b48833167d21e639786f7095921de4da86668bcf18142f34833881e20ca069c0d302f520e60918835821612da419c0290d7e14fa367ce87168a39f474786ce8fef276c23c47998b0205fa377c7990f4205fa26ec38d0d0616c4064cbdf0d45027e04f80c909b919160c3817e8c3f092412e824289ff13fc13d461b8492097c12143038f720c0a2dbc24904be) (ReplayFast.packedGroup 6 0x2d02059c45f11823a1c7498ea90a5e3c144358b411076211c26b8e7b10b602cc7478f931d8a22dc7e08ed904351a1e064805b168216ac386868712fa0732329c6d7168112f631e886b0c0e25c44c18231047223fc49b8991099e0a3447383dd169620c45868b13169a0ccc5a0870108da207c40c860b071e1c1c25e80f50d0e024438844bd961a2c4c11c8b1f046223fc5a08983126e26444358607099e2d34199846d071e20641ee8b4b0c7a25c440f8707097a07fc30588310e02239c11a82250ca6016c22f82a3112e14940bf87ad09ba25f2388ca130ac51a1e1c6817f0ef6262a25ec983132208c411c88ff126e12f4091828d11ce0f7411a86b7130e1eb441a8138851b2644118823911fe24dc4c188e707ba2d2c11a82250c7a0a341ee8b4b13d626b2146c0c30182302c4f5886b0c0e12f45a68345099e25c409183330a122d0423685ab103e20641468b0d162628cc5218b590ca6016c34386b7130e154c3d68a13065625f434b87568d0f07fc22f889713f624140bf428d908e0ccc43587110e1a135c59e8b3f033e0a340c8810b085612dc0e646538b12086406485530b2a194c44b8686935f291c52584d6935b260c43589891681127e24f8b3c932b181c4ec81309327211c3804991846208e447f897a9317208c34649898ea607ac48c498791ca0e343bd49838f6a2d024c0c7b50ce1239e4738b430c0e21ac4c081050f6a2d024c0c231047223fc49b497d967e04740cbc4a1032d25ee5a6850d068925e6145874c91cf23fc11c8231169a0ad419942a591ce2d32149c29305491c6e777836b1de11b6644b817e8ad7339438d856b11a500be5a28283094200bc36c49779502298c40649718d5a275434f494d89262fa425549158dce1d4247fc0c3018a15745a6487f92de3bc21eec0c310fe03141ee47118e521c42335c5eb0cd5233653d86e70dd511d623a86c0836706cc5ab487f847208c441740f1967e06a407841d18bca074224fc5a5093d1e9e15d87a69087198c5a247c98b361f423bdc32b0ef61f220eec8cd03b920f653d846e8e3735ac59f8cd10de2210a322c71b169517a65fe88f48af73b3446e88b689c315ec42a85f117c62532230cb3d0b4a0b8a089cb3d022617720d0c8ff10fe1b32059c1eb107a17a448a860508c100e6056820d0e2e14646b484e11aa9004605980390021067e59f819f16e206822dfc5bf0c8a06c20a5c7290e3e052c05f8b3e923b073c5a08da912391f6e0a387da8bbb2cf438f864b0bb9259623480030a79018e031811702f9257e59e8b4b0dce29b445a832f109524de28a834490772d046d4883a9263172c5a0483b968636fc22c883a921b0e3c26c48f9969a08743fc48cf97fa23e2380cb410bd61c02462c3330a8625c245acb4b0dce29b409c42c3969a13cc1ec82c28db31b640be43118ede0c42449c70b05d521a63b2824d0211217e3c388d51df520ce30380988ff32d3448683ac853f2d2c1ec8b4b02fa0e2414f44338246048421942ef8b520bbc47c40ab866602aa22fc45f11f5011e02381748a7f050433e448f8442123a18ec31d0a7e2cf2189c62513b20c4a3fbc765108e08f2106c20d1afe02b438b8d571aaa2e746c04565918a2cf2015c02b0ac9084e1098b408fcf24dc59e46138112184a12bc2570ff10046008895e8fcb095c4b2458f8b1e2cf2213cc0b084d0cf65de833c8f2f243c4494669811a19a23b9c2c9126116ee48a85ba8daf1ed443444d790d6233a1a2cb4d068a136a162c77316850a46162829085b72d0c3cb84d6827f0b6c09f45e790e61fda292c3ef0a49040648a85e6801f003c080453d8a7a3bba27dc8b509f50a3639d8b4103d6203c2f2828c8037006c00b81b087f31c7c1fc4315967e04f436b4027862a009c1854401838e0e3c23642b3856610020c4c18908d1123e419848e80c7067c012806281f7217c24840d381f6034a14cc29916960e3c32f86df168102be4c089d5015d0c0659e8a730b4a0c023f1c7e50fc619aa334cb3d065e29cc4bb43978f620e5a20bc3a907421f9a14fc29f082d175e151835c8a7b3bc437685d6873b14f41e1839c87d705ec40a83e10b3604d41c6866881e70fac5a040f1809e066a077c0f101e603bc1c4412f967a2154363412d825a04bc47b49778db61baa4abc3d70a960b644ab46138de6184a4bac68d02fd0a9e14982a688bf2f4447b43eb8bd6117a143c54b050e0fac23e4025833e00940cb47dd8ee206665ca819889f713ec3ee429185560a42154c2a90fd925ce4778efe92e30e3c42c48b991722d22272c4e50cde19a40f489cf06b9250653583b4916b22f423287dc891f35a459f8b3d1aaa119445a4033891e2504019496f930a26345ac496d8566136a4b5c0b70e7d25a64dc868c92cf1134762495192a205f24b2c7f9113d240e1518299063e29ec5a5490181020d823abc757098923fe5a1886b0d99043e074810f02fd0b0e1618b4c864f29ac19341ff920223fc0ff44d39682134c481810c8ccf1d94126866690c30e142c881d910c1258e0ba82bf12bf1c2c3de4945967e04f44a244fb8a322cfc6b58d7309f521ee6d987091b9e18fa430c24d10c11a6e5a0885510f515960bd869b0ac9257607a88c306cd0e4e313839287330cac4ec83989147228c5a547f9844214646b988bd1b6a098c3fc8b4092b7)) (q (ReplayFast.packedGroup 6 0x2cfc13281cf02aa12aa0cccb3f09420484182827500b20662083c10702320d0a23ac4751699114e30389d90919037e06f8b4283772d042f7887c81cf1694073401b9efe3e0450f84531afe360400d81bb11322cf43d0828b835a2cfa105c28f0bd9004e009800d0516082a274c54307d213a21e5c3cb0a5712741144305967e016425083048a531cb4400450185720aac3f8409d8992027435044fb85561fb227cc9d90421139e448817a89931a2c33644ab967e2d0c24b806e89271d944228240891f0f140608333073d122e04b87fc88eb0fa44bd444b9d0e2d141be852d11121c4a224c0f51281102e0a4837087db2cfc6b4846505010f7643d88be806329ac44880308767273c2e243a583a60ad21cdc261048d0bbe15182ee857b123c2214189831214f2037cb3f08620af40378024872321fc777404d849e14d4245804c86fb14a47438e92869f073405543498442102a0eac33303a90c1659f812109cd0b5658f8552851317a422442879bd6247444f42819ae622f213dc94d1695090e1f983e914ad086e5a683330f49081612e826916ad07be1d983a4839307243c98b3c81ab16943e94039968200e406a4177883a1de20b4c8c3167a29cc1ee4103859211d206acb3d10aa2e14062863d08c22d2a01ccb491bd62d3401c8da91b6e05dc0b480c3018a15741bf8dbf1b9a2d045a184591bc622fc05b8cd1044214640608ce50de206d427d8db3060a227c3dd800b0a3e0964313863d169621bc1998f0501aa181c26e8b451d0e1adc10d832102060b24143410391ca14b4749821d0ede040c7c988b904323b64754896d0dba14bc36686f50eea259424785310a5614020b4c0d5169a05a435b8b4482d305dc5a6816916860dfc1f887ac83db021c43785e113b220ca0b4cb4102d22d2c18181ed02ee03043138b4d09260d141f887ac83db05a45a580d51682189c5a681cf03ae2d0c5a4875303da1adc5a241ed843a1e3c306818113d6073c5a1886f06061d4c4ec85cd09ba1074306858102fe05e6450888d099105a60bb8b4d1682189c1ec84f306fe2d245a1816906662d320b4c4df0f3e03040b48b4282ef151c5a6416989260a2406fc86f0c0e1b3206bcdcd1bc503562af8b410c4e2d345c280c501860304199815d0aba0dfc5a1886f0c7a2d2c06a844b0b4e230c4dc899f07220e1c1a2890d01be035c3408699043a19c402d884305a20a5206acb4d018a030c2ae8b85016e03041bf8b4310de05742af862702d22d2c5a0837f168600040de80d701aa037c1818a6b1eaa3c146f58cd10442146467286f1036a13ec6d48db3060a227c7398459169a00e46db8dbf1b9a378c45f87131cf61b54005851f04563a54294852f06663dac7e08b451d0e149415582d5054605dc7438b451e0a2d0c7398f6b1bd60e3c1a7834906b219c434d839b1dde3b14469832b1172218c45386830dba1fcc76c8ee70a6613e43678efd08ba09ec76687c70aaa141477187430a163bec7bb87870c8d05de26f846d16923b6428a829d0b9a137414786cd0b5e11a476281230dba1fcc1028f93092a07b421e837d0d6a117c52484ab0fde204a0b4cb85169a0314061855d06fe2d0c5a08b4b06063d547828deb016e334411085190182339437881b509f636a46d98305113e39cc22c80391b6e36fc6e68de3117e1c4c73d86d50016147c1158e950a5214bc437815d0666157c3138f6b1f821eb447c821d0ede040c276834516923b6428a85090c0e137414786cd168a3a1c76281230dea3a3c43184b708d2247c7738533050222dc77e845d1f263b343e383ed0d823b8c3a1842b02ee05a41c081791df23ddc1218d7f04be355c3c3855b0c8e35a40f7463d8b7e2d122afcb410c4e2d345c280c5018602dc060833302ba15741bf8b4310de033c5a4860709ba2d142df8b4b14d60c0c1d181bd102a0004448855f11f20874450838f068a172c352831f053a0e343f145bf969a0ccc279833111f1169e1bf8b43169a112c0de85a7068914e650a8a1b16b10a067498ea90a5e3a3c45b88671dce14e422e8f6b05023b344b28973087e22ba20aca73082915ae1d188708aa7230c4a0449390de145428684931691112e5a48607089514ae45386ce897b1bd43c5444b8a1a14544ec82110b6621bc36683030895124e4ec860704221b342d9844b8dea1d54225437f969a073c4bd4305969a24744bd875a83db2d1424a830506fe07b402d821190de0842225c86f12a90fb616c8b4487bb26e42d287cf0b1e0fb2146c0b3169108e60598b48846b0314061855c844b020c5a08847101e1794372847283f319c4380817e83771fec2df4063871a089202ec515024607e40dd402596860484012862103fa017403140b381662d0c47f8239046225ea112c8470cd5086e06289790f59065e0cb8b3e81672d1406080b7046a089431e80b313b2112c02d821b0ca625f210dc7ad000226b2059c4bd130608e447f886b046a089431e895901661d342a987ad0432016c39e86fb12f902ce4c18231047223fc49b84bd12b2030c67281930a3202b400586f119a206d427d8db90a3e26446df8dcd0c7e18f42b5884d1012096443588e7046a089473987130d0e0f745a58a6b1ce6260c118823911fe24dc146886b1322181c26788e70c7a0244416889708d214ac0598b4b112e053424984ab0fde) (q (ReplayFast.packedGroup 6 0x25c29441d583aa2d321e4c53b079110c641d8b42872f21543d0431d872e2cf20f6c86d08a5020e041808503d9040e1eb810284c710541314011882a0c72006c00d0021106631e8b44882b088420c43a5882a2cf2138c27116990d2e539858c864b12843d24271968a0d0a0dac1b5117902d634f865102fd01ce0398b4d04e22d342a38b43016e2d345a280b50e7d0bce2c9868e816b18c458f8b4910d6135c179873b0fe102c61f784fa80e72d342a38073169a2d1459e8729064a2d0c28680b1016a073c41688c310e102d65a6896b168902c61998b1f0e7e02d405884fb07490c965a68b45167a02dc255873e80e701cc2a18b4c80e701cc1f48b4c822313b41c04073969a01cc13880730e0201cc5a6834b167a29ec3738845118a0ff407487290996029c08886d9092e1b9c46284310e421d420e9c77f064901ce0398543169901ce5a18b49168a192c435860705b215342eb8b4d0e5a276431d893300e6123c59e88cb0bf2074a325c2d901562d32039c8450e52210405b80728a9b153458f8b450baf25ac5a643cb96861ed440342798a1209e41e5418b8f061c440c583d08b8306740cd812304d61b3219fcb3d0b4617020fcc5d70951074e3da8b4d0666151c4238753109e0bcc247873b000227ac10e81790a2607e2037c33f056207343de4069968636fc22c864a807b2d0c286812103a607f403780250aba00f40344701969a0ccc3ad44d38bca134a103c5150865024e3c18711040e20f2031c6230126018a18bc9eb062d184e38086128c9f151c3274047839a011a3cec5cb0931122e6eb848b1ba9025604a80970fe5036e00b801901b5028e051879c883f39cc43c841f0c2520060d38800907b3dfc7c087830dba2874328483b903a246a2ecc7c71f82176237dc6b70df520d64228a7b1229178e3aa85e290671d5416548318d6a158a416c3f3068916b6571889b0b2626c448785850b5a1a3a413c7eb0272043a40fc6510d3d20665a58b3d0e5229b437388b51095202e25487fd10161dfa1e9c5e507a5204e48788e888ff11fc257464f87b2193a404c05b02461dd40ce45e38bc605ea3e6c02900e117862f08bfd0f990ece4dc83b28d1735cc3454063812a018a403c60b05b51f3605187cc8bc3028c44e43ff8b960ffa244c48908b224b2244c8ad0bc10bce3df8739123101865a584f309120a841d383650fba0b1c03082830ca6010417948018f16064426c442985b210a2327c33309e6193a1ffc3ff02fd1fee45b86128baf09ec1c785d68fe326e43f7c8c30b5d1fb65a684f311d91f8e53583a314ad1e9621d89508bc337046e487a50bc10f2628483c9128d1f7615084f300bd1f4e37d83b900fe1e4a31ec9170c791c1e73d87068f7705e40bf41b39dde3bc40c4837306d606ca160cb3d0dce0b02285c8950a151c1e30687068f4b36a4455449f967a1b9c24f47a18dce256a1b2c2a109e60d923c9c2a109e60d723c7c2391bd511ae3238d69167e339466886f1081e11aa369c333074e242a362c6c51ebd18f648386d30c79085e2d182168f1714242818b568f0f3a1c44a406b8352013c035477b81ae36ac43d475b89e621623abc99316811d4641e8b4a8e9b151c36a40e58cca0394162473d83b2056a33ec1550cf91cc6135886b047510e621c8bc508791cb64ec863b10d601b238cc60f04791c4e53d8b0b15be26dc42b4513871e1fe224cc4cf058a144c26a446b99ca126423547119efe28747c040db81b62d12297c7010a5d0fb611083ed1aad191e6b486468e0f18f4380ce871d1d1bee00881748d7f0b6424d84508c5b0c04442446b915a1afc20c43df8a8a0f7c23541df82161b9c5a584f303bd127e59e8a7b093d088611088bd0e6218b41a446d5818209b411d40719b522d043ef855f08b23704455406980e201a421c46cb871e0eb21cbc5a3072d1b163c389651df11a6667286f1081d1a2e45e86c903251a1e45586c908851a0e3b2860f079919b6151874e827727644994137826e04ec47b466b969a15141bf446190aa1182334cb410be22b8c34d4653904e018438c464b9b9224b20c9c193117a1cc431689088c8f14fc6b9873107da355c4844465967a355423289208c7f16741d1428b883222b46ab8465051635521eec51d07b9156e00584230a3e1c242ad45018f6e14020dac53f036918f675588628c273aac433452f9d5614ba1bec7bb06f918363dd8e948bd31c4c1be45e19bc220222afcde1113d08361068db8815b02b46db4423815a36e2005c0ad00150c7618e842288870c742214419863a36d2110c2210831146611085188327064c20c45298126157a0bcc17902f501be0378b42891f1ed44c44025804a2cfa229c7bf0a510e961d28b4c84af151c247421384ae084a13ac275168511262298b48844b0b64224408b81160892165c995169100461658010876f0234309404d876e013207dca71161626f407d4089811219a22ddc7b90b75122e047848a8b5f27643aa89aa8b4f20543bc455f8c961b843a843dd8a3e0f72205c24d0815156e45f880687bb0f74403453f8326146227ec3e90a7d035e5a18dbf08b2035a255cb1f09f90db60f086af06250c061b684aa81cf2cf4073830101aa05fa265c4cb1679144e59f826b02461f72255c9250d890d0e2a3896a860b23dc47a82a30d9508a6289822884eb) (ReplayFast.packedGroup 6 0x1d41224077967a29cc5a481cf1686181c0e3863910de15cc06f85ab0dee20cc08940758eca026a001c0351696073c5a184f316921e7c2eb8b45167a29cc1a188c30c0e071c4ec84a100ea0d0c01a8b4b039e2d0c2798b490f3e0b2c5a285c10c0e071c250826d032e048c26a83ab0b96000c1af407580ea09ac2bd80030b4617441af8b73060901d61a180351696073c5a184f316921e7c1658b450b82181c0e384a1032e048c26a85cb00060eac1af4035866602dc2e08073039e2d0c03a824d0fb202a401a85d7168a2d24303834313b21494151862507661a7c32a832680eb00d41f78b45055600042e08a6b1692073c5a18607038e0d0c4ec84a1167a1b9c03a8927065e01dc02d804f00b200ac04289ed095a048c21e807d05ae1d14151827b0ffe168c49a82530fb101f60008b49124e0cbc46189a30ad501de0e78b430bae2cf42e08a6b006a2d141a18b4900ea071c0008927065e0fbc46186070942149419889a3134a265c1518295078e02ec3f78427095a140413d8771053a05342e540759d8a01cc0e78b4308b236a46df85171bd6175c739822b1aaa1c5c05680d7117e17a41a8834303ae2d140ec85c1167a1c4c5a4803507de0aac03e85770c0e071c2508ed90b8e0d3c19883ab0d620a4c6728f5507860efc0c982871cf61c1c28f80d1048a094430a832907a206343c08077009e3a1c74788b71d9a3b8c290823701963e4c228807505ce10f428a84b5022e10cc0db817d10ca21cc4b7890081973dac2aa8d55167a3b645a4810f09f614140c78885066a13dc20888ab1f1624244148d6b04fa1c7c31985db08d101de5a280730b8e1ac41e185c1006a0fbc155807d077e034412286150942032c228807705fd032e03985c101a209143b280cd006a2d141a188c3039e071c5a489d9019607441d140d1806a0fbc1ff40cb8a4a0a8c1988b3d0dce0fbc5358b491686181c250890304f6032c159813309aa037c00f833f0b95033601a8b3d07de170453580730e56167412983ff047d00d65a2821d027e00d2065c123032e1ddc1fc40b59132062411340358686075c5a281d90b82175c59e8713043a01540c08a6b11862d240e78b430c0e071c4ec84a10b8e0d3c3e18045006a249c49189a3134a265c3aa83a3065e2984144813505720edc0b0834d0ee2172c0bf84cf0d3e2bb457b8650806b073c5a185d7168a07640eb834f0b8e1ac41df83c3043a1f0c02285c1003a0eac1a18b3d0e2629ac5a488c3038e12841af841907e612ec01a826b07122bb457b80b5054603341ae40b591862d245a1860713b20c9c47b827b133a01242e88163020e02d201ac4bb07e601141d5834300e62d142e085d7167a1c4c373821d00aa29ac46181cf168612845a488d703721d9406582a305c612940fc830506c20c9c0b7819b05a603440ac8023133600d40db8171037d06e60228b3d0dce01cc46b876501960b8c252835d033613b40dc861488332d1425080730b8208742e386b1077e0f0c3e18045167a1b9c02a857714d60ffc46b876504a20b8c252819b0372147430a43ff839e2d0c2eb8b4503b2075c1a78343167a29ac5a488c30c0e071c4ec826b07120acc59e86e710aa0ecc06a86710b1a0ffa1c4c26b16922d0c30389d9089215ec3ac81050b56174420c435f96920f642798695089206dc157808107120d7a2ebc1d703b22d1437d41f789e61a540db85fd127a24e449f81f70af917060ec870b02a6075c5a285c70562170409e8157167a1b9c53686ea8b832d2c3304343968a0d0a2dccb3d0f4618fc3b3407d8a06136403e82e68a9f3dcc2a783ce8a3b1e2c2dc4419933a100a10ac23704290f3e1e7851c84b73dac76c84190c121f1c13b8ecd1dc6096a2c6c6910bea12922bdc94b0f5503a6074895e8a9b053c0eb874a8a773b34098446f89e60a143fc43fb9dc60fea12dc1310f123d5412d82f70a990fee3c482fa842b3b8c282810e82633b645a48f6b1dc614843e388290ab2132c29d410f9ed6244c414855909f6063c19a84111f163e347bf8f81087e3dcc22a8f5f12ca0802069cb3d169629b43738765042a094c05385130b3a1af40698891112e22042e583fa81a72d2c53686e70f4611bc1f989ed13d60e8c069896d0eaa1814098810e8acb29cc2ee454d8aaa1532265cf6b1f163e347bf8f81087e3dcc22a86c485f73d5c17d442f967a132c53b842e84e312840d2407384e22cf40398b4b168a0c765a6813f0a8e16fa006c00d050a1f4a140c643063906ce3648280835f06cc00181ae8a7713ec29d451d866a063a16bc2d70ced0dde0c986c903690dd63838e7b0a3e3a3c22e855509f6063c19a84111f1620a43e386090a3a3bc4771898f0af50d7e21e811706bd09c65a68073169609c4255864f16850bee7af8376810302041ba82fa86bf05f41b7835e8aaf14c4304845d0bb1153627d8f8b0a7714ec0c744cb967a159437087a7099514ee208833486ef3d5c5a585290c92104419a818f06ee0bdc29b43739f163d7c294431d863a05fa0d7ceef1de214f41b9836b035d080677c82008a1f143c7c445378e86155a294c7431ef114867748efe8a3f3b9c29b451d9dce3bfa005c00b0a41145e28e85208a23002c28f44fb9f8214421e7cfc10a2d0cd67e0833483f30f3c0fc449790622d2a229c6250fe1007e00f85c0812f))))) (q (q (q (ReplayFast.packedGroup 6 0x6b41998f931d8a1ca439987390e76355c0f18d6b069236cc01488ab00d2238c2f48e7b0e0e0d440d981d319ca1bc4229840d0a8e3c1443c8ecd03721f1c13b81ed8ff213cc7aa813083a7050c39987390e7612841e480590666114c2a3826d090a1fe41bd81d1874206420dfca6b0e1a07b40ae87c10b4d06ee283885e837323bc29041b39db2147a064c0c9167d06a603789670aad01be739870700de155a0cec9c713d627b40bd88150f9103260d4804f0339024604780910bc203220d8c2d9085606861c0842883271bc46728cd11b660ddc235418593b216020b8c3170e1d05be1fa83f708ce1eb4170413f806205ea016c5a9005900be6688ce5020e1a1a00cc3c1027d005e00b8019005d05b65a1812104ca14344784163818a1eb4158829082c30b642a5836682b304f41638055018a196a082c6250f2d01ae7398e87168a3bbc77886ed06de263c0824041808201aa028c16d00a1054e0568510829f03041e28366827f0e841cf412d9ed6155a094c0c10da5045e38f88530f1a0e92077ccd101dd03466688ce501a1041e6688698820b06c446e862c81ff24a429783210da1036e3c484cb1ebe00d47b980b50a1e036c28540f78c26155a077cce50de20af2074c9070aad034e46a820081a31bc411940cd9ed61562065c0c3018a1aca054c2cf0761029e28c83ec8007000c5a640a38786150411440098b92002204dcb3d10aa0e9204cca73102a0ed2042c26b126501f63f9888480db2764036400790ca001a03dc53509e20eb203bc1b3044101ce2fd881e80973e4c208404589e60f9a001c547000500ae48f88a4801b048c21c4003968a01cc001800d00562d0c13280b10a9a1d2c43081fd0c421c2c1c28b3d0306012c2718493008a000c0398b4500562d0c058826503fa1d2c385804b0a1a2042022cb4b15c6183c5368045056a0fcc4af85ef10561a0a022c07b169500ae039800300ee1d2c136826b001a0d0c1ed8b490c0e276405b88c909c62cf4015800307b224dc0398003016e138c128807711922cf43a5825f04de09b4132826b1692181c1a1800d121e27645a284a103421f840db8123055e25fc21c8447088a07bc07785d3077e1bf41ea832d118629cc4d885bd0c22011404c888280572d2c57186e714da00ac03dc9eb0a3501de00683430006055c09e814f1732054c59e807b02a6053c00183d9054a000c0a7815307b201dc158896c80f72d2c5368b3d16961b9c5a4890f00e602dc15884e309261f9c3e281bb07e625b40db82cb03a501de0a78153056201cc00180b709c6092c1288b99027a2cf4249800d1692181c1a189d90fc20abc48782cb036e17f40ab83db168a12844618a73050201dc1a582ad04fe1b8443487b7094616740bd82bb01fe04a436685cf10e62c2c217407787b20ebc163839f07860efc2e984410a061e2c18d847e80df3bbc3768374806b101c1e7402b967a0cbc5a58a6d0dce1d94129809911020e8c074400d800601cc05b833309c61d941268b3d005601cc00180b709c6093459e876506662d241a189d90c0e00344938923134a1fe41c784f316961af401a800300e602dc27183330ff20e3c1268b3d09e62d2c35e876502ae197436340358daa1cc419783790d8e24444af402b9686099428687f50c9e18845a58a6d0a26183c41686c7014e04e4381865d0799003603980b7000600d439886d50e960bac5a4860709c6093459e876506660d0c4ec88c314e601bc0398003016e138c1268b3d168a00d4539874b04de1cc436a82eb1692181c12582510eca0ccc1a189d909420b1c35883bf001a06141f8811d096e24dc08581a108921634157857b086e10f43dc84010f16174c227807b169612a440489eb0055003635b8073016e138c1268b3d14e61d9419986fb001a060c5a585130b7223ac448832f04a501be03783d9105d01be5a587190a2616340378389104e0fcc49b406f8f721edc2dc8891065e05ec2ce825280570cbc0154035969201cc00180b709c60934199834313b2055c0a7815301a611ba001cb4503ae00d403b8073006a093405483430bae000c4d88b49121e2d140ec85c11186073c5a18607038e276405b813f0c3a1f6427a855d0a4a0a8c037857b0d2a0d6203bc13f056101be2e885f50146029425c404584d62d245a186070fc217f42bd81050ba2100a01ac3430bae000c03981cf16860f6c5a48b450b82181c59e803500ee0f64263843b03ae2cf453989b11186073c5a181c7094202dc2e382b1070601bc00e818100aa01144a885bd11e6061c168888f04fe05ec3b286f30fb20c3203bc343038e073c5a185d71186000c59e8a7316920f6c01a83d913622d2448789d903ed00d653989b111862d2c2d6889b084d000e001803516962d1418e407581be1bdc3aa4003866601cc0ec8b4503ae01d416f85d70b822cf45398035169613cc1ec834311862d240e78b430c0e071c250879f05ae01dc1c2821d030201543e18003003e011449389230eaa0cbc36d809b094e1d943d888d70f56172c09b812d097d0016096800480eb0ccc0e78b43006a2d2c2798b4506862d243cf807700ea0154198821c80eb00d45a58073039e2d0c2798b490f3e2d142e08b3d14e6181c1a18003124e248c197807504d61b344918927118616fc4d189a5132e06042ef80f70fdd01d605b85c70b7e) (ReplayFast.packedGroup 6 0x5be38f816882832cf40e881f8822b13b40d8410d967a0cbc0fc400982aa0b64199854307d21b04238847b0f1613a4276800916ad03e62308b3c812300b45a1816f169200b45a08091168605241a08b4b06060b64199854302ba114c21587f907d21b0427884db08e21e2c0f5873309ad02460168341169629ac5a48b430666150c5a08b3f01f206fc6ab88550dce02444dc88c30c4a1ba406a81d1071a0e5c08a851309510246016814105b20ccc2a1842b0122186c08641bf9d8a39cc5a08b4308b2334428c8dbf00162cfc6b5807708461dec29381ad069222b403485e906a200b40a083411db22d247aa85430de206fc46189d90ea618944b48805124607746f585f70c361e542778ce51cf61c1c43c81b31d9a06e47718237019106fe5a18b3f005a05045a482d90666150c21580910c3604320b7c34116962d0459e86e703f20ccc2a18a4b03a205bc236838f032a06fc34d411185b20ccc2a187f907d2044436041eb80720192064cb3f093605041a08f5516960b6419985431ed60fa40868da909b61c6c470827d0a0a20a410080cd1ebe3dcc7c680351f0e3dfc44c842d019107760f584d6821b1fe41f484fd09e2136c238878a81230ccc5a0802d0a860b6442880f906822d2c53588470c461ed426b806310d608e452983b30122144c33c868e81f3126c0a08341169629ac16c83330a860fcc4f589ed1492292c4d7882d08da10a41f0861b0a12140c278838103620efc4dc84530b36077447a832d0b6900b60168b4881d32cf42d28855093e00c419740bf8bca0bb204ac8150bca19ea01ec17f0bd60b92016c547066600b45a584f30ff100b604a8b41005a07e401e8deb1d8a39cc6688519104a33940748b41005a07e404a803d0a8e04f405f80c3018a078a074cb3f014e11ac21184350a22149c45f85e906a2151c1998f931d8a39cc161897b0a1a1fe47aa83f307de0fc4092807b09da154c11287ad12ba3dac7438f050b8a10ac2c883c31db220841a3825d06520f4477780e8812b00b401e82211d8a00f46f58e731b7e334428c8b4116861164005822b005a03e467281f9027a1bc41bb84230ef622fc2f483510a8e0ccc18b8f930ff2144c0f784f31b5235ac7aa8193060605740de886f0f2a0f8444084530bca3a1c01c8e7b0e0e13747828e8f0fee06cc086845d012a22dc0fe41ef866600f42a387f909e213b409e861b005a07dc11d826f06522d047628deb1ce636fc668851916861164005822b1b5202b406b88bf0bd20d4403b8db30f2a1c1c0d984f31eaa39ec07c81070de2339434384f710f23b340dc823703dd08867628deb1ce636fc668851916822d0c22c800b0456029c211877b117e17a41a88547167e0c0c1998f930ff213cc27884ed1b523d546d987951cf61c1c0d982211d8a37ac7398dbf19a214645a18459001608ac05384230ef622fc2f483511b5236cc3ca8707036639ec59f81f91f260304166859104e609841948e871d1e22dc76681b9046e04c4782875302ba1f8a110c0ef02ba13dc22988791e0a3b3422e81ec83fb3b340f641f9919a2cf20fbc547027a186c7628deb1ce636fc668851916822d0c22c800b045636a405680d7117e17a41a880771b661e5438381b306661fe42798f551cf603e408386f119ca1a1c27b88791d9a06e411b84ed09e2030c062855d09b6142419481ef9db23b8c7c98e73021e1414743888481f3151c136874d018204f414d849e805b00f45a080f9167e00b401e854706663b146f58e7319a2146407c80a708461444115877b117e17a41a88b41168611646df8b3f0e6a1cbc39b8f930ff2144c2798da91eaa36cc3ca8e7b0e0e06cc0f78547066629ac06082cd04761fdc092877912da060c3a987b90bca18143eb87cb107211ca0f7c0ef08a613dc782887908ba3b340f6402d8e3e2cf43978737104a151c4bd83f307de0fc409282250f5a23044ae881505c20c8c11e83e10656060c2f286030cce0bd401681e281f300f407c85470fea030c06281e38aba25ea0e8c5a50cf600c40dfc5e5065d03e65a0803d0a8e055c3a681e31ad60ccc5a187f90a2613cc0f78ec5007a37ac7398dbf19a214645a08b4308b2002c11586f102ae1d34672837708461dec45f85e906a2151c6d48db30f2a1c1c0d983330ff213cc7aa8e7b005e13dc43c8ecd037208dc0d68f9301f20ccc2a387f909e63d546d48b4308b236fc76287411aae0344283817081f306fc07c8e731db204c47718f05021e114c282872b03a107be59e808910aa1a6c2d2872b0bca139c3b341e39686181c3b687690ed60bd406f8039065624dc4ae812483a72d0c3038a6b0ade1a344b886450ac628542668a1b022a2bdc344800716b107466ab80d0837f06e419985470ff213cc7aa85131d8a19c407987f31f2639cc76c8ee30f0e043a0b8c8d5021d00f65a48333168205c41998b41007a2cf41608b4b037e1ca426b41bf85862d0a0b8cb3f02e22d0c0df82c3169505c639981710a8e2d2c1ec882e807b00f45a584f30666151c3fc403d83a62d0401e81d30e661ce439d845303c500f628684a101620ccc26b81bf04ca04f433983150436028c0e8803c82e3211c47e830302e1078e28684a1066609942a38239062a086c05181d10b89074e5a08b4309ae39cc66885191b52054c5a080ad01ae149c5a184591b7e)) (q (ReplayFast.packedGroup 6 0x31e0078549018e0f6441740c7800e2d041998b43167a003c2a48b4b03f21b9c52287f90a26065434d85e5021901be1d4824f090d001e0078549000e2d2c1ec882e800f031c7438f931bd6003c2a48b411ce6334428c81f714d63d5419987f90a2636a427884ed015a054c115806f1372268c4d389a11352165c5a48ed9000e25ec41283f307e20fbc0c9810b0f5a10d47628591117e09ac132826904ba17a44108105030a0ca41a88dc10c8a241c6e480ef091606cc2af84f70d9e221476681ee800f2d0453589b9001e269c4d4859716222c2c4d089a31bd639cc66885190a9236a40a9822b015a0ccc3fc84ed09e2144c0fb8f551f262d0c6df80d708b221bc1818753117e00b42f488211ed600e4762859106a20414136827304c235a405383291b66241c3ca81b31cf63a3c45b8ecd03723b8c11b810f0a0a221427b800710aa1fdc6ab8143069222ac0ae8d7f1b020e8c0bc86ef101a1d842b44007828a155427d818f066a10447c5882904fa3bbc778871b08d226344c28b5710361a8c0c683910d12001a082c7531372041404183a2828b062c36e86b90ad90416535868102ba033c32280b98d4a06f2037cdeb1ce6334428c800f0a922d146d48153045602b419987f909da13c40fb8f551d0e3e4c782806f014e36cc43d88bf0bd2208476c8105028e02e441281e3018616442e2826904ba0e841ab834706aa0ca41e88ec51dde1e6c49489070a6218240fa81e508ba1f1c6e08dd50a6e372407784fb0fbe13dc0c786cf110a0cd476681c8817304140a2800f0a922d045a28da900de0ccc3fc81f71eaa031c7c981bf018212143e5859106aa038405c41bf968a37ac7398cd10a32054c11580ad014e21ec45f85e91d0e20846d9879501fe39ec5a184591b7e3c1407784f700721b3c20f85c503660d5c0df41c9882206ec1b941bf88ba3b1429d41059db239cc7438deb19a214640078549168a36a4056806f014e21ec45f882102a608ac2f48db31ad23c1419987f909da13c40fb8f55018e3e4c0e4897b104a187c1f883ef020e1eb42c885c504d20e841ab8347065206fc1e88ec51dde24a448385310c1211743e3853709f6063c19a84111f1614a47af87891dc63b3445b8e8f1cf604143e641c99db239cc7438deb19a21464007854916822d146d480ad00de029c43d88bf1042054c11585e91b663c1419987f909da13c40638f930f2a39ec07f8e8f03920304242839b0b220d5c1a382731d8a3bbc1948531116e096a0e4cb451bd639cc6688519001e15245a08da902a608ac05680a710f622fc2f48e87104236cc3ca80ff1cf62d0c22c8dbf1db22d2478283330ff213b4278851303ee3d545358f9301de13dc7b58039083e171403281a907420f4411083c312b904166bf81c91b0101be7828deb1ce6334428c800f0a922d045a28da902a608ac05683330ff213c40fb8f55018e3a1c7c9813d0c361d34112819301ae01a43ca85e9104203fc5a48ed91ed600e42c885c504de0e841ab83d11d8a01ba063c00f0a9204145a08b3f027a1d340638625001e268c7398e871bd6080466885191ad601dc2118435117e2084288822b0bd21bc42a4861b168a3e4c0fb8f55066608943fc8da9168636fc3ca84f109da1164067802f1cf603fc27b86cf083e06cc5a48ed9014a3b1476681b91dc608dc0e9882d021e1424443850483a72d0400780c713462d146f58e7319a2146459f8d6b00ee108c288822b040210d445f85e91d0e20842a4813d044a1e5407f8e7b168611643a68da90de236fc01784f7083e06cc0fb8f550d9e189406789b9134e2c2c4b48a6b0666144c5a480a51d8a3b340dc82371db23b8c3fc84ed09e2186c7c980f5018a030c2ae83450a120ca44428505021d04165a583d9105d03d65a1800f0a922d043fb87310ade074c40d868e818f080459f8d6b027a003c2a4861b035a089c7828e731d0e37ac668851900ee108c21a88bf1042144411585e90e9a1bc40838b451f26003c2a48b4103ee29ac7aa83330ff2144c6d484f109da00a40388e7b01fe2d241128b431b7e116401784f70d9e107c11081b301ea11741148357018e0412114cec51d9a04c2113cb4b07b220ba112c97b046a0baa110ce731cf63d547438f930d9e107c0d9845d044220b40988509110e3b3a110cb491eaa3e4c0858ec51d9a04c2085c9c711361f442c2888b1146117c2cd814d021508565a185ff103a0b12105c38d0991003e0078b4484032cfc66885191ad601dc6d48db283fb36a401441f787b2151c41741ef837208520cec50701b5042e44d8ae30dbe1b94105817e820b16ec052402d938e2d2c571889b14d6161c0ce85ed05e5003e5a4802d020a003c0168547066625ec1f787f907e21eb41ab85c4801f151c0078b4b07b220ba007cb43001e00b45a0862516921d4c052833309e6151c3fc40a591362b8c4e385f114d602940ce831f0b261b7c1568815129e1f442cd828e801f00b42a3800f021608e401c410b866617141ab87f8801f003c313802d0a8e0ccc2e283570ff1003e5a48b4116862cfc01685470b76067419987f909e60d5c1ac888b0b8a1494085800f0f59074659e85a501aa1592052c5a1014a13220b4cb3d065e05a20dfc205048e2d5a048c68d0f3100b6016854301220ccc15b40e5968617ac40e80e4836316842cb8571119d) (q (ReplayFast.packedGroup 6 0x4440ba83330e9e0a8c59f86bf08e211ec0a48b4b14d610ac09c859b118e23cc4e782e1073a087c17c81a703221e2c26f4139969a001c0eb81d905be2d045d281cf16862d24033811102ea0ccc3a782a305562cfc35f847108f605245a5849b14d6053c303842b1e0a3d540e3813f148e26bc5248a39074627b42f38deb08be179409c89cf139a0b841ce81ff043e126417c81910d2904e67628e7319a214640038da902a62d040e780ad01ae149c0c980690bd20d446df8dc91686116407a88e30e0e06cc22e8f6b1cf613dc43c8ecd03721f1c4148559167e06b46b58607174a071c045867b0272355c7c080d11f1606ec7af854e827f001c0eb81d905be2d045d281cf168604440ba83330e9e0a8c1558001167e1afc238847b02922d2c24d8a6b0c0e10ac0e3827b027e2cfc14c869509b2007c0d3878a827f05ec1f085e5027207c44e782e1073a087c40082f882732cfc5a181190932007c40e81a70d6a1e2c1734119967e145434a844109da1ffc2e480f082232cfc35f847108f6126c30383330856052406280550f8605cc17c801f0b9213b434a4067969a001c0e781d703b20b7c5a48b4b00ce04445a08b430ea629ac05ec9b9060604640c08053017a19d409f4119850a05d4000874f023206f2088cb4116861d4c00381c70c0e21bc189858b11860574181838d021f0e8c0bc4067969a0fa45a68b49000e075c0ec82df169629ac5a081cf16861d4c03383a306660604088840480cf001c0e78b430c0e2d043128969167e2e9446181d703b20b7c0a48b4b093629ac3a989b9038e019c00381cf1686181c4ec8b3f11862d2c24d8a6b00aa043c31289b91696001c0eb81d905be001c0e78b43174a2d040e38333018a0acc4018671026a082a087c10f0215019e142817500021d3c03382950546101413d817b029a0a642e586950f56135407881230ffe10f208cc2a3080904463368174821f225c34b845e82172d0c5a08007038e18944b486070f39042623b83d70d8504166688ce50de2110a07acd6b167e1bc401740eb89420aac3f44007800e2d32013cb451efe1b7444c84251172009a071c6570d3901ae3c4806b037503560b78b3c819717c443b402d8c4a25a44dc88c3005901c60da88ad1bd601c43f28d55035a07f2045c5a10d1a00c41f0400f968610c43ba8684800f022c003800f0a9220ba045c3d9000f2d040658007001e152419980e301160352071cb410666032c003800f0a9203541f480e281170fcc1998b4b0dca211c2a485130fd629ac08c86a507fa022c3df880f102a154206acb4b08da0e3c4bd80d481c7001c3118b451f262d040658b4b0dca0fcc4458ec514d6001c0078b13161a2cfc19988470a92144c3f586a50cfe285450d88170f6a203c0ed8b431b82166c07189c30d5a132206ac9811685032e06580d50681039e031897481ab0ccc007854901960adc5a180cb001e291c0038b410a92188c11c80d5071e0ccc3fc40cb819603ac19982c2812b211c4958b3d0112025407340eb8666032c007854901d60fcc15a40eb968a2d0400780070c460ccc2a4851316262c345f9884700c603ac11c83b281c72d040038b4b058206b46688519001e15246d48153015a0ccc2898f55163e3c145898b0d17e639cc6b5819900ee3394083819310f600a429384890bd20d443e68e7b0e0e06cc017845d01ea3b34314841309ee355c6ea8dd7077620d445a80e30ff903d65a5833303d903ae5a58a6b12561a3c0bf8563147604e45098a190dbe0f4c46d40cb8196003c2a483d9105d032e065800f0a920e3c19987f881972d2c0078007107e20dc5a08b430f6a2c4c58688470a92032c1f98a43169202cc49b83330b5603ac1d98b4481972d04003800f107e0ccc5a18549169202cc06540eb94d606c40bf8135112e166c47d84d30745035619985491692032e5898b0d0c0e032c1d98b448197018c5a58a6b108e24ac347817f0ac625741668a1314320cac38a40c994a21f3a063c0bb05e500260ff845e800f001c1a08009000e003c5a08b4b14a207e200dcf551db214c422e8b4b1b5233447b581310aae3b34767801b1d8a08cc3348d568013001c0a4800f0a9200242918249168a0fa41a285090292030419982d90032044201ec6f501bd0026003803d000e003c2a4847516862d045a4800913b218944b48007001e15241f48937018e2cfc437821101be16cc37a86f70eaa03b2063cb451bd639cc5a08b4308b2334428c8dbf001608ac67286f106ee108c06b88bf0bd200245a48753169618940528ec506a2003c5858007148e29441f4854911860524535861b068a14242818ed91eaa25a44dc8333034236a4289871b032603d42988795007239ec3838d6b0c12031c11b88791d9a3b8c0648d570dce00b412a8396818f041c22c86f119ca37ac66884f71b521a1a01ec957168900265a28007001e152401e8007168a0b6400781490a92186c199842b001100f659f82d9066610ac0a483e90ff21b041a284f108e207ac3c5402d8b4a215406a803c8043243c0164007801e15245a0800700422cfc07c8b4b07b220ba010c0c7000e2cf453985a5168221540448b45001e15241998105105e032c40883e502960ecc44985150212060c1f58815125e19ec08d812b0b1e03ac01041059682001c063800f0a922d2c0fc81570449) (ReplayFast.packedGroup 6 0x3a3c0d98d57116e041476684f703722214283827d04ee00c406982fa80630c0c087400d9692001c5a681d703b200d40078333001a2d245a68333000e073c5a1803109e61e7c5a080350c0e171c12b8b3f04f202d2018cb3f006a2d3400381d703b2003c5a48b4b0182001c2e381cf094203ac0184051967e04f42e3805904da03ac1bd8051043900d601a8b41001235546f58007169a073c66885191b5202b406b88bf1ce63b1459f8d6b00ee0a1c3838e7b168611646df80f509ee21e476681b90de233945a48153045617a41a881b31f260ccc2e3800d1e0a1f1c13b8055013e0b840a08ed905f63b8c03540559f262d2c7aa8130801b2cf45398b4110aa169400381cf1686181c0e3800d005a2d2c07e830709e61e7c26a4035967e37ac5a08007169a073c66885191b5202b406b88bf1ce63b146b58077050e1c1c73d8b4308b236fc07a84f710f22d243038153045617a41a880091f260ccc2e380bb000e2d045a681cf03b2075c59f8b490b8e00d4033805d06662d0c279879f13b2230c4dc813d0c0e0f640ea84a10cc2118c284821d008e01543e182710216007c14f8697082e0bbc02f40bb817613cc3cf809f06ce0e541e180b481773b1476681b903663c143e3827716963d5409840b58b8e0ccc59f813d07b212843308463043a105c02a801e813f2d3400381d706621eb2033c3310f5901765a48b4d167e001c0eb81cf0b8e017419984a10cc200c6018821c80bb0cc43d64035968218944b48b49000e2d340e78b430012230c4dc85c706662cfc6f58cd10a3236a405680d7117e39cc7628d6b00ee0a1c3838e7b08b236fc07a84f710f23b340dc86f119ca054c11585e906a206cc0ec8f9316963d5411b84a1006a171c1998b3f027a073c5a181d703b2087c06283870f5a2d2c53589d90c4a1d4c46189b90c0e2cfc250855d0cc60aac15380f108120a8c14a817d061610140c3805b02760e8c17986190d3a21cc13d8adf15b2057a01ac031043a157433182a30afe355c470850702e100c65358b410c4a25a45a18753118626e400381c70302015433a8327099200c409a88f502f6042c1c685cb15ee2bb433886f315be27f40b284b2801f07340a74009968200240448b4d1692003c5a584f3167a001c0e78b430c0e00d45a08089167a21543a98625005a05a4064808708a500d6199879f066229cc2d2800703ae076416f8ba5168205d43d6818102c20b8417e832b0bca24bc0bd812b0069013e19c8660806b046c246400f967a29ec5a081f910aa169400381d703b20b7c0e78b43174a071c5298a4114a205042f389cd13860b8431387ad000204342f2866f0346115c3058595071900364dc875301d100265a6800703ae076416f8ba502122d247398cd10a322d340038da902a62d040e780ad01ae149c5a1845903ae076416f8dbf174a3b140e38b4b1eaa019c782814f0326181c0348dc90bd20d44004886f1d0e3dac2c58a6b0606003400381cf16822e940eb81d905be0fa4361847108f605245a58a6b066610ac5a1800f135e00e42db81610f160f0c08a84de801f001c5d281d703b20b7c0a18b411696001c0e78b4306062e940eb81d905be053c24a83e9038e21bc2c586070666022c01a80010e9e0aac1f082a3001e09ec35a8439040e0b9a01acb4b05be2d040ba87ad10060584018832b027d003607788e31cf61c1c0d9845d001a27ac4d78a4b14720f846f58039013e13dc0b0846910f23b6445c86091d9a1b743e38ee301b500360038ba503ae076416f8143000e2e940eb81d905be053c0ae8b411696073c5a18303092a0fa40e3886f0b160ccc045803500021d3c15581bd07c20a8c067827b001a14544b082b308821a0424b400d842a037c35a800c806b2d2c16f8b4102ea1eb40b0832b0cb2016c33a8031027d00265a683e9000e2d340ec81d716822e940e78b4305be2d24033811102ea00047828f551d8a39cc66885191b52054c05680d70a4e053c0c980690bd20d446df8dc908b203d447187070366117473d8b4b167e29ac0d68d6b0666071c7b5874f054604e402d804f0012291c4d78a4b149228e44f685e71bd6117c1f084f70ace21e40bd8ecd0bca06e43e388290ab200d44e6882303fe0cac07181a2806b39cc05d857f1132355c7c580d1016a00d2004c13900b62d3400381d703b20b7c5a08ba5039e2d0c5a48067022205d4199874f0546000459f86bf08e211ec5a5849b14d6053c303842b038e09ec00483e10c3201744e689c310460cac10c869d10e6195c35486a70c9a14e40d1817f1426182a02ec007038e2d045a68ba5039e2d245a580670666075c0ec82df029e10ac59f849b029229ac35f847b08e22d0c08881750e9e0024151827b0272013c1558f6b1e0a3d547628e7319a214646d48153015a035c293819300d217a41a88dbf1b92116407a88e30e0e06cc22e8e7b035a35ac303808b0312226408c87ff0aaa10e41738ed90246182426a87c70b9620a40a68e8708be20543788ce5168211647398cd10bca19ec6ab805d081a37ac43c80d11d9a067206dc5551052036a0a1c2e1046200e209fc3e10122225c18c827a816b141c05a400985462cfc5a186070dbe0a6432f84d90d2a2b7c28485030b9225140918433095a13544398a53001104e65a6800703ae076416f8b41174a073c5a18b4900ce)))) (q (q (ReplayFast.packedGroup 6 0x151402c400d801a2d02017c02f01dd01a603d8b4c80532c440344011806a35ac207828b167e00a4364801080d7001c5a6806b02522d12035c547169901a6541847880cf144c16e40638072164202fc9bd14d2124202ec71f14da2154181875311761f543bc862f0b321d1c3b0891480b30fa401640559afe36040e183bc80a71f540c282970f7501460ad81028027030c009404f967e12840d280850811006e59e8855003500d61bb80a6805b0b2423e402b82aa040a010cb3f1ad601c200dc72b0f51003e5a18dbf08b213fa006c5eb0dfd001e0038b4480171bb43c44009967a2cfc0d68d6b0de233946ab8deb19a236a41804007800e2d0400484e11679001e5a68007174a002c5a68b41000e073c5a1800f0dae188c003800b169a2d245a081cf0b8e075c0ec822d0462003442380090be221745a1860706ce013c1958784801f002c311800700162d340068b3f168200242e389c70e4e006c027400d80162d245a08b4b169a002400381cf1686188c08080a48017001c00581cf1699002e5a4800f1686002c5a6800d000e171c5d28b41001217c44e3802b0666181c43785830b62237c1c9400d80122d0400589c70be200b2005c007168200240078b431692003401a8f57169637ac7398dbf19a2146422c800b04562d346d480ad01ae22fc2f481d7174a12c4782844d038e00ac279833303261e7c303886f1d0e1e5410a8f6b0ae6208473d82f70fe6008407f8e8f116e3b647c980f6806b17c40e38ae306061584156870502ba0a3a006cb4900122d045a1800f000e00345a18b4d174a243c0e3860710de27642f9851503a900b6312858280430b7c08440198b4a2154539871f012d003e003800f039e2d32007c00716822d0c00c8b4d001e2d240eb8ba506620ccc0ea87ad0b8a145428486070169006e2e381d70f5a200c10e400f800e2d04004800f168600645a68deb167e334428c8d6b00ee108c3bd88bf050e39cc73d860d0a2208ac2f4852f1b522e9422c8dbf1f2606b42f889c7038e3dac5a4844d09c218946ab8583069222ac27b8879083e14cc00d8f57004203440608051061d008617b8ecf10ea08dc2aa84fb031e0cd42088f8b105209f476c8ee2803717c45718561102500667398b3f19a214646b58077000e2d04004800f16862d341438e7b1bd6108c3bd88bf0c1a11646d48dbf035a2d2c3348d57069222ac27b841f10f2144411585e90a5e2e947c980191e0a2d24226802b19ca1bc400d4019968200245a1800d1691003e0078007039e2d32007cb3f093604f40038b4d03b2075c16f800f000e071c5a0800916862d342a281d903ae0b7c1f48b4b16920ccc0068111043a181c3a28353072a189c38e80a4801f11dc1ef400d91861d4c01040098012001c5d28b4c8013001c5a681cf169a0024006800f1682001c5a186d7005500260068009001e1ccc5a08f931d8a001c0e38e7319a21464031862310da1c3448c8231161a2c4c5a68f050666073c2e38b491db236a41d98b431b7e23641b384dd015a054c0c980e708b237243f982191d0e11a406b8069015e208429385e91252241c29886090f8e09dc0168b4310da1dd43b1877d01be0b6c1e5851503fe29940ea8019098900b607788e31cf63a3c45b8ecd04b60fea00cca131695003e006800f00322d32015c5c7029d00665a080070c4608c42e382e10129003e006800916822cfc5a48b4d066600647828cd10a3235ac03b84230a223e4c7628007038e39cc118822d0446073c0ec81d70b8e08042e28da9168636fc3bd8069001e188c1b3842b1db237241d480f508b2149c2f4832b0786238c1a8886b0c0e1c1c499837b032e06ac0d38191086606bc1e8879f1eaa04b200cc00d16822d245a68007118626e40e78b430ea62c7c0ee808d0ea62c7c31881dd010e16ba006c0091f263b145a08007038e39cc66885191bd62d340e781d903ae36a45a18dbf015a054c22c80d7045622fc2f48351001a00d47628deb1ce6334428c8007169a36a40a9822b1682073c05680d7117e17a41a881d703b200247c98b4900323c1400781930f2a3a1c7b5870700a63b146f58e7319a214640038b4d1b52054c1158b41039e02b406b88bf0bd20d440eb81d90032003c0c987950e0e06cc5a4800d16863a1c73d8e8f10de17342e383331e0a00247c981c7060600e4170808b005611a47aa825b09e622dc3cf802c80a72d2c7ab82f71db206a201acb3d1aaa03e4232885516963d5c143820909e639ec38381b3006a2cf45a0871f01361e4442a85a5022e02245a18007038e26e446180d5017e07443d7862b0bd6039407981270cca05ac1ad80990d762a0c5858b58806b3c14007833308ba041427b88791d9a06e43e38b490f3e0bec10a8e8700fa06ea016c2150fe500665a68b491d8a00247c98deb001a00b401a800716960f6427988c31372076419985c7018201bc1988019043a1dbc029874909d6075423185090f16116c2e987b30902106c1778167065a12ba01acb41000e2d340e78b430ea600340eb81d90b8e00d2015ce731cf63a3c3838f6b1db206a422e8f7f1f0210fc0988455005500d653580bc805b2d0400381cf16861d4c46189b91ce6334428c8da902a608ac05680d7117e17a41a884591b7e064c041886f0c4a27643ca8e870b9a01b40c28e7b0e0e00b404884690fe6) (q (ReplayFast.packedGroup 6 0x2b6445a400b80162d2c5a680090c9e2d0a005c00b1691003620984f71aae22d40e2400b801a2d342a38007001602cc19983a70b8a2d12005cb4d0666151c0048b430a1a073c416864f167e0484132820316821b2c005803f018a15745a28b43167e09940e784a101620aa43858024801b00245a18b4d001a2d2c0e78b4d07b22cfc0048b430a1a001c0b688d107160e0c5a280170649003e56f805e801b2d342a38b4500122d0c0518007058e2cfc132867309422d340e781210a1a080c5a086250c9e20b403b833304360e9c06180690d9613b41cf829b00160efc58f8945167a206442489990add002e14d85910fea2cf40978a6d0dce22d42cf880a80132d340038b45013a00241f482c9001600b459e86b70152239400983331692031419580511682181c10e8b4b03be006c025400b969a00241f4809d168a01ac003862500162d244ec86b70cd6003c0038b45169a2d24005806b013a00241f4802d0019003e5a58b4109e6040c39e801e801b2d0431284f90b662cf4437875310aa0c0c1d186e300a5002e004809d168a001c59f802b1696001c5a28009013a2d341f48b3f00160b240eb86b703b219f43d682f112c5002e0048007013a2d145a683e9167e1dcc0158b4913b2181c59e8b4103be006c199804a801302740038b450642334428c806b0de2339401a8423169a3dac35b8b490012002c0048b49169a02740358625001a020c008800f168100465a58021168100360048b49168a2d3459f800d0022071c0ec81d7000e0afc5a686b70e162d0442a8b4b07b20a8427984a10c4a181c1d3833302c61e7c02389630b52139435480cb06ba1f741b281e90ca60b9422b82e9132e008c0194011801a02745a68b4b07b220ba005cf05058e0ccc76c83b100262d046d4878f0166031422c887b117e0f7401c88f9043a01dc0228d6b00220e3c6df8b4b1eaa00bc3ef869b0cd213dc1be85eb1d8a0264483809108ba002c4528e871151008643789d909e60f641bf801f0b9a0ccc0ea879f00ea254a00fc86f0c0e1fe449b833701be1bd40a8400f8c0e0c4c355862510de25c401480830ea60c0c02e83a300a62c2c29c84bc801b334428c806b0de2339401a8423001e3554044851100122d042558deb117e096400d8b490ea60e8c373885508b229b46b58b3f13b218943038007168a2d3435b809d06423dac16383a70666021c0068da90cd23b640088ec50fbe0df400f81c7039e07640eb821d1b7e1c2c3d6801d0f8603d42d484f7025e129404c832f0e4a241c46581790122250c05288a503723b8c010843f11320e3405086a08043008413b8555012e063c19a809b10523d5427982a10f2613940f484570719007e33486e710aa0ccc006801b0ea60e8c2558a6d13b2189430387f90a26019c27884f309da03ec4af88b50f4612a40f4804b12460a8c08d877f07e20d8c24684c102ae1eb44c6836b15ee1cc40328b57003e1a7a010c62504fa25a40c4401f831a1a22007c06b1ad6041c66886f119ca00d428c8423167e06b403e851100122d1404e8b490c0e2764312813d009e2d042558deb117e096422c8007094201045a6804d0d6e0c847b5833302b2021c0108da911f208740378ed906fa13cc6df8b4b1eaa03d4047866909ee3b1404c8949120e182411b8555012e063c19a809b105209f477188a51d0e22a2004cb490c0e001c5a28b4d0d6e027459e800911ca0b1c199832b077e0f0c1d880131682189c05980c50f5a1dbc01c88f9043a157459f89370942064408e801f010a067a004c06b0c4a2cf45a4809d168a2d34003833300122d040078007013a2d145a68b4116921d4c035860706261aac312886f12e200a404184dd0666276418181bd083a0e8c0188755071a172c01d85cd0dea1b9428987f90ebe16bc58585390966130c351811b15da1232007cb4b07b200ec268806080132d341998b4900d627643128cd10a321bc467280350846355c044822f000e2cf40268607168a1adc04e83210a223dac59f8d6b094206b409e815904c6013c47c821d00822d046d4838f09e61164244821316963d5412c837d007a37ac00480991db201bc6df80870116029404787fb0c1208dc2aa8097031e0cd404d882904fa3b8c03d8e87001d021e1378509078614aa037c97b07e2072a01ecb410ea621ac03787b50e5a1d5c046808713d6232c33887ba801b2d042f5800d038e019a01dc9d905220b1c30383d9007a07640eb821d0ede058c01d8056807b21bc26d896d056a00f44a940a79042241c30482370aaa025c0c78335013620a43e3827d1e0a3b8c58f88a51bd622c204ec5471699023e59f84a100d618947bf8f81087e287c1c6869f0d4209ac439886500b603c40cd8899034e02744de818a80832cfc4b2853d011e03c4020826b0d5e1a7a020c6ed03120a0c02040279efe1084013404b967a21545a580670a2624dc2f585e507461e8c4af811b023e1232005cee30a421f1c41480cd012e063c19a809b00961c8c005864080a7137402940a584260c0473e820e8147127413480a2813f191c29f868a80973e34025409b9f16012a04cce7d0c19025e7c984fa812b24a428f409186a2147a045c9290a61022620a843480fb22b421a407b916e3b3a018c41d006101de0f18b4c808b01145a6407188de2d32037c48f1691017e585805e80b3) (ReplayFast.packedGroup 5 0x93412086f911920f8c5a1800b069e03840fd401980062cfc5a68b4503ae07641a78607016e0ccc2e386b106561cfc00781490032020c000875303cd00660ba80370c4a015a00ac0b7169a0ccc358832b168a1cfc0078003167e010c02c86b7004e1dbc3c2400d969629ac1d180b880172d341998b4b0a26000c59f800f10de02dc2bc8a6b168a1cfc4618b4900520eac0418021003e0e64013895300da03b41a2882d15da04944bb899b161601cc3224009866602dc6b48b3f039e099c3ed8ce50c8e002400587ed002a0032005c333075602dc1338399049a073c12082690e7e230c2ba857908160dc43ed8ec51bd62d2c7aa8f6b0a1a008c00f80770ff201a44168da9024a0fbc739807909da25dc1ee887b162226a4585800b03c207941948e87117e17546e08dd50a5a208404985c3120e024405386ab0721003e0018b3f167a006405b8b45001e1cfc5a6400f969a230c59e8a73001e00945a48b4500062cfc38f86390056268c4938021048615ac0558b4b0b8e20ba015cb4d06662cf453980251692000c59f802b0c9e0f6427986950596044c10a81c7105d00ae59e8003167e1c7c0fc8b4a804f18d44d48176801f2d340018b3f168a0b640128b49016e0eac39f8257004200945a48b45169a181c0018b3f10de02dc39f8b3d14e6003c013834103aa071c28a829d059624c2013c003167a2cfc38f81f9169500860418927134a248c01081bd169500965a18b4d0c9e000c59e8b3f0e3e07e45a54023839e0ad200fc6b7008609341dc876f00fe07ec1b680d8803701fc0fd80dd01b1005e5a681cf08e9004e53588c315c626c444d80c680232b8c4d8889b1275003e10b8b3c801b2d342c8831103f60cec0f988108017164418881f503f5002604f820c800f002c5a6854300162d3400483e904ea2d3400583e900122d0c5a080070c9e2d2c5a2802d01f1002e5a48b4d00122d0c0058b4b0c9d002e0038b45058e002c5a68333074e00340078547051a0e52007c0390a8e0ec2006cb410c4a25a45a680091686002c0e7850d0a8e20b416a8b4d00122d0c5a0806b0016073c286821b09da0ccc0348547001e2d140518007074e0b1c35b897b07e21eb41cf83bf00aa3b646e08cd10de2339401a8da90b86193c7aa882d0d9618941908e870a32108c3848f6b1bd6018c45f855b04d6099412e8205089606140138d69057a116c18d84830abe003448b88a90ff602545358497095e07040c48609046e155404b818f066a026c414827d1dc6229476286371025003e59e86e70e3e215453684a30f22003c37181cf13b21894286882d12f620341ec8a830ec21d742c483690d12))) (q (ReplayFast.packedGroup 4 0x171c0558001000a2d34004800316862cfc437800b03a90036002800f016e232437c814700e1002e5a4890f0a2a2d0c06f89d90dea18944a94009801e2d34002824d016e073c37c833d0a1a2042002cb4d168a00242e381d903ae00145a1800116962b8c5a480b700062cfc39f834f121e00444d888c3113629ac041886f0c0e17c42e680150afa253a004cb4d001e093405b86f9067a090446483e3000a2d0c0008b4b15c62d245a28003167e0eac39f89b11186226c53588b30ff20d6429287530622006c041800d0015001605b8003167e2d340e7800f049a0dc41338b4b00022d245a2873f0022143400f882d0025000676c8b49169a2d1400780b700062cfc1d583330e7e00245a1800109e61e7c00281d703b2171c1a786b101be048c1ec833100421dbc0ba8449036e007434982af01020c2430b4005969a000427983330ff10006001800f168a2d345a48ed900122d0c05b873f06662cfc5a58303118629ac01181d703b2171c1a786b101060084195886f0c0e173400a8019004e01b427c805b0bf20874000852503ce178c151860102fe1974024813702660012011c003001e2d145a68b491db2002405b873f16860ccc1268b3f0df2090443785130046162c3dc800d01060d3c07081fa80472d34001800f168a2d2476c8009016e) (q (ReplayFast.packedGroup 1 0x2d145a6873f00062cfc36b8b42800b000405b8b45169a1cfc58f8003167e073c286864f1696230c4168017128100065a68b45016e1cfc5a68b45001a) (ReplayFast.packedGroup 0 0x1682001c0008547169900060028001016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400000600000000000a000000000000080086000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400000600000000000a000000000000080086000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400000600000000000a000000000000080086000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 85, 86, 91, 103, 157, 159, 205, 206, 230, 235, 242] 0x408400000600000000000a000000000000080086000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
