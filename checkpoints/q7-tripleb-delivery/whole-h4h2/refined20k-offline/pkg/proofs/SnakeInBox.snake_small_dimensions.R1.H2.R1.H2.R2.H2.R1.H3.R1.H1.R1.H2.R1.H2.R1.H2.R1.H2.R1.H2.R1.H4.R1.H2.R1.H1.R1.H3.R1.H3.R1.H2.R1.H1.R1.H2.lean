import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111d3)) (.fork (leaf 0x10c16f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5d64234)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433863) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac738af)) (.fork (leaf 0x13225c4a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4d897) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16228448889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc738af)) (.fork (leaf 0x111197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc217c2d857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11318f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f85d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10216d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x72064)) (.fork (leaf 0x1822844e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde19c31847) (leaf 0x12681c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb255d2b8)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1111e9)) (.fork (leaf 0x11218f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239c53867)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45d89d)) (.fork (leaf 0xda19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6d05a)) (.fork (leaf 0x14227448821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b839)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432825) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba354668c5)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469853)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x12223c46889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d452895)) (.fork (leaf 0xba16c2681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x73066)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc53837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c871) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba2112c2cf044908ae58789a3159e1ce44ec4225918e2c3204ecb030f1202743c3421d843a2c0a051cb0f13b62f644ef409f8146027c3c24097812e2c0a111c67d0c75087605380a10f09084e1d28b6f074d083e582851d037108365208bdb147d082e7b985611ee9081e4b58b1a840b3e0c07d8f84840722640fe4097812a025c3c241fd959e1d0441941db9256076a0f4cae515ed079e402880301c1076e49480e083b3079c58241d7907a2f1441a408f811e027c07241d58d5a2eb435541d396061e1c5dc878483a312045b78482839f02c407041cd90022b3c41941cb867e2c220e4c0fb0b11071e45d8902838b2b4441941c381d61fe438f8716838303ac38f87670e2d06fe1e483c501c506e60f08b04836726a44d580e0835b257c4b080e4834f247449080e0834b0dec1bc80de83470da41b280de83430dbc1b680de833f3e947da412d825a38020ccc12d1bfd062e0968dfc82fb04b46fd4177825a37e207fc0ff1a2905d607f8d1282e703fc688417181fe343a0b7c0ff1a1904360868d0682db0434682416b821a340a0b4c10d1a01059e0868cfe821f043c6744165821e339a0b1c10f19c905860878ce282bf043c670415d801633620acc1171905055e08b8c8082a7045c63f4149822e31f20a1c06118c104460888c50827f044462741138226310a08dc1131881041e619811b020e309209ec11b184104ee1ba80de82731f2c392878c826f1bf437f8b1a826b2c3446089eb138504ce46089eb11c904c67098e15025f0b94584412d9bea00046fb412b99d61cac67641299082210c422884701ca049e4898917163504960ee8b04824729a45828059161104864d689af01c1046662c8c5b022b1934583410f99ba03ac66f410d99f633f4084c745161d04166758b5519d9040e68b8d190203062c0cb8b030eca2c1207fcd0901de342a07bccc9198e2d3c64e4063996203dc659400b8016330c6588cb301f2002c08581171986018c6398c83192a002c08b80611986018c6628ca9195632746488c81024231c207ccb4b1911018e6598cb118d22cfc635400b8246018c08b8c85021631dc08a8c670222315c07c81010206041408480ff00163ecc7d88be68017002c5fa40ff81fe300a084c10d181904160848c1a820704146154101820230ea07cc10f1891018e08b810b00c204440898c99193632246418c7318ea31a46358c6318a2310c07c81070206308c6128c1f1826018c60840f9986630b461780f90231048e08b810b00c232b46578c9d023e32546418c750243318462c8b3918b5047e64e8b471911046e08d8c0f01ce304208dc103182504663658b00822f31e40768c7a8217018408a8c6480c3045c08c810b020e040c61a8c37185e308c6128c1f1826018460841198226311208bc11118a5045608a8113021e311a08ac11118a9044e61e8003187d044662580e91899043e080810b18710406082810118510416084810518310426086810918150436086810f1f623ebc5f2410f80162fca086c0ff1801042e0808107184d04060828101182d0416084810518110426084810b1f5e3eb45f1410b80162fc2084c0ff17fd041e0808103182904060828101180d041608281071f5a3eac5f0410780162fba082c0ff17f9040e0808c05020604147d48fa717b904160058bea820703fc5fc41018202040c7d58fa917bd040e0058bec82032fec07fcafd17ed002e57c8be8801300245cc800a81fb00245cb800a81f700245ca800a81e700245c9800a81e300245c4800a800f00245b6800a800b0014595800681df0014594800681db0014593800680070014592800680030004591800281d70004590800281d3000458f800281cf000458e800281cb2bfc57d8b1681c72bf457c8b1481c32bec57f8b1281bf2be457e8b1081bb2b7c00540d19502002a067ca7b0015033647180068197238400340c791be001a062c8dd000d030e46d80068183236400340bd91ae001a05cc8d5000d02de4698006816b234400340b39166000a058c8b1000502be4578002815b22b400140ab9156000a054c759000d029e3ab800681471d5400340a18ea6001a04fc751000d02763a7800681331d3400340978e92001a04ac747000d024e38a800281231c44001408f8cea001a046c673000d022e3388006811319b400340878cd6001a042c669000d020e31a8002810318c4001407f8c5a000a03ec629000d01ee313800680f3189400340778c46001a03ac621000d01ce30f800680e31874003406f8c36001a036c619000d01ae30b800680d3179400140678bc2000a032c5dd0005018e2ed800280c31764001405f800e175c0024057800e17540024055800e174c0024053800e1744002404f800e173c002404d800e1734002404b8006172c00040498006172400040478006171c00040458006171400040438006170c000404180061704000403f85d2001201ec2b9000100ee15b800080730acc0004037855e000201ac175000900ce0b580048063059c002402f827e0002016c13d000100ae09d8000805302c4002402780fe0002012c0710009008e0358004804301a4002401f80c6001200ec02f0001006e0028023000d0066002801f000d005e002801d000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x3bf20c5c18b05c63bba0c5c2571df505f60be82e31dd505f612b8ef682e705cc0be81311c3d05f61738e2c82e70b9471d417182e205cc0988e1c82e70b9c715417185ca38e20b5c16b02e204c470d417185ce38a20b5c2e51c6d05a60b4816b026238620b5c2e71c4d05a61728e34825b04b40b482f91bc905a61748df282c306640b082f91bc505861748df08293062c0a482f91bc105261748dee827f05f409f82f91bbd04fe1748dec827b04f40b980bf19e605aa09ec1031a3d046e08d817102d20584678411b8206347208cc14903c2046409f811b027a0baa15dc72d160d06464d087230ff20d820a0c0eb0322056c0a040fd81fa2b8c578429180020b3a146c0e7057507a64f389e905220a32004c00903d10e7e0748222873b29345308a40827304e45814133800a04ca1cdccc90dee331a1ccc6af174a1ad20e8c1d1161909264d58248872f207c5834395903a2c1a003c00711510e4e3e28b0487231e3c581438f800222d2079c0f315050e364e08b0c8713276c587438793c62c3a1c1c9dd161d03ee07d8ae087032764587437f93c22c3a1bdc0fd0b5d0de61fe8b0a86eb03b433d42bd80020af21b7c0030c550db623e8b0c86d703ac0a040f181e210f21b4c48516190d9623f8b0c86c703cc29c41df83be2c120dec1bd160506de0db8b02837706ec581436181d61c5a1aac9c316190d464e28b0c869b1e14581434b8f1a2c0a1a4c78716050d1e4e38b0c868b03f4578434186822c2219bc33716110d0e0048af6867f206c583433d937a2c3219dc6e716010ce6074863a866b1bac58043338dc22c0218fc6e91601075e3718b0082c71b945804153801216da089c84303ad03e6581876314ae1e2a05fc163017e334407b8cc71992334c37b8b01196632dc650811301aa322205fc31f02a632cc65880f902a632c418f80bf0226328c645814903c2046409f811b05d604f460e8b2f183d03e664e8ca101f2044a05fc0bf191109e675a82791d6d0c461dd81bf078e0f0c0fd81ff163106d60da8b0286130c2418880de86632b3c40082b2865b35343e98d4e8657112c06f4329801216542db432794d20c8e5218bcd14750bae1758c3082a7054c65d420b84163de2190c20b1eed0c7e0a98cbc8233046462e41e183c231b218ec7bf16090c665838845103d0c5e5878f5514d63d5a18ace650692399a189cd9f10923682182cb0710861c944114301960e2c6c1798847103d0bfe6cf884b1b410bf63ec821101ca001407142f99bb605746ec42f79b5a367c5b58da085eb2c2c5a283fc83cb079458242f395622ab458d42f19616100420b83fc85df19740e242ed8a3a05fc27a42978ece1dac070415d852e228458041578442087c06f4143885210ac580865d0dc1047e5828741050d045e039807b1201043e3bc877b01c1043607385ea82171dd43b780e0820b2c1c4118bb1103d03fe5838ab50e46206a07ac739108620da031c3c707862c62030ce6506b2399a005c10505da03fc086811119f2043c0ab814300160184085811719b2331c66d811f00c63224664869318b5018e6308c7500c632246648cc718d231ac07a86b91601018e6418c711902325c6548063197d050e0a18c9102ba03dc652415782ba03dc0ab8ca91982002c66d42ed8206348a082cd371a6a0bb469281051a4d0bb60888cf502da05d40b2c1031a4104460b282ed02a63304088815719550bb666b8153197632c46598cd519922d4466341538222329c652811f0227041c6464111820e050c649410782a60bb4177811102260bac08342ef8232317a176c1e118dd0bae58482ed05d62c04617860b18590bb65828c2f00ba30b2175cc2d00b630ba174cde7000e37a2173ce21000a388a172cb091c5e2c2c1878e3085c73b9c1258ee885c33d2c52c8f4c8417082c7ba82a91ee5082e1058b0c85bb3e5407e8f9682b33e740048f9e82af050c64b815903c2042c639414382ae0b7408c814285bb078463842d9960e2ad4394881a83c331a40528c6a83bb331c664870b0e0a0392018cb0503ba00c40f042d781da038a169cab50fde2a92167c2db06120af2164c0cb01c90b064108b06857719fc2f885ea857319f433f80e0856f294452042b58136038a159ca9d179e2a9209dc37102750ac651e8bbd14890abe56689a315390ab64cc899b01c10aae3c48b0285532b0458342a796021b9404382a58de20392151cb0d09fe112423e42a188ba116c06f429f89f2140458c429d9222246c072408796021b9404386e08533156c2238550852b26fc58642918e0e1c2458d428d93da27a44f389eb01ca1c043818b1a85133cbc4f78f30850f1ef4582405b80b62c22142c7e10fce2c6a01fcb051612095428e820f066e077401f803101c509e64b7896901c9078e5ab81e284ef27c44fb8b1a84e7269c4d280e084e3239c481426f86762c22058cd531ad102b605680b1120509b644c8657100a07f2132c8cf04c9027e04f8b0284d31cf44ec4265961e2b340d989dc84c33d7c0798f6084bf3ad41e58eb684bb3cbc79889fd13fe0392052c0a50cbe2c0212cce891d39095e77980f11de9094e7bf825284ab2c2428e833a840b08147c44253840a3e1a127c9e913ce2c6a125c433161109263ae873d038509164ef8b0e845b08b43734243818a032c480423f816a02dc480422d9742)) (q (ReplayFast.packedGroup 6 0x70607082730e7e070203cc06f00f2075a036c33b00da0cca290cb0d01ca110446080cb1215147e56884ae874f045432583a68a331bc42fc847b0a2f2e8c35744898ca2122228ac6f30dea2c6a288c1150c96084a280c501174610f2287cb010dde194419d450d9212242c2ff8a5903690e7e32b839e8a1722042fe81d4887b2c1c421843c8a032c1c4218727058113ce51b8a31153913c65818a5d0e52074a277c6f310fa1ad2276cb030bfa295c14b809c81fb295407e40c1920a0304481413996061d8c09c44a381c2042c39784a289d7294458640bd817a0e02273c5650aa61542272c6fb0df22c6a271cb0b06160bd621082f489c3264455044db959e1152254c4a912150e461a780e282732c0c3e5872502722e7c1c844d78f96039226acf391e3a3c8a269c657021513467918f32899f35341008d4e899b367c4268da089970cb469d81768993157c1bd411b9d2a3aa475f41078cae20ca07bc10701ee046a263cd4d0fba353a262cd4d03e6353a1ebceb507ae3ada251c12109450e4e582873706fe029c1c944ad895a2c12255c16502e9047e582811f0e8212aa261cd771afd130609783be897726b425d44bf9b3e213c6d044bd94ae28f2089c735022512ee45d838e89730c3418380de896f085410b80de896b1c7c07044b39a9a1f546a744b19c06089470244af95462f6c55044ad8e8229a408f84ab80de0e4a250c841094112a65cf8908894f1c9c4f6833c88ab210c22a44a581420b02251c0e10e360d82250c8471635127e7568ec085bf0b7c15e4075869201d41a5449d852e28f207cc0f9175e0aaa24dcf271e6d0f861f080e289330f44171820507aa05941298174892f21140724495908a0dd2249c29316311246186830702ad123e3f2834c891b295c482448b920a2f1c4834489908a20e2230c5f9120a118403d8ba30d65121e460890f120d121614a80a1068d120e2fd890500fa0aaa086c5ef021912060548099107511fe528847d918a240c03b890a88f717e437886b288f32c34528898f08ad11de58086ef0ca60cea23ac4ff05d911c628784f488db25fc2fe846688d71bc404744678c96220435644638e82197456b883288c301ec03b86ae88bf0cfc04682c088b31bbc32286b088af2c342198440845308a4117812488ab1ce441d4453949629120dbcb03036e2d4c0de44518be604320c2c18501bd111607781be8887191c37786b088832c341a3835111821c9c072443f86a2031414a443d8e4e0e5221dc993132a038221cc875086f1da443841fb8ca2211441e8bb7107107d60fa81fb037d10d610a8140886727ac4f680e483c72c140f181b888631da45298a4686571124195442d959e2c3a215c2c5057910960f581ef037d107e0ad836a883b07ac0f780e28837113c20cc55b0aa1105e1548561161910564cf89a101c102ce05980af0701104e12f8ec087bb3c3c790417d9e063b7c0be43cf9d763b2a1e6ce911d550f1e7488ea4878739ac7404131826239521d9ce411ca90ba67208e5a85cb0ba417243b19b4a36e21d7cda51b7d0eb61308d8e85fb35ec6c742f99af636520b7c16f1ad1040e0818d4485d734ac6a242e7820634fa0bbcd2b1a7d05a60b483cf1d4d05a60b483cd1d2505a609f83c71d0504fe09f82f91cd904fe09882e71cad04c6098813f02d205dc70541318262390a09fc2e1027e0f0c6e842e185c20ecc6dd42e185ba0ec46d342dd84c20ebc6c8426184c20eb46be426182de0bac6b5416f82ce05bc6aa41678206059c6a0410382be040c69642238faa082417e40e9925618fc07487fb0cb2088a083c10707b9046e0838cb702360b84667415f820e057c16e8cb88417098410543d984c20f621e8c3d107b110467968f3c881f3cac79e440d9e5a3cea205cf2b1e7510167848f1a88073c2478c43ff9dae06621feceb31d8d0fee7598ec487f33ac476243f79d123a7a1face611ced0fce7318e7887df05cc726412d9b8a04b21f6cdc702590fae6ce8db087cf366c6d843e59b3a36ca1f1cd711b0d002e0058d6087bf002c6af43dd996e057a083c3dd020e323a1eecc8b194505667c6815882eb3e2c0ac416d9f1a3e420b2cf8b1f2102fe05f8d48827b02fc6a3400b817e002c6a54111827a34ba05fc3dd02ca05d40b680bf022233da1eec13d1a650f6e09e8d3082b33e3c0ac42059f020812105cf7104150f667b7820a86433db419043d59ed60c82130cf4904c10f467a38260859f3d1416742e39e860b3a0f0cf4103c10666772819883173b8c0c542579dc2095c1718eec84af095c77c43cf9d1e0f3673f83c79cd20be672982e7826238fa0b9ce1102e505c6707817082d738340b542e59c1205a2098c17705ca0b9c70381311c2d0b9e1738e2485cb0b94719412d9bae04b20b0cdd502c105266e9814885d3373c09f4177878605dc1748dcd05f23772174c2e91bd50f0e6db83b39b460ec66c683af9af20eb66b382eb9aa205be69e8167820634a20afcccd0235040e170810302de059c6778ccb02bd040e0818d1a85c332d416ecc8b193d046660f8118833f307408c4159833e056416e8f9a82b305647d1419f833e0b8416e8f9885c305647d0426184c23d741708f5284c309847b342cf859e3d6c1708f50859f09847b241e183c23d641708f4e83c309847b1419983320b8c778419984ae) (ReplayFast.packedGroup 6 0x105c2ad8aa48c2f211c41b44b19b96175c6e440bf896202fc30a8d42817f02fc6ad46159a9a353c69d8b651a71184e73e85e91cf5184679785ab1e6114ae2958b08867b0cf45e98294871b226430841f1961a0e345e4835082ff2c140bf812483db07c40f68b188c23034c580460f948a2eec51d45db960e2adc44087f90bb518360ab85c306d5182e585835b08420faa304cd2705d62c0c6ab8d59098a34e40bb43eb96160bec1f54601959e1fbc22a849710750a1e582810b050d17de0ae828b107110de57488930d0210da2facae9021e224c3408870840f2594103405d94d2135c3b187c880b7017402d8b008bdf2c3c3a08a69070117b6580865d0bd607a4127898707fd17ae580888f0de60cd2091c123024917a61bb8b0a851b0114146426f8c1209ba1f5c40706f107fe32386ef0d6507de0fb81ff037d0a3614b828c87cb0fac1f28d9f1b42365c5b58d8a8b172c3455a829482772c1c55a845e81171abc04586ac801f003c009813b05b610841da4445953e2f145534405960232c42bd80f68807399448c8e66855301ec038831e826b115c586843305522ec455f8355026a231c0728445075106660cc840482d706642014149829205aa09ec13d1ab512c605f8d5c880b162c20241738b163c5a0b8c171096205cc72745e782e2392a2f2c1711c91062e76a818a8b9f035c2e7452b961e29a42958b048bbb03543418b008baf222458345cd81aa1a34580403f804a00fa2bbc04f0b990ab615685d6871f232c1c745018612037c19584cc89d715dc58641bb8d0206ea1c9c393161d00e64bf85dc801329b40044037807200dc1c283be8977140458342c791ce12ea161c2c3058e0b14275890a833b23a40ce45c1809617022d5c4df0b550d76224835d058a0a42175c3db05d5178e5668aa68bc3295c06045df918a294448141d3960617f452b81d28bbb192c4628abf127d176e38f833e8bb33b4c0c545cd8b9a2c322ebc0e102161cec3f585ca8bab295c2e9c5fd1205174648f8ab70a3f1fbc28f45cf81b2037a2e6c4330e4e0e322e5c72306c10676303819c8b932c3c4f588cd0705171e05e80e48b271fbc2c945c58b8203822e1c44d089e037a20cc4190836113406f45c1808e010c3f581c0833f067c201435785122c3a1a9c35306ae2c622dfc16702de02c42628d3880bb01743058b048b1b3afc12bc58d1d9e095a2deca051e61135e3e784d68b77224c43840a7814e039208eccc9198e04742be8b00879f097458743579cca0d5c733438f887622e41c743539cce39941a98b0886af0d5c584417d879e05f22dccb190a2607c40dc45a7960a06542d3459f8b3e2c2a2dbc839176620da2dac183030e037a2d9ca69021628ea187c30f161116c66c583131b2636a22b5cb030bfa15aa004c8a300110c16583888106090bde6d782f71b16364a2d7c35f0af20a622d6c43306fd08b61168b00899b0b6c1ae842a897f133425f80e4829b05343958b028b57137458780e313fa14e22d4c58b1e29169e28e81248b2f0a9418f459582120daa2c9cad115510ee61dd8b710771130646784c0841f2c3c1c38bb5070500965848b0500a214741378025041d16464008acf155114e600180e489ef233c1c74415956a2aa215dca510a41075e58680e1082a075a0a6c14d05762c3224cc4f708e108464c2835b06f108266a68d4f0412084407142a58dde0a921ffcb0102c62e9c18f405d80ba2c22095c97b13062c6a088c12b1a762c145818d27098a04446a18d56862f0c5c24c419f8a720ffa0bec19f0a7205f20f0c31703c1095e29c825687b704ac1ed42e589620b920b5c4b102d505c6258817087df12c41f7413d825604f208cc12b0221040e08c812b020502fe09580be8263046409584b102610eb6095811907590b76095811905b905a608c84b1025605a209fc119025612c409f8e8085cf046409582e685c304ac08c82e082df04ac08c816e82cf04ac08c816682bf04ac08c815e81ef04ac08c80f684c304ac08c82611b290f8e00583e287a30c5c1e8420b862e082a1ecc31707b10b3e18b82ce85c70c5c1714405833e1012201c19f0805062e29c818a833314e476c81988b1b067c782458b833e3c1a1a2c983068906ee43b8586804306d401081ba8327063c0c980de8b1309d45a6419d8cfe1dd4228419b8336067406f4587912a1dcc43845859246249407044e1959e2acc270458386b606fc1094581959e1d0441d457d99921bdc663457b8d06322208dce8d04be046a2bbc99108660d422bac1950adf0a2c13a456b91020d22296cf2f0a5a3cc22b4c1190256059c058816f065a34ea2b1ce51161239cc73a83151cb2158671e8e448abf39bc73883151c7a0eca2abc3171e52135420883d905c614de10283d504a614da2a9c835178220ca083c8930ffe041a2a3c7f1160d127652b849c8a7b211432888368a6b10841ad83b487bf2944522400b82560f7c29e8d390a7614d4005453d827a002a29dc4c51a49067e77f89b11e0104ae675819f19d633b429d812b160d14ee0a68b02833f2c3415d8cec823304642ff819e8a733b744c28eda8a6f3e4c0ac4535822202fa299c32d1a4d14c658580c88a5f394472c452d941e28340724527959e268c5544525916e232c1c740bd817a0dfa291cb0d0e4e075e45e829481f32c0c3e7876301f1))) (q (q (ReplayFast.packedGroup 6 0x3a6a34dc6971d3104f609e869e817f02fc34f41619b860582330cd590d3518c656c8b0e89471884251428d89fa18c2020c041051915de02a85768437113c10d45cb932a172a261c7eb098516fe31f85be80f71984587407380e601ea163c923058d1a0e087866d147d0b463418f30857b0b4415e470f93ea3cc2386cb010cba2c3c56b850f067601b42198661070e1ce446682a48e1720c441781048e13019c07046a58e7a0642153cb01054a1a9415343179e3a2c3c5868f0b05120c5a058c0b105f115a617181e10ad11c1e2d48f111e4e3c8c79b8f330e0b0b8c12945ef961e2b5c46789a50bdd1c0e4ab89550c511c0656b865d11321d042a9411182221a6a304c6090d351a8673886a089570c4c6d44405960a34ec262813e868b2b8c52a888706890da615282b90d6502ee202815f01763272190c2571e6e3c441718f2304163ccc10284aa84a7082c0f08205064205b4129815886cb2c341b48b5306c91a160bc86848dff07ec22a80e48dfb2e9c07a40ef81de018237dc51509490b5e7978f3104ba137c26e82d68df3294433341bd836e06f40a682948aaf32746938b03160232c42be80d4843705e410d449b89ba0da2208c25702e63c9c2ab84111e223c34144849a8def05cc79345cb8fd6172a376c2a504591bae4ff85aa8dbf349c5818b051a76131436f46e99cb21b82373c35b00c60efa372cdc102c11b8e6ab869a8447088c6a746e19cde1a8236fc17701610bd6585837305ea2c2a187c30f16151b6e74a8ea88db329045df8a448daf29444c782e5177e290236ac0b11b011b4609783808d9f2c04658857d04c11b3605882fc8d970d6c15ac1bf056912ae25581e10d1f0c8412945c79cde1a8474a434f9cca0d3c733455f8abe1a821c9c11f07250eee6c083ba800b00140ee43bb9b1616c46c9868e856b0efc1dd82d5056905266de81488a6f32745808cb10afa0eb224dcf3705c614da1efc2db05790b964c783de85c30b8417243938726171a18bc40b0b52126c18b46c989ba137c07146c78bf22412218cae9132e10c2362ce971d52097c75f45cb8e7e172a361c6c31619086e10d86848d872afc23c42918522037a35fcab70a4d04c6098813f07860c5471e46bd87660f0a35dc8bb09ed1ae66cf88491b4109ce5878acf04e510de40084368d6f200c39d8360813b2c0c2fe8a570139130e3b7873b098515a610583210ad10f4e1eb80e31d6a0f4c75b455f9ca22c247238e590abd0d0e4c483428c8303b420e439f8c820e7a354c5d704e913ae586804f00aa1c9c27546a7961a230c0c646a597520cd2351c0ed01c91a463f78acf095d06d62ff81b4850303a4580427b84f60a0413a468393ea27ec58d4273961e09cc07046138d222c3a2f8c27b050609d22dfc7ed073d15a6102825309550a460d2829087bb2c3c78e8f2307b90f561ea825281ab1a0c06a85be8aaf17c42ab44b18d0603542b443178be20c5a1e1c61307850fde30983f684b3184c12c410381aa040a098c0d50d0604c21d6c0d50d060eb216ec0d50d060b720b4c6130d060354258816885cf035417342e181aa1a0c170416f81aa1a0c0b7416781aa059a07bc0d501ed02c634180b084c31a0c06a826087c71a0c1f1400b8d06002c6b88d88840b17c410242538be2094a350c6131d091a7e3418d6e8d371a0c6b646978c263a1a139c2730e7e0e0234acb0f0e6e27b433044979086125a349c14706d51a4656b85ee82a305441b5413f8d06184c06a8e51027d14de2f883d90a6d1a3e6d58d7705f91a36391858a8c071a0c06a82e7016214ec0b7432793460c9a086c60302191a2e17e83af875e0522344ca51132e28f230dcaa317aa186a21cc8930fd210e2217c42f02a51a1e4cb83de8be32c3c7bd8ad91ef90bde6cc82f6811f191404784a483ef2ba44d18aa483eb07d40fb8062894b1ac45ce86b4822f02a4252407b822e01ec5e6890883031ddc0c08b04896b17c425a408f867e023c1cb4685828e107a341cd630a8e3592340ce651222399a33dc5a91e4d19e60df83a28cef1dcc193418d961a27ac1a34185831a06121d8c3b105c919d60a381d08ce70ef45a083be819b02dc065820e817302e4066820e8ce326141bc457b81aa2c04658857d02cd057e0af80d5991215ec06a8b008cdf179472e466d91ce23a4070466b961a29441a3415f82be03dc2be8cb28cd319744ae466794d2263c520466596160de45a6466391e223cc3564661848a2f2c1bf44639132118a32fc1491b5236f232dc3b516fe0eda321c6431539196608d82568c9b051c1b6414989620522172c4b105c90586258816087db12c41f6412d896204b2098c4b1026104fe258813e8c932c3c56785ee8c872f0c553463b955614522edcb070c96176a1bdc55906f518e644c87410ca2154a31bc73b032118d60f8843f01520392303c05b0c0e0492319cb0f159e1cfc05e463194b213fc06085fd160518be55b891f154118b672f85628c571a0443b88708987266c2e5434b9b5a0bdc18984c2814f35343f28d4e80eb01d4053834a8c532c3c1c08bd30711189e44c8741107d0f767998f3505123c341ee46259e5e3cc44ff861080c339947338061072105360a68b068c47175c0ae82748c431fe43fd80e08c3f399414e8e6685df0574177461d8e7e0d82293c7ef0a4d186e2f48a9c8c33) (ReplayFast.packedGroup 6 0x264455a845684df2abc31d4269866e049401d802d0b9d072e01d8b0903962cd41a0425585be02da062c2a5018906ee57481ba8457268c5874229865611d20e2c2a50741019e581829714ae019a0e0cba30729024e04987088353102420081ec82873adc1eb83e0818b251c4a6831e816f09a458740b58fee2ad455240a9960e2ad425d40a181c219b415c85f301820a94357403f807e2c1a042c051037100964a7802480d302d405b890680cf1c7c2b54065973a241a01fc6450631009601287ef160d009679f8b0f13460094021892912561e6c5e885e9007e2884516806700d201941c3822b16122c2c2d0878f010a10841f54085960219742f5830b0b42021444f80a10ce225ec4c1824b04ee165a050c0c901820a941b486af17462c1a042c2a7028619c4060403f96163cfc58789a30c262c140128043125224ac3cd8bd10bd202840d4803f1616032458789290bd22f44495879b004a02840d487391e7e268c3098b05010a2c2201fc381161228643c785311602197415c85f308a2016c062803f0d821084584830b0b4219c435786b317462c1a01fcb09061616845828195107e02a421087a1007d03160ae828b038902162f98109161616840ca8043061614743c78b0105720434228805b0c0e1cc404280c5019624242108670810b0a940728429010a19c435941a996163cfc2d08b0f1346184c582819500860e0c1c381090e7214ac50c8b0906161e3c2988b01057217cc2288607084219c413780c106d2021414e40a196163cfc20383030cca10845844025961617a479f8b090616009420384210cc900965858b0908422f4458789a3125224ac3cd81db0e7e3cfc1398a19070617a45858b09061616843c787a1084e03ac2ee85cf161e09cc4d18b090e7e0e0c79f830b145a079c1b080a10b422c0432e87a10c262c140ca8a19144e14ac3cd82a50f4e009432e8f3f0b422c140ca8b090616079c02d86dd066e071401d81c103c608a427a8b03035215bc3158b06804b0a9c0ae80250f3e2c0c3ce80a11e7e2c140ca829d01da09545818b05062214f4583425586b2038c161890b057a26dc12a479d868200ec23a879d161900fe01f8427884e0314485425588922c3201fcb0504aa00fc076829d81ca0a7436347a796120c7c16d805b066d1e8621086708383079c0e08b068f3f079c0e08b068f3b172c583479b9e7e23a451582728ee3078c0f280510ee1007e0f2801f0249077e3988b5d03bd1ac643b86af0d6217e432284328997132c3044799961a1ca455a843e82772c1c3fb8b070e5221d409d47958e522ad41a844bd8ed212f23c9c25f1d810e861cc86b50d5e04544c283a08f1f034c585478d94a20ac23c5c6e3065a1822134c9a714d209a23c4c8bd09ed1e1e58580c88f0b166458544ab89562c1a3acc75902911e0e20587068f0304bc21544158fee1052083c109020d1df6394858a8e0b128407d431183d61c12018c03106211c160aa81e48c9b1934586445f8a5614741c0873d16090f7678e8f131e460f7479c8704822f117c08b80e4884f02dc06583828253109c486812884fb175c13e86ac88231a6c7568ec107f217640cc8e951d523afc208476d960a05ec3b644cb87b62c1469d8d4309951d6e6bf8d9906951d660af83db1a861b8c6c0826109562c1a328c5fd14ba1e4221dc97f0875133e09786e685a30b44797408d960e0c4c1d74085811a02142fb42099a9a353c1048b03065a2c14267875a8c3b21dc583450783de01440f140fd90f62abc07e44c98a0e132223bcacf0ca220fa1cacb07156a0e5207dc2f301f510a6125842908ed109e250890f02510e464bf85fd0d550aae2fe82aa86b30d641c841b383661872194c4270ae60ca2398c15d0eb10dc61b887308eef029418f477182aa038a3b6c1ed03c91d9626380a701c9124e14d875485070a0c249476180ea0d423afc57f085d1d760ca85a109e91d6e0fc80e2802305140a7801081f703ec58d475982121ebc09244cb899614ec37145bd8b7a3cba129c25307851d5e2b88b188eab15c42174295957e0a52265c2eb0dc6132c3304753836613da383cea10d8a104c12b818b0e0d1c3e3878f2e8ea317f452b866d12051d3e6d481608e9b24942fa474b8bf21bc435747498cba20e20fbc801159e07da3a3ce7307ed1d1629b874387620c4c583473b960e0eb418983b08e6b23144814733961e268c397411f960a2c3c3a0811f0e5b20cc396883a8e630c1c1ef44d391322c3c3a080b309a620ca397cb0f159e2c143a081fd0b02047c396c0890901018603080ed0c3d0ade33682b68e57036400885ce89030dfc05e848101c9171e72c85c682db194441e415982da05620d2c579034a154238dcb0710861fac38d83948e3b17742eb84a48c8f0a94252431d93a20c72077c0ef0c3d0a4615082908877191c4b0893e852b038421d8723052905d63a080bc82cb05940ba45b18b62052238cc5f301c11c5e07b81768e2b39cc34d437d86fa173a2b7c17b0add1c4e3f4862a8e2338f421b46979d5e3b02297c52f0dc1183656a8342886f0ba435082539ca20eca111cf3304a5004e1118d4c8023004c008860c87db21e421b421184222c2a1c7c04500920e3a0b8c3ed02e104b6096817087df0fb41f74205825a0fba0b6c20502d90596102816487ef1a5c1fb469f8d2e)) (q (ReplayFast.packedGroup 6 0x40c19b8d850266155c6c082f700160f941e98e3d07de2c0c2628d271d423c2c13581e1061e0c2c3c68ec91e7e34ec36784ab02c217947288e5d07e609641fc819f0119078658485cd0192034c58088930a1e008c135868b07d62c1a046c63104be3a347858b0d161e3c74144831b0816187c739869b1d5a3b042ec85a9062e3c9c7b48f370af20b8c6c5820b0a6e059434781e11e663c8c788825702361b8472c808d1c890fae5868ab50a3211e458742c780462c340698b0115660b1c1f584d310ee2c1a1f5c99715d2164458743d3961209ac210835b07d505560aa81eb0c0d04ce06983ed1601033614e86ef075902e658788cd0172033409943af821a11e21d6c877084d032e065806486632c04072842106610d261a48b0287332c2c0118b0d161e26445688ae907321de43bd81db082a2c1a1ccc0d316022ba41f08b0686ab015c02984788687039424b8655107d0cc6338851886371ce458789ed131e0e0a15fcb030bfa0d3215ec2bf057900a60148b0e860307cc3ee8b0285f7016c08487b30b4d09862f981d4839719b451e41c790b6217419141b7861e1b5a0d9c1090c0d06a633682c2829f2c0437a89870675048e02d852b0f760492078c34717620d52062cb01119a0312071c05b02c5021e5338342807b2c045868163010e1bc428a8abb08f100d629581228047008c06b8b0a804700d458580d90046034c07189291256043c01e8b0081c72c3c57485c313621434583402994d21a52011c0230fee2c1a011c03504ce096c58580d316022c3c0a788630ed21dcc5818b05004607ac5848607021200b40aa85cf039a000432b810e80472c2c0648c9d02be0f6c05f800b01a632c4580857d02060cdc6c283e5029e1da42ab8d8105ee2c0c3b98b05098a349c69d8261095605840b8886301b200d406b85c315d23da478e8b0f06563cfc75089b104d6099c12d824d16123944210802916122c1458180d7006a099c12d824d03de06dc3038023005a173c00e81ca80530f4c0718b0915d200a2071cd8b159e0cc41d68e8d1d92182c71e85e51cba0fcc12c8b071ca22c241898455075e01847228563082100a62108b050b8626c41ad8107037e18c42b6857f0ce60acc01d82d501be038c0168607035213242c1837903da00a418d80f0829f2c2c0698b010b9a2ba430e85ba820f1084365403d95d20f84583401d807a007406f4035806a21dc583403584c62c3c58580d3160200d406b8b0909720c2c1878ae9134612f45818677160a099c083814f0c062c1a0a7c03516162c24185830f15d22c3c4d184bd04ce093406485cd04b60fa40698b0105f619dc188826301ae12e45818b05085a051c3428693029e2004083848307321b642958a670d7e071c5ce81090a120fc430c81bf0752089458381b3068a04a20e3c1c70b06045425281d50de61bd44c18300838f25fc0e3439996061a1434981091002224c044814f028e296424080210de217e41cc84a5022a160a179cb07094a13bc19f86f505e514264498acf1075109e32284a484132974394856a806b00d458080d31615001608e84c7000a082201ac0351611041e3498685085a041a01ac035160d06d60fa84a8806b2c2c35d842d03762c1413182670d5e2c3c4d188770b9a190406484a50c7e1a1424183ed11261a4c08480eb0cda19140da87f704d61a2c22a80350e961424072842711960e0a357c3ed160506d643b864114b2295c585803581922c0c13582670b9a0934351868b0b9e1abc0a381b4806700d4019860689032ba434986850212224c2dd8a1709011afe58281ef01091aee35185ce8c832ba432083e1160d19065838773160a21a44318b0b0c821bbc37a86f104ce098c35185cf0d0a1a4c0848b0f159e268c240883b14ce29841a284a08d470b141b8468b88420842320c3ed16050d262fe83488c0721dc574848312461afa2ffc421161105462f985de828b05140a842cb9a762c1464e857d0c0506f62fc85ff01ca19040de42bb85762c320a5cb0d0ab61b2416581d10296038a24dc12f0c910b2e58682cb0935193e580878e82eb05d4587463d960a1094303408990760224419463b961618ae06480db08d90e4623688810c962eb41c844f1960617f42784329851e146c194460d8a8e08642314387934a0e1a303cb0503ca2cd40ec45f5898e1a8c10445bb900216ea13cc763134629a4521414384f2000c0a145eb96062c343948a5302760a5c3b045e3843e1a4a2cbcb071aea362c189868a8a632974298456581be0cac34942a3961a0b14151413b961a1ca4529843e80eb04ec3948075085114c63be8b0c8a1b2b342f18bc31539141e12b825f1d7d108e4cb82d288231ba4208406580ca242a0a9c42302a512c62b28756867318f4327833881ab12c406a8b02827b04f46a680bf0232349c6928b631a9d134e400874c89531dc458244a7977a134a241c8010be906ce254850c8087010c0d9416f82de1d62229c48316050126024875283771fdc0dd40678096019a214c7951619101e2838b0481fb264c3c44011930603f2006c00d002110062538b0c87c3224c3894387923a1aea1accaa517a22a7a1a2cab106890d0644f860c8287050c75a43378f16132a18cc017002a082200cc01b00320822188ca6108a50c0e0df8672841b295c3b1820c8587265c3c6429d961a) (q (ReplayFast.packedGroup 6 0x99e2d68b0e834f069c21d425b8d4239441d941e183c22c2a126c29b005908f65878a690e6507de24d83b483c307842a4854f0a8a1534187821f047a24ac210837903ee173a11ecb070f1e07842df8b0083ef00dc1ef41e18a9e153410f8b070b9e0c3c1ef8225045613345e681c7858e19b20dbc497025614620c5c22505bd05fe402839e82c32b5c33440f393ce03ca0aac741161d04f64e5831c824b145c359407980f218143e440cd82ca168c0ac40b592fe04d2046c30f0f1901d6568874880b32c1469c832d04d100ee3ad86e4806b2c140bd81548063294445e82708047239c07e40119616034c580801103762c1a008c26b04b60e6458280351a7604f458580c9193a057c2658d8501a632c458082cb1b020bdc00583e50c1638f41f78023161a0044528835b04be2c3c4c78ec91e3a3a841338263049a1734574803b098a00c41dd817f07da058469385e50556016458083ed1a4e224c5878acf15d22c34528898f1e162c1c2cb80a910ee2ad4066848906aa10541f08e4505ca17e437883310c5a397c35a830b07ee18fc79f83f9021e39440cf80af011901665808893159e362c3058e3d16160d6c12f857d196232747648b0d05123c2c7508551082e2c1c6ba85970152063443b848906263914172861f06620b843168e8d061610dc1fb869b1e7e0fe472886bd031500c61ad85790062154201dcb030ed201d201ac023161a00d455a8b06806b07dc587402d8a521d5200ec1551609004600e852b1362008c5868b0f0022092c13585cd161603240698b01005a071c0db8a5104221d2c0668b06805b13a400ec01d01ae2c2a00ec023161a294405a8b0f04ce096c01a801d065e00b409281e1161500d605a803b06360ccc58780b505aa2ba411e89b10046099c12d826b0b9a00b401a8317160d00d601680eb13622c343368303160a04943038059160e2ad427580f1136200d2199cb0101a62c2a18dc5cf16150c5e5878023161a099c12d85cd156a13ac07881bb160a049402d80591126195c1528334806b2b3c1698439006a2c0c20e80ed16160bd419843038ee629a4523423d8fee2c1a0e6c5f306d1063658688c1031902d657481cd0c6226c42a18023161a02d458341cd839a034c58541cd9616073443b8b06839b2c045748b0f0022092c1cc8267049a096c13585cd06b6196c1df80a502fe224c1f68587160618f4084823d03990b96586897f118a110c3a5848501c90b1e3468b0c85570fcc7288e5c82ef057c0bb42a3844a0db2078cb0d118227ac078426f8c7e0752134cd430dc503c60788b0c832303ac0e1819106c2037c581814d054507962c7849283932c640e489ef161d062e7508e8d1d2a3abc3c9816b0236062c2d4840d0e0d07861858ae9134619da0dcc33d161905fe2a3880104e9058e587838317ae0e2209ac5fd0bc104ce44c865d0aa5048e6cb8dac81c7295c1554095961e263c534837e806b17a41af861a80232c3c00880230b9a2c2c0698b0716022ba45678b0d132210541f080af0069024605385f480db0d6c1814035961a2ad45808863021e020c0368035067500460088b0e80ff0c2c34540358dde11e2008cacf00462c34008813300fe00d43148109012a10c458189eb13da2ba412d85cd0122034c585409196020a94048409580fe0c3c0118b0d13d627b413585cd16162c2406480d308422c0410882a50d622c1a048c9b114a20b9452384e902fe218c071403580462c3457489b1006a150c05a8b06806b00d40168b090a56008c58689eb13da0e64133825b0b9a2c2c06b80d30842173c25c8b0104d2003c152805b0eed00d60118b0d13ce2c2c12d8267006a14ac582812314ce26c40118b0d026a150c0dc407f802226c403f8acf070501fe0998ae90022008c586826704b617340f081e504de2c2c069807f156a2c1a03fcb01161a294408489b106a20d1c04a8091118222f4152816300b60494274868306461b640e388630cc601fc19d426f81922c2a0f2c109160a099c12d852b14c2299c01a89d502462c2c09ac5cd16022c2412d826703ca2c14574839900462c3409a8893066602941dc83ed084a2c0a0b1cb011126058a09ac9b10a960ddc09a41e1802226c40118b0d0a8606e65748631016a2c1a09acb01154e2a74137885f02c504ce58580d3160206ec583401180222c1458580d3160206ec583401180222c2a03acb0d160e2ad45818a53027621d403a401183c20e64163825f1d1a008c5868b09132e0d6c2e680c901a62c04449850f193a057c1ed80bf196215f408183371b0a04cc2ab8d8105ee002c1f283d31c7a0fbc58184c51a4e3a84785826b1ca22c3c3248acf063634ec30f86cf07ea12ac12c816107f2179472e8e730d363ab4760816b00220c2c5838ab507d500f6586898f08660394460866a8063105c2bc8b0d161e294458381bb06aa13ac0aa82a5020e0eb429c4011961e008c58680c90022265c574839906b617340698b011126143c135826704c6096c79f83f11e7e2c3c586835b0b9a2c04449850f14a2108418783e9036e0c44764852b14ce17640a986bf062e3da42a88559160e04d401e806d00b6029401881b887e33b242ec83171ed21544583841707d70d5419841e187320b1c12f8e8d00462c34584899715d2173406480d31602224c2878c9d02be0f6c05f8cb10afa) (ReplayFast.packedGroup 6 0x2b1c30b4377960617ec247434d80fa0d3211fc23f16190cce6c5831306650c86391871884b7202c35b4137892e11da091c5bd024604dc12d411b82360c8200acea100290db653084a086d71b8432c401588260054756431d9d42097c1fc431b94d205d200ac015063900b62c7802c856b27fc26f89fd03ba018418d411d9b16157c37082b50e76015408e409b81360f241dc434f96120042174c04d009e187a02fc05700be187a12bce3d0e220ba418e40db81b6095a08ec11d01dd096e7978f310b7a14b450584e482db21140b640f394c2292407941f18ace1542048c6e104b61a041a7807181221cea035c07100d5045e0f8843f022d0d86566862e86a32adc48f893e869323044e4433f961200420f9c0b105a901fe03f8b0a83c7016c3d181f303c50c5e027805508ad0bb6189874e85cf0c2c17642cd844a0b340324295961a231414a42b58dc2157c34082b4848b391412240058daa001413042b583ba1cea159c44d0d450a3e1858228848b0bf4010424396061ca41a442418e52194211fc44f0c9908de027805500be0b8211aca5909fe0ac2025c04b0249084e15980bb1551049669c8b05196232742be82e7024907a60df835b0781077e08f8d770eb5074e1db8b830779074610989850ba501ae035890683371aa401f41538d7a25bc077401385421b3408e801282930e5c19f846b0949051e41c85b703be20da092cb0119620e6c1a841239e5e282c79840db9d421b12064c015062d01660af80591a4d012e69c812280430cbc00ace511cb1002658580110b420494581818902a6034c580827b01922c3c4d181490336108418580d901b6035c114832b160a29a424c835d06b60d84280804b01d605140a38109160e00240848241046a08dc01082b5037e074a004c5890bae09fc03180090ada0bc458c40098012000c00a868b033a11640e88acd01d20e0426080e083a31b9c09782450dd610cc0e8400996020ad4566807b070204bc4a7895512b60f043218009045a026c57181e90d9207420e9cacd0da20f020a9c215042e036428041498b4215fc147851b02a50496583835d024a112c2e7412594ae16843058b0f033606d45828249019222042d0830b0d1617f406980db16020494356863f0ec619b40608149054906d6185851d0eb9066e2d0830b161e13f427f8b8d14b213ec58180d301b2036c06480d716021a2c1ae835b0a02066c25b8b070c56142c28c81150c8a06d458188810bfa29a40e9814d0e4a0dac0728109048608fc05141b5960a147414584350ebe06d4237847307450d8610c827086a31b5429982608697166c22384f486932c0c52e834882bf057c37186610c2a05da16acb070626197a0dac1b5160901b65808cb10afa0b9a00bc421002e0b540364347861e19920dac3c9078a06d219ec6cd0a760a82063c1ef03d6041a061c0c3018e241a19bc88109e10cce6c9874e81ef03dc37186610c2a1c5a091c1231a86198402c8d270e2d0a6e13086d51a4e0cb414d8d2480770f8c01d41bd837a2c0a0c8c7f903210cc647483ae8207048c081432f9cea1a6a18ece750d3d0c5e73a83f685fb179c72f42ab8bca0aaa17cc5e51cbd0bd66cb8dae817f02fc6c142eb817e3612005c0bf0015035606a82f88543035417e426181aa36020afc15f05d508f60af83da81ef03dc17541ff87262c3a0a4c055029101e603c8b0083cb08f4582408d861602320ecc52903c9073e22785e282ff14c458640439006010a024c045009105e6492817e82e3239c1c34067808e019a006c18f0019052626b87250f2104b62d28b0a80770f9401d812c824703dc1ed411f9b160c4c09141198cba2b5c31340bb8176193a087c17902b6076205dcb07124a2a5405d8923021e0f8205dcb0f160e046405d80eb161616745478a9b123e2f3c2f48b0908420bd433285dd01ae03642e7898505b6146408f838b0ce5047e325873f0e3614f401e85c30855046658580bb01d6035c25c8b0881772a3c54c8a9b04c22c3c0a48317039e098448f8923124a2a5454c8585023e046405d4149960a129c44c8a690e5d0466585859d0c162c2205dcb0b017618246c58d27023202fc6c28d970696002c1f28db50dca05c42628f1d161e3cfc7648ea11c7a19b42f285b3055634ec36f83bb0292391431683f703fe2c2c06441ff857225fc2f985df03fe3c340698cb10e8a10dc34f8ead07fa067c2be8c9d160e35d41898519027e09743c1411f9612073c0c482610b0a039c585859d151e2a6454d89250bd21084185866501ae2614150811f0a06296427f8b0d0be619b439a427d92fe17cc13e411f85da13d4582852b094e226408f4261839e2c2c18e82190b0a1674130819d0b090986582856f0bae2c1c325897f04c10c7658580c8862f2a6454a892512460c5c1878b0b093a0c2c584431796122c2c2ce8a9b179e249449185e908420bd433285dd130a0c5a18dc3c30e760eca16ec2dd0e85073e0e78b02862f2c1c440864b08ce12d419f41cf9246249454a8a9916120c5c32781cf07222c1a18bc49d0bb619b20efcb0502ba04240ef4303961a29442c541cf96160dcc3c284e2830b0424349404b830a1592024c04b03b60122040c081039d0b865868ab513220a740728bc90aed01ce2fc80730d550b2e2fe808a8537131458242718f0a16ba135c66d0919))))) (q (q (q (ReplayFast.packedGroup 6 0xacc2e740879d1a38f419f8db5193a08f40698cb1160215f407b82eb03be1b94583809303ce34ec036829b0b6209147228b0f134617741cd82050556096432e8ad10fde0c4c6c58ec901d20d143368311034a05742fb814f010e12820d2c66d161a2c3c4d180d701b2170c2ce81970be213140698cb10ab636d479f8e8d1c7a162413f8d750d9a0ec43888e95005a349c1f481af03620a5c15184f682d32c0c033876b052e076c0908b0701a62c0407480670cda2c0c2fe88810cba2b443f7836701262c342ad85dd161e03d40248525044a0712088c4d90212058a016cf0d07f6067c5868f1d08aa176433d840f1a76035c06c85c3098a16741b38e8d080a11741ee825f005a139c0be835302d10316581806714ae072a049cb0b160e09cc4cb8b0701a62c3c58080e9054e3a3419f8db51c7a327411e8b07012603145828d3b04d20bac1cd820501a632c4580857d00da0a6c17b86e50556096476480e905162c3c2ce8f3f098a00d46ba81f31c8a09140888b050b3a036406b855b0436170c0d241119e1608dc0a18061156a265c7468e3d0b2624a472882971cb2349c37082dd02210a9e581806707d2008c14b42738d12034c58080e90cda172c58741b78bba1462088ce950d7a11541e685d9086103163b781a901a60a02049c33f0b3a2c1c55a89971b6a3cfc7468e3d193a08f46c583130b26002c7648929125608140858297160a34ec5818d27022213140bb82eb03be034c36a86e50e8a16c41558e45048a096438883fb1d2a11542ec8199161e3c74144840b054e0d9c5838ab5132e164c494892b01a6036406b85c301260c3c4748a290cda09cc075812f0856173a049cb010cba2b443f78b0f01ea177455a89970b2624a4495829716060d1434383110a56299c062805b0126051c2e48379108206da062cb0f0bba03142f681630212011c15985ce854f3c2c33d8f370ad204c4788845d1aea04fa104c209160500a6587898f0f5a1eac01482a688cf17f428580310c7e0a5a231c51908f111761e6850688ab097c34b43fb84be0fea164c97f118a294423f82c900c901ae03586f1066910c658782891e3a19ec79b83fb0b1a067c0b98430889f25fc4cc899b01c205463368150889b2c1444c81e488872c3c534815d132e126c3a08239076a1c0c3864439861e1a2c584443586160bc414f82e680972c042be8cb1193a35fc07b804a886315a47888130885f116c22e85ce885b105c5804131961e3c7414484d0803334945818e3d02621af400c84c700c1083e4c38955049e083a021c72100850be664e8cb100da0cf2010c2f900411036754839e87473c341e7861f0819010e3b3804283a307441d1439f9e1a0e7a213c43707cd109631283c286bb0d742e7441d8bba0e821fbc25f07f6100a1f6cd25193a15f406a8b030cbe0fb46da43c5825a0fda17fc25d0789049e00685ce81df2c2c06c8500816b3a8452b85fd1c7a3c745878e5116123c34586862501de3cdc2b48f331e463c4406d86590d7a122c05a81270761074611281d0824f367c6d082ff097e214409342e9817e0e6a157cb0f064e1dbc3ba81db0bde2c3c157880505d1105e58580d2882b089408a893d074505a67288168882729a413684118cda08320f3c5ef161e118c0ce81e682332c3c2f781e7023104fe64e8b01196204fa036cc9d00d9103638a83c4862b1d1c06483150ac1100e7868f1d0bb219ec0cc840f073205941c482e309aa3c4412f858c80271b342998012876f1b6c11141dd9e3e0f0a009cc9d00261b3209fc57d027d004e25982a10026015c0ee43ad8b1a0eb21d7c58d0dee0d5c1dd43ad9e220ebc1d683b71e6e0a2458743e59e3a0f920acc17302b10eb61d6840f05123c7a1fec6ef09490fde76483c2873f0fec2c6819f073d0f4e12f83d280b308f402c43f395a218ba174c10b064d017e7328e6705d2017c201891507b61bfa1f8ca57147a190c3b383e887df03a40ce812087673a8412f83b284272adc3f78acf04250fae33d83d081c72c0c44080e287a3103c1dd83991e5e3cc40b284df07a20e221f4c92b125219b424e41338f6a04ca1f3ce45063a00541e143e58dee0eea105cf11075e1354171820a87670fe41d943e38bb20f8637b8199077503b607686390a7a10740d942238cf63cdc17183fb0b1a067c78881731e46088a003c88f000d0a4e294829283eb035432f408583ea02140df4293852610ba134c26902bd0f7e72885c687b7223c44f8b1a87b30c2423a43d5812e20da04cc099106d0d365188a2d070101de03b834c8767067c1d943d182860f420acc39902b10f4e1fd8697078509a629d826881ef03dc29d81028777103c1dd439f9e2205cc1cf84d5076f0e641db43b3893e0eca105c38902ca082c2078f1c87a316341718f1109a90ece20585d9073219ec0acc1591e6e0eca1e2c49f0787067c2ec840b0cf60eee1cc8f37076f05941d9c2e3071105ce0b9840c875f05cc79443ad8b5210321cfc5a91e51002e00583e68737002c1f243999ed20f421c9cf6907b10e267b483d4837b17f40de42418b722c120e7c0d31615043e0878b04800b03dc002401b9102090200bc01b002d012e0258b00824b049458040d584c20352023c183039d010e023804284c3057c13040e381c62c0a081c1030dc50d26219834901c90e1e242852086f3) (ReplayFast.packedGroup 6 0xa425286f90c8a10e423140bb9602362c19782571d1a1d141c88d26807325fc05d803908fa06b207fc4a50cfe03fa08bcb0d0382045a0aac7ef159e1bf426d414f8dde19140fd815d0e3a09d2016c02d1611052e5828c9d047a34ec1348d751afd04de6ba80b082672c34462899714a2071c4bf8b0d157e2314528847f089e10ec1c34111961a231455f897f0c9629444c7817101e206e4200872306d217e42f981a708f100b6583802d156e02ec2938b0e802322fc1a8400d9616034c5808011001902163a08899026d00b6585802d16021e3a016c085005a04cc042802d02222c1c0dd85990092062413d811c826709c4586411d86160d9c2cc82f1085e047207fc62101fe0ae208ec18906520c2c1b38599012a0a7c2388b19081209fc1bd4111885a003401640958aaa07c2042c0850129043e5868b0f14a20a7204acb0101a502160168011001a00b2008cb070fde22640aa816d0b3201fc2ee851902aa1fbc1b3859900222c3414c8631161e268c534872c802305545878acf08660252006c4210b3201fc58281950a3a0c2c1b38b0705e210bc332840900222c0c033850b020e18fc58687510532156c1ae849909ce10542b8800d05060212083cb0308ce0822008c36708420c2c3328409085e06d42cc82f1002206542f884f909620a4c2a885550869033e4408519051a0b2c072405196060a5c1044049866e2c0a016cb07009200b4585857906be16740498b0d0566106c2e7402d96162c1c0248b0314ae34940168ea1067e36d479f8c9d00a2167458387ef068a01245818a571102090c3948ab5057e034c580846712f610e434380cf161e299c25082c080a32c3c78e82791a76034c0bb8b01196215f400285b11d92097c7468e3d193a08f40af82eb03be1b94122849f0bb239147868b0d0736081415582591b1639440288e590632029c04882d7076d024e2ce8b0314ae17f4440806704861ca44cb8ab50ed6034c2ee80d701b22c0420c842903ae1e6410e863f0c8d022658185fd1102090c018829680932c2c1af859d01262c3415980490af2106c2e740498092024c586855b005a0d7c58789a314d21084583838d0e822b3c0ba838106fe154c09780a50a6a074c1e487ef0c02150c04484db000616ac0a58365046a0e141a3409388420cfc2ce804906be2c1c528809301a615e45808997056210e42ee80d701b2146420c8b0f064e0a740c084590bae110c2c44093898606a43c78b0104da2c3a024c04916150146786825f07f2067c24f85d90cf6103c71e8e451b162c347468c9d1ca2396408e8e950cb23aa41ee822302fa3cbc79882b5078d01260248b0d160a0acc0838e8d1c7a0cfc6da8c9d047a2c1469d826905d61314069806d0daa0bdc3728b070b620914722859d009200b4587839b040a0aac12c8f1d16023a8479f8ec900a2349c2e080c5160e3cfc19f802d1d4234ec58284c50092034c5868b0f1e3a3a346da8e3d193a08f413482eb0736081403686d505ee1b9415582590b6239141228ec900a2349c52b89a30622183c51e852b14ce1dfc5838b0f0b82295c2fe8881159e1fbc1a28b0502f6034c58082b301ae03642e785c30d260424049815d0aa620ec32b8847108204a4095826a81272c1415985cf001a17742fe855b02f60d7c35f81bf01260bca083c21b0b9d031621c866d0c7e142a049c11503a1014612f83f91e1a127c0b585d90cf6103c1898d8b1b6a3a3471e87450e2219641ee817d078e35d409f404996160cfc582817b005a167421085f1009215e40ec828b003a041c063856f00a2101c087827f0a26173c16d86e680933b245838b0f156a149c0698b010b3a024c47484390092349c02180810a15024e5878b070fde034c5808ab5068a263c34386890622299c0248d2711021ca4233897b09420b02024ce3d160e0cfc6da8b05098a327411e8d3b04d2034c03686d50b6239147288e59161e0a2478e802d04be3a8474682eb05ee1b94122849f07360814155825907f217640cc840b0626362c6588f3f023a196437b83dd02fa0f1c6ba813e805b2c2c0498b0d0ab62c1c0168b05161e268c19387630ede034c5818b0101d2042c3368001009208d4112823f0b9d021e072864503a900b619f859d06ce024c586855b160e021c062817b0be200b4145821b0ade2c3c06b80d90b9e09fc56689a3064e12e420c85c3058a0c8c17885730ace0d9416f852b163204443b6402d95a2021c58380d3160200b41f78133064500b67468e3d067e36d464e823d01a632c4580857d01ee0bac0ef86e5160e34ec036829b0b6209147228d8b0626002c10282ab04b23b2407484c515a21fbc043834501263cfc2ee8b0f13460c8c5338a61029e35d436683b10e223a540168d2714ae17040e5402d82f6034c658859d0be236d42c4827f1aea00b2062c16901d203144d18b0e82d32c04069414f960219740ae85f7029e1282043c33f06ce024c586855b160e065c0698b0101d2021c1458b0f0bba035c06c8589159a268c2e185d702d2167406b8367161a036420c85670ae6170c0cb828b0b12156c34285f104fe173c25c8001058a0bc4085836505be07b458c81110c0d05a658180670bfa1d8c52b829707d219b400080490a4a173c112841f02b60e840a68607054a1f7415f4087960e034c58080e902d2024c586808701d6)) (q (ReplayFast.packedGroup 6 0x2614008888f0086197432288450dde053c1ba8101073a081a021c0a700061bc40214011960e00b454a8a9715ca001c581806700422c2c1b38a910b7e02242ad81e7160a19b432e8a570bfa22041a28a8b1072004409486f1059a1072023c5bf0cda295c2fe8881068a24140b68087014204a41e58461119e01d4369816080432c2c0698b0716022c3c0aa802d0b3e001c5818b0716022a4454a8b0b0bfa22047648ae5151636d40108899111e2c1469d80470c8a1bbc35a85dc808f3c745878b0316020e442df80890ab6097c7508e8d1c7a327411e8d2502be0bac08f86e50af615f4658829b0b62091424f83131b16002c10282ab04b20c742ec81991c8a019c33683730bfa22041a28f3f008e029a010c00716062c1c5808067161e104c016859f000e2c0c5838b0107222a1c5488881152a16fc54b8a8b0912008478e855b04be3a847468e3d1b6a327411e8d2502be0bac08f86e50af615f4658829b0b62091424f83131b16002c10282ab04b20c7476485d90332391458583730bfa2b941a28f3f160a34ec0238010814f16fc52b85fd068a039404380c30a4a25ec14b8277073a1c12044cb03161a05fc45e8050808f000c05386f10a6e1d1438886590dee103c02389850085011e58180670cda02240b683c90169010e2ee80fa80432c0c586817f117a17aa008cb07005a2a5c5458489000e2c0c0338a950b7e19b45858a5715ca0d145488a8701960394043897b161e14942e282971612039c2b5839d0566053425080d70b9e064c41d85c30b29001e0038b0b01a5001e0168a971602001c0bd81810899001e583802d152a2c042df8b0b15162a4454b8a870b3e03fc0038a230cda2c3c319815502360392003cb07005a167c5438a9715162c0407f80071e1a15f465880431d922c2c79f8db51c7a0c4c64e823d1b16002c1028b0f1e3a055430f85dd0042079c5828d3b02962c2472884c501ee16c46c983f505d6391417a874f05fa39643a386e101760fec0cf801112fe26145ce8e8d1d2a11542ec867b081e011c00186f101b2035c2e182b301f6173c2eb869304ea0424177404780da131430f8f3f0626362c6da8e3d079e3cdc2b48f331e463c4422e86bd076235d43664021960e00b4580859f150e2a5c54580ff0086001c58781550bba187c78e8f0d19623b245858ae5068a3cfc5488db51d42097c093897f130a2e744bd815d00061bc401087410c0a29a41bf80d1071a1602010ce8d04be2c042be8cb11b6a38f41898c9d047a362c0058205160a34ec0a584c501ee16c46c982eb1c8a0bd43a782fd00420aac3a383fb093e067c2ec867b081e03ec440887d1a4e0b443a2804682bb25fc746825f0c3e3c742be8e3d0626327411e8d8b001608141e780e500d22c140a580f70b62364c1758e4505ea1d3c17e802105561d1c1fd849f033e1764205867b1e6e15a47998f231e2219643708e511cb1049e750861f1e3a2c042be8cb11c7a0c4c64e823d1b16002c1028519079e03940438d2702be098417585b11b26047c722874f05fa0aac3a3831d033e102c0348b051a7613143a282570e22127c2ec867b1e6e15a47998f231e22036c72886bc823710e40db40118c3e2c046c58e3d0a320f3c07280870816349c3a286bd1d2e11542ec867b1e6e15a47998f231e221174746864b035a0042068c129094203441b740fb86e6156c25283a1022a0b14093858280d30c6c58740478e22046a003c02d16022a5c003817b03021132003cb07005a2a5458085bf161e001c51985cb0cd9001e583802d0b3e2c0454b8043161e053c0aa8b0b06ce156c5288a950b7e2b941a28a8b15222a1c2ee8065130a2e744bd8069000e175c43e8275049e035c0ae85ff0ce203ec084804709722c2207dcb0f10760db41bf40078de20e8425282cd0a2201f409489170796001c12780fa81ff12240ae819a80d32e7458780e5086623040348b0913920e0c159814d02121caa032c46101ca10cc46080c1071e0c844e440439616034c07f8b0d14a200b45728b07068a2a2c54b8a95160216fc32e804302f606045828637033a16dc156866d00c9010e583802d152a03fc58085bf02663a342be8cb1161a29447858ec91e7e36d471e8313193a08f46c5800b040a2a5c2cf80a9161e3c740f380230512053c14e8b051a76052c30f84c501ee16c46c98e5105d6391417a874f07ea19bc06480211cb20fec370819f1d2a102c22a85d90cf63cdc2b481311e22117435e873b1a4e010c14b85c50cda0ae408641a78c8a0ff2065cb0d0882039446080ca834b2c3452886c7057503fe58580d3160e00b454a8b010b7e2c2c5868a5115ca0d145488a97150e167c07f817b0302113207fc1a5034e10e407f8d2702fe22f45878297029e0cc42e241a7960e00b42cf8a97161a2c040d28ec904be3a846da8c9d047a057c1758cb10afa098417b86e51c7a16c44bf8e8d048a127c2ec83131b16002c10282ab1c8a0bf40648f0b1e7e2c3c2188237029e3aa430f8e950dc2394472c40ff975a1a6434e80ff072e019645e812900c906960168a8b15222a5c543859f160e177428c81a508b2188c24441a5961a294422b8b0e810f17f44408135010d05f6746824482db175420a850a82d7102413f84c882d307cc19686b91a4e07d2014cb0f131e29440788b01062e0a942b785dd0bae) (ReplayFast.packedGroup 6 0xbdc37282ab02223a3412c8245046e037414585890bae17740d3861f05123c747648f0b1e7e0f4c2978e94807b03a40ce803d125201940ed408f81d2067404788e70cda019608586a4809b2c245868b0b007e034c5808ab5009a01fc2ee8519161e11e40d385d70aea0254582404d9e7e001c586899714a22c2c0698b01156a1fbc0268899098606745878649046e2b3c348818d015e0a9415c82ad0cae189c19a8605092d01360038b0d132e097c5288ea1161600fc0698b010afa32c455a8db51c7a327411e8b051a760a2c06e80f7161e01b42c482eb046e2b3c1aa829b0bba175c1cd809308460bdc1728205098a1b9474680b50556096418e8064807f2c2c003803f0b4a030a01fcb091616034c0268b01007e3cfc03f85dd0a32025201fc04d160200fc03f85dd0a32025201fcdb5161a01340038b0b071a2c040ce8099132e108401f8ae500d50266586899714a22ad429184a30cae044a01fcb0d132e3b2458582c3087200fa026cb09161a2c1406e8db51c7a0c4c64e823d1b16002c1028d3b04d20bac08f86e50556001c3f78b0b156a29444cb80a706b20fcc568851f0b4a3a34012892b01a609640448b01196201b4262857d0cba0a6c2d88e4501720fec04c8b0f009a053c22a861f07bd026602780551086026422040a7961a2c2c582899714a2037405385a101a601fc2ee8b010a3203f458740a7800e2c2c05385a50175029e79f8007161a2c2c582899704be3a846da8e3d0626327411e8d8b0016081469d826905d6047c37282ab1d923c2c05380d3160232c4036857d01260a6c26285b11c8a02e417e80c907f6127c07d40fd8fde2c3455a818d029e0b8207dcb0f1e3a0a241e140dd832e05ec10440c796162d32061cb0d08462b3c587403f961a130c55a84450bd21fbc1ac8b01196200c401f40bb961a108c5678b0e817308f45828d3b04d20bac08f86e51c7a391417e8d8b048a095c746873b0c76349a05ac1030daa36d416a816f013e3492053cb0d156a1fbc25d409f898a04da04dcb0101720a94587807f0a3203943298459045a21f44438989041d0256587810f00ae020a049cb0d156a2c0c0448881027618fc33e8646811f00f437c876f03b5022e0448b0d156a15bc2eb85dd010b2c3452884590e960aec072866d0e4610fa041c7ef010901d628c85dc80d71fbc58684c3068a2ad45878a690e8216040fe8acf0d220dfc06e8845108204a404189e7025619b40d240318bf2146401882b880cb2c345288ab51c7a2c3c02680f1093e0b940be404d9e162c345878f1d05120f1201fc57d161a2ad447488e70c422a943188a9f068a3c2c71e8c9d047a362c18984c3055a126c5678acb001600fc0408083077e3c7c1028e8d0a160f2c693815f04c20bac17b83330b620aac12282590766048c24a852c807f25fc2228179005b05442c24017809a015c0474007800e2ba40164007960e00b42cf8a87152e2a440038017161600fc1b380d901ae15e420c404381d2233c251403f80aa013c586872714a218d408b4017807e005c1388006807f00b400b8b07007e2c3451b8208807f001c016859f002e062413d8b0916160472014cb0314ae22042298086802f00b45858029160e001c2cf8a91002e00fc04480d3050100a65848029160e005c0168b0b01a62c040748a8b008605ec0c38183160a0df40ce80d70b9e170c25c8001058a0954070404380522c1c00b8007005a167c58580d3160203a45458a910086067406c80d70b860d9c5878a69008e038407580b70b9e12e43c04047961e000446785cf030a0e02021c27b16162c14145856f0436036406b827f0342173c25c85c308320b14178842b05be02542b981ed1632090430385050a260c94084836309b20e0a014c029161100f6011810b008500a65838b0d002e2c2c0698b0101d200a40bd818103062c140ce85cf161e00040214029960e2c3400b802d1616034c58080e9152a00a4582819d007a2c3c01180438d4a038201ecb0d152a28cc08580fd161d00a60038b0d160e00b454a80170b3e2c2c0698b0101d204cc5438029005a167c003856f0bae2c2c2ee828b161a294458380d316022a4454b8a87006a2c3c0c681490c8a010c08d803c80872c1c3228115005a2c2c003859f01ae1774586836714a22a4454a8a870196019400189850d1606fc1d283a7097214fc112841f029a0c0a00bc02d1616001c2cf8b070af20dcc023802d000e167c00b80431611005e00b8b08808f024c5868b0900872c2c1b9857908360acc2e7403f86e615e406c80d70831005e5868a51160e00b42cf8b0b01a62c045488a97152a005c0bd8181160a2c3c53486a50cce0adc08d85dd06720a7200bc007005a167c5858b07161a2a2c5488a97152a2a1c00b842101a615e424d865b047209d42ee85d7160206742108b0d14a20e342df803f0986126c156866d0cb622f406580a500d5005e13d84210af20dcc04d8017160a0a2c2b7824d018e09fc25486070a56144c08484cf0c51008658188430cba20dc52b80968023022c23080e4801b2c2c0694007800e003458440079616034c01080071606295c2fe8b07110200b45458a9716021974008809f07a900465808b07005a2a440038a950b7e022458183910ab62c2c1b380670cda00842fe888115ca0d145458a970b3e2c3c0f38b05008e))) (q (q (ReplayFast.packedGroup 6 0x204581803301a6036406b862b1602007c584403380662c2200fc35b06562c140ca828b0a3a01fc28081b50a16056c0a08145022a007c23784730cf100ce79f8d3b193a00ec03180811a4a05dc5818a5711023a846da8e3d047a2c1413482eb073608147648b0b000e01345808cb10afa0e4414d8e8d05ee097c37282ab04b20fe478e8033032e063c04e8e510cde177406b81a709720e8c3458518806700fc58183911e3a3a346da8e3d193a08f45828d3b04d20bac1cd82050afa34940bb829b05ee1b9415582590516001c2ee803305aa35d406a403396060e4412f8ea107f23a342fe88811e1a3b2471e8e45048a0bf424f83c31e5e3cc4019821d013102065828c9d047a34ec13482eb161600fc00384c501a615bc5808cb100da35d42eb80d901ae15f414d809f016a1d6c17680811e7e0a3c58440818bba2c2471e8db5193a08f45828d3b04d20bac1cd82050556391417e80c9063a069c6ba84c505163a847868ec9006a2c3c78e80811d1a091404c804f04be0bfa04cc1a71d423b24585825f06b60e8c00185f90de214640df86b5130a1442040ce3d1c8a0bf42be8c9d0c9625fc1c8847b1a4e097416e842680c700ec0318b0880e33a542064063960a2c2c01f800700c62c14585803f00e23cfc27f82e708960d72038cdb51616034c0038f0d1d9235d400a40639606019c0268b01007a3cfc03f835d0bba142c225863f036a19b40678155161d013658580d2807b34945818db51c7a327411e8b051a7609a4175839b040a047c37282ab1b163a847868ec9160232c42be839104c23a342d8825f04b2091472283f9093e2c3c78e840307863aa47978f311d2a137438889fd00e1005664e823d160a34ec13482eb023e1b94262806d0daa16c471e839b040a0aac72282fd01920c740cf8b010afa32c41898d8b05f20ec421b80150bb2082c2be83131b163a8471e8c9d0cb2036c1c88d27080900ee01d8b0b009a034c580803d161d013601d804d025a001c55a87ef06b101365848b0501ba2c2c0698b0100c60a2c2c485d70bba069c003803b14a22ad401f8b0f009a14642198acd01d2294455a87ef0a3e12ec494894f01421cfc0b140239252008a031cb0b160a001c01d87ef156a2b44550835904be0fcc7468db51c7a327411e8d3b04d20bac1cd8205023e1b94155825901ba04b40698b010afa01b4658829b0b6209141fd8e45004a0c4c6c58ec91ca239645878155029e187c3708e9508aa17640cc8f1d075e0f3435e83b11aea0cf201dc03b000e04b41698acf161d013606b85dd130a25fc3458099097101261d88d75067900ee585803f1612108402680d3160200ec03f830b161e036406b832b01162c140248a6909fe062413d847109ea146c1ae835b05e205ac0318693163219cc084855d0ada04bc1dc80a3044e072201dcb0b009a034c5808b090842001c55a803f14a200ec4bf89850d160c1c2ee80d70b9e03ac04c8049033a16d45878a690fde02045678175011e162407085d70c7e052201dcb0b01a62c0401d85dd0a322c3c534809281330d6c58280dd05162c3c0ad85890c0e175c0d3809916061ca415f837706020d2204ccb0502b61a1431e846508d20ea2049cb0f0e822b3c0ba808304cd023e5878649015e1a42040c49b047208ec32d403b961601340698b01020e001c582856f161e17742eb851908b200ec47488e70c422ad40548acf0d2203942118a331446172c05e80810e1500ee5858b09009a034c5808107160a03742b78c9d047a15f465880f705d635d43ad8d3b00da131436a80b105da02d471e8db500760aac72282fd062a0c747288e590bba175c22c85190516007458780070866294479f8ea1156a0d5c76487ef01521a4407280611182030437089c90be6005439185850bb219640cc83e4809b2c24585803f009a01fc2ee80d301b2035c580851901162c141c68064809b013458081ce81170c2c1148106809b001c0268ab5033a2c3c324869104da02bc15640658fde2c3c56780690dfd013679f8db51c7a362c64e823d0626002c102800716162c247288ea106ae3b245828d3b01a609a40368b0119620bac2be811f05361b942d882ab0cde391418a8e59063a177403280071b6a2c1469d80dd1616034c5808cb11c7a327411e826900da15f414d85b11c8a0bac08f86e51612362c189800b040a0aac728866f062a0c740268e591e7e1fbc75083571d92131405c808b01ba2c2c0698b011e7e1fbc7508ab506ae3b244748a33161e3c740aa8691029e172c30f85850dc2196400a83e28117022c4bf825f093e17640cc8b0f1e3a0eec0aa814f0dee187c1b5408b960a34ec0038db501ba2c2c0698b01196238f464e823d04d201b42be829b0b623914175811f0dca2c246c58313001608141558e510cde0c5418e85dd0a32131472c8f3f0fde0d5c7648b0f1e3a05540a780870c3e349c3708745002a1af42ec80db07c101965818d2508da024400a86590bb206640b9839902ca0e241718f370dee3c72026c2d3159e2c3a01fc0c716162c340698b01009a2c3c11b8acd132200fc584808f0bba026a01fcb09161a2c2c01f80d316022c145878991009a08dc074808b00fe38f464e8b0b161a00fc0698b010afa34ec0368cb1160a001c5878991009a03a404484c5016a39146da823d01ee0bac1cd82050536) (ReplayFast.packedGroup 6 0x84458385dd0a322c3c4c88a690125009e1a7803b098a2c3c1448f1d1d1a327411e8d7505d238f46da8205017e168418580d3160215f465880f70eb61b941558259160e3b2455a8003008600ec58789910b42034c5808b0714a22ad4001854706b22b3451a8a27146e12bc02085cb007e009a021cea104be108410883f9004e036404580751e1611e40cf86450816142c69380d505aa3914122849f0bb219ec79b8393019a0e2416781311e22196438882dd012a34ea020c5a106162d9c10b804104520362020cb0f159a2c0418b80f1054a254c4a5894f0bba0c7c17d838080771684069803b160100fe567851d0cba24a40ed82b901ce1144086828f00b611e4422814680772c1c185868b020d00d664e8b01196215f415040339a762c14580857d05f1000e1a78003160d00267288b091c7a0ebc0048eb51d6e0f5c0a9845c805317640cc80098dee0eec09681588007000c4d18b0e800f1fbc0ce81210b7e195c546883280072c2c5a68b09000e2c0c44080090006019c3b181390066105c58080e90cda01fc01440338012001c581800316162c3c00880e901a62c02003c0091616034c58080e9000600fc0ce8007161e2b34185818914d213fc06c80d7065613d402380e1021603ac39e819108be173c0d18b6f05bd001e3f78006802329a4008401f961e29a4566873700860e02003c009000e2c2c00180d3161e29a45668b01033a0d14074838d0cba184c2f78069055e04643a0804302160d0c572807b054a17e43028079130e0342008c24908210026001803f002200cc58180670012007a019c01100061fbc5878acf161e1d0458185fd1616295c07c8a690e5a0e3200fc5fd11022c2c5878a69041a034c336843904de2c02008cb0b06b600fc0018033161e034c5808011084200ec1c68741159e126c534867306fe0f2402285dd01b2035c01a818104ea007c2eb8f3f034e13fc1ae832b0dd619d200fcb0b084200cc1ad8003000e00fc587849b008a1774750825f1b6a38f464e823d00220164175839b040a034c09282f70dca0aac58080411d1a09641fc857d1a7201b4658803b1e1a09d42eb8d7502d2007a01acb0f14d22b3c0348741095a00d2022c23904760ed2020cab7161e2c2c1c68741159e05e40348a69011e0a1c0858605006b020c0ff403380222c2c0018007071a0094580878e804b2c3c1368acf0e821fbc32481e514d201943b7810b06fe17e4302866d016602ac09e864300fa28744834011800600ec585803f1b6a001c0698b01196200442b78b0f0bba036406b85d714d20a3c79f80251a4e0924062820c804b38f464e823d0afa03dc175839b040a35d43ad86e5055635fc5878f0d02ce05a472282fd01920c7400f40119b6a38f464e823d161605ec0698b010afa32c407b82eb0736081401f8421000600ec0038d8b023e0c4c3f7838d09361b941558b0f00ca080c3a0814f00a61814052805d1a4e059c13085b11c8a0bf40648011196236d438883b11aea004a008c0111e7e0c2c23a844b06b9007e78e81a714d22c2c2108ea11d9238f43f7849b0e822b3c05e801f1d1a097c1ad82450ce6127c1e48424803f192c55b81488023391417e8f1d161e3c347648b0b07ce18941ad83c90779000e5858b4d16120044585803f00062c0c012839100663cfc06c80d7003d00ce0198003161e2c0c44080e90042000c5818881002217740d38b0b01ae03640698cb100ce001c01980e90cda0e445878acd00763c3401f8db50c3e007c01a8ae507e100d65818881034e0d14585835b006a3cbc798870f079e18944fd86fb0102146201acb0307223a3471e8c9d047a2c1469d826905d60e6c1028d2502ee001417b86e5055609640038b0307223a3478e8ec91c7a0c4c728866f0e2a0f4c74a86e11cb239146ba83ec804b2c2c58080d280432c0c52b85fd012e13b410e804504c9000e5828011051600cc6da8e3d193a08f469d826905d60e6c102803b1e1a2c2c01f800702f61314069856f006a2c04658806d1aea175c2ee80d901ae15f407480b50eb60a3c72286e51e7e0bf41558315161e3c740108e8d048a000c74a871105ba349c2fe8a570356181c084815b0b9e39440008e59052e1b840e180610cda03843928a4100821e4429581e280073b240d38b0b07a60f3c00186f10a3212944c281150b050086325836102e209f431040119612001c0198ad10fde0d1458280631606019c44085fd14ae013458080e90cba19b40088f3f004a0654010851f09e6190c556856b01c600a4572881112f617dc41b8285036500460318067000e00cc0268b0101d219b45818a570bfa22043f783f31a762c1401d8f0d161600fc1ad8b0f1e3a05540248f2f1e6217744fe81a7054a004431284a5010326141e48510809b2c2c0694049993a34940bb8db51c7a08f413482eb0736081408f86e505563a3412c83131b163b24003804d160232c42be829b0b62391412283d31d2a01243884063960a2c2c01f80631e7e0c2c23a844b06b9018e764803b1e1a001c3f7803307e636d471e8c9d047a2c1469d826905d60e6c102811f0dca0aac7468259161605ec0698b010afa01b4658829b0b6209141fd819f1c8a0c4c6c5803f161e3c740aa814f0c3e394472c86e11d2a11542ec867b07a20f3435e83b11aea0cf2019cb0b169a00ec585803f00c6)) (q (ReplayFast.packedGroup 6 0xef41d883c90e22184403840099d92001458088990afa32c4210835b04be3a846da8e3d1b16327411e8b070626002c1028027001a3cfc74680030a8e0024693815f0af6098417581df0b620ccc7228245055600fc12c85d900222c045838005132e2264261803100c9004658789a3040605540fd849b014a0ef41e48611073e3aa474a8437076235d40094009960e142c31f8011161d001658580090006001410b8215002e2c1c581888109722c3c56680d3160203a4010868b160e019c3368b0314ae22042fe80030a8e142c015826a80132c2c7468db51c7a327411e8b051a7609a4175839b040a000c0028d750eb61b941558259042e085400b800d1e7e12e434580d31d4232746928b03160e019c71e8b01196215f4083850b01aa191431f82d50cda39141228135007e1d9416e87111d2a3aa476483f6800b073c0068017003a3b245838e8d1b6a38f464e823d160a34ec13482eb073608140ef86e5055609641898d8b1a4a05dc58180271e7e2c04658857d000a39442d88e45048a39641fd80911d2a11542ec81991aea00d41d88019079a00240aa8b0e80132c1c58080e91a4a00d41d880091e1a0fac78e400986ae002402880231e3d00ae043804700ee02b440b84ae803b003400b8b0314ae2c1c4408b05004e3cfc0018547003a26140e78b0b007a1a2c06e8729060e0afc12885cf00560b64303811503f208042c1401d96160034013801701a63cfc5838b01020e00f200bcb050006005c585821502f62d9c1ad84210b9e0b6c1178231046618f41e04017802e2c2c0694017803a36d45828c9d047a34ec13482eb03be1b9471e8e8d160e2c042be806d19620a6c2d882451c8a3b241cd8205055609641898d8b002e3c340068f3f009e01540aa83cf1e3e0f4c74a8437076235d4019401d803a009c5838b011d92005c7868e8d1b6a38f464e823d160a34ec13482eb073608140ef86e5055609642be806d19620a6c2d8824507f6003479f8e450626362c6ba803307621c4474a8455161e0d1400185471e3a17640cf8ad1078619ec7978f3107a227ec1e6805f04a5007658580d31b6a005c7868b07001a3cfc6ba8ec90029005e5828003002e2c2c10a817b16ce007411782310466181c0f785cf08420b6c0f440179b6a2c1464e823d1a7609a417581df0dca38f47468b070006151c0068b0b01a62c042be806d19620a6c2d882451c8a0c4c2628d8b1aea1b341d887111d2a1154054839b040a0aac12c83fb156a3b241ab8f3f0bba3c74014845d027e01046938881002d010671e861f04a5009e58380030a8e2c344cb8041004e1772020cb030112220431f82d8804f009c5858b0d132e000c2a38043061a0c1c04684b7015201040e740439616009c0698b0b0d162c1c5808519012901065838b0d132e2b94580889900d5009e58580d31d923c2c7468db51c7a327411e8b051a7609a4175839b040a2c2c013830d00060c1c25b81df0dca0aac12c8b071aea35fc2d8824507f6067c722800d00822c342a380a90626362c0bd8f3f00660ec412885cf0e2200ac74a860708aa07ac2ec814300c20eb412983cc804f17746da8c9d160a34ec2628b0b01a601b4580857d196202d40208e8d1c7a327411e8b051a7609a4175839b040a131403686d505ee1b941558259048a0fec7228d75160232c40068b0d0006151c7648b0b1e7e02a4345865d160e2c3455a851f01d215f44cb8a51193a146404288811746349c16e87111d2a115401386ef108a250c1ba40419b6a38f464e823d160a34ec13482eb073608142628ec916163c2c586800d1e7e3a346ba8d7f0eb62c3c78e80d30dca0a2403682ab03e6096418e8040804f3c2c586852d053a0772006c043004e00340228b0d0006087c11080ee8093197458380030a8e00041628b0f01ea011c4c2867107560ea2023ca57160e22042fe81d50c7e0282022cb0314ba2c1c10488810bfa000c10f8547147228b451b8b0b082e2c040838341130625ec2ee85cf0002014431f86b5020a0c1425084870549010e00680270006087c110821916d22c1c021844707b22c3c5828701082e2c02021c00d004e010c0018b0b01a62c0410c8b070e022c3a021c0270006087c585804308b6173a021c02700062da410f8221061206245868b0514a2003410c8b0b01a62c0432e8367160e151c02180df057a2c3c56b898f01e203d41528045008e260c4bd86710bba094412583ff05520cec03782fb01e60de41ed40478006151c583821903121974582821f04420c2415e8ad7161a29444c780f1008a17e401885cb0e7e28e41a6818b1205011607a849701ca17dc076404396160362006c0270006087c11080ef004e000c5b4807f160e2c340218b0d004e0d7c0018b6900fe2c1c10c821f04420c242a381891616003421085dd04a203642e78b01085e199414882db057a14645288037070a18c40e98b0f014a03d44c780f1092e03942db80ed1609010e083800d1601001e44c800700c9009e0138b0a80830f0c122803f9d42097c24f40278842009c586830b00061684069835d042217745808215007e0e345838519161e268c032403f804e000c58685a106ba2c1c10a830b084208442ee80d3160200bc0758b05036a11d4581850b0c7e19b40678155161d00ee119823103ed009e0138b050b420c2c0698b010842) (q (ReplayFast.packedGroup 5 0x2c0c23685dc800700140018262800b000c0028001160e086455b8547000e247c56884ae800f000c00280011616108410b821509720d6c332838b0ce60b6c2e740058006001c0028b0f160e0004325897f0a8e2c2c24885dd01a603641c68b0103f611ec361835f0442055c2e182db0855001e0008b07156e000c2a38b0f159e268c5508005161624e400489251246042c5878741160e192c4bf80030a8e067444c80070b0a160412d807280132c04069400580022c1c0018547000a086455b8009123e12bc5668b0e801300140018215161608c4119800f0b9d00165858003000a087c00582b30b9d001658580d30006151c5838001000a00345878ab70d22002478685a51d9217446da8f3f1aea0052004cbdb156e192c4628a5100121c8c2e589c9146627b41648845072900360008b07161e268c109400b80062c1c000864b161a2afc2a3800d087a2944005400d961a29444628997058e00242708b0e801325fc492802c800b2c1428e817b00060024110821f06120014583800300122c3452885470002192c55f843d0017078401c800a80132c14001800909fe2c2c0da802f0892173a004c001160e2adc325897f0006151c58688c5161e138411b8991124a248c3c78b0114a21a9c16381cd0529001627f834a80032c2c5a6800104c6000a000c00900060004006800516021834587400d8006002c0004009800a2c040068b050006000410c8221160e15042a78ad101d22c2c248822b00222c14580822b02f60022008cb0300ce022402481930013000c0008b0b092207842a6854f043e2c1c2a3868b0bba091c2e7851905660dc415e8b0d001208945288ab50152015c0de8902801b0004001800b8a9a15141af821f1616124421085cf0cca00dc1b84009961a294455a80a90195000600080059616034a000c00300120854580800b160e00141f780e9033a2c3c00f8acd161e29a45858b010bba173c00080e10e7a02dc05e895512b61bb2005cb0b00060024002835b08422c3c4d1803a80132c2c0698009000a2c040f34009800a002c585800901a5002e585800b001a2c1c581806708262c3a005cb0101a50026210835b04be3a846da8e3d1b16327411e8b070626002c1028005004e003479f8e8d0006151c58088991d9200244bd868b08720c1c2e780eb1aea02fc025811f0b620ccc7228245055600fc12c85d907f200446ba8b0111322c1c0068357132e00941618ae514a22c0444c8ea1160e0c4c6c583451e7e000c2a380130ec608343d2801a8027349c01a83b10e2219640148f1f0b02199c25081290f2e03ca008cb0f1346104c101815503f6126c69380a5006a) (ReplayFast.packedGroup 0 0x3c38b0b00022c243058b4c80032c240018b070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400600000800000200000000000004000a000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400600000800000200000000000004000a000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400600000800000200000000000004000a000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 85, 87, 102, 157, 183, 205, 206, 218, 235, 243] 0x808000400600000800000200000000000004000a000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
