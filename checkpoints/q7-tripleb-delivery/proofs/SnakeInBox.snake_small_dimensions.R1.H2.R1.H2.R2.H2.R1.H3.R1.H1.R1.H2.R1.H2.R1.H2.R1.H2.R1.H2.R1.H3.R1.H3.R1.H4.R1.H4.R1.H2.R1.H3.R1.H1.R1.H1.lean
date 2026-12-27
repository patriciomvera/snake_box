import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd619c31843) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xbcd722e2)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5)) (.fork (leaf 0x15623445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf45e1258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239454869)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12589a)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c2884f)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10d613424)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21a432849) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba1540e815)) (.fork (leaf 0x12e25449883) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x101dfc260)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10c177) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfbdf03de)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c428831) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdfdb836e)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1358ba)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123816)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x107607262)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xecdd2254)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x11a804)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x139842)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ca1b432825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf8dea25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc4087f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110619268)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac3184b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x122814)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x103e003fe)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1298a2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11c63126e)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a472865)) (.fork (leaf 0xe21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19222424809)) (.fork (leaf 0x16224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfedf63ea)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2ec5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11562326a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x124818)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba15426845)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10a60d418)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf05d9256)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xca18c22825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11d88a)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc3582f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdc5b124a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde1ac33863)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xba15422815) (leaf 0x10e615428)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xcdd94242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a62cc49883) (leaf 0x154878))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe75c738c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11a62d26e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc658523e)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12f82e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21d42a835) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xe0dba372)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de39c578a7)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11462126a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1b435865) (leaf 0x141852))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd55a3246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe214426849) (leaf 0x10960b414)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x18622c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee5d53a8)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb5d64234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfadee25c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdedb624c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de33c5788f)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11161b268)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd1d9c244)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda19416825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x185703604))) (.fork (.fork (leaf 0xe214427849) (leaf 0x105e04262)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xae12423843) (leaf 0xeadce252)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x11e635270)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d21a433865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xffdf83ee)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee19c2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe45c124e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x116e2626c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xd8daa248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x1762744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10c611266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023fc778df)) (.fork (leaf 0x19226444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf25dd256)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125e44274)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ca1a432863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbdd742e6)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc35867) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x20238440861)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x10de14426)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21a432849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10b139) (leaf 0x121892)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1541a815)) (.fork (leaf 0x1a625c49883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe6dc6250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13783e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ce19c31827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11f80e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfcdf225c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xf21d432855) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe05b9370)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da394568a5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x113e2026a)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21b43584d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd45a1246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x108e0a264)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e46c8b9)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeddd4254)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb4d62234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12163b272)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12e82c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3582f) (leaf 0x146685508))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e88d)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110e1a268)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf61ac3184b) (leaf 0x140850))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd0d9a244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1318b2)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021f43d875) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109145) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1388c0)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239452865)) (.fork (leaf 0xd219c32849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x120810)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xba1340e80d)) (.fork (leaf 0x16224446889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xff5f73ec)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xe3dc024e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc5d8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13683c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1da1b43584d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd7da8248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe15c27847)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x110a1f)) (.fork (leaf 0x19224444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb8d6a236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x125643274)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ca19431825) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbfd782ee)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x15a2444688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x145683504))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdcdb224a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e440879)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1348b8)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61b435863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xced96242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a2644a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe7dc838e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11b62f26e)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758723e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1322240c809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe5f525e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe25bd24e)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1622bc568ab)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x114e2226a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd5da4346)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x109e0c416)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x18624c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x104147) (leaf 0x12b826)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb6d66234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12363f272)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc357f2fc)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0xde19c2782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdf5b736c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3544e895)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x111e1c268)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd259d338)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xea1941a825)) (.fork (leaf 0x16e2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x106605262)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x149862))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12a824)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11f637270)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d21c434867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xcad8e240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde13c1780f)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x130830)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1288a0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c678c7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11762744c)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd9dac248)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xda1ac2684b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10ce12422)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11e23445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12c8a8)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbbd702de)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126e46274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xd619c31823) (leaf 0x128649276))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xbd5732e4)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x85)) (.fork (leaf 0x13623c45883) (leaf 0x14c868))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf4de2258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10a16d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdb5af24a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb215c2a853)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x10de14266)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca31452865)) (.fork (leaf 0xf21a432849) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x121812)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a2540e815)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43b859) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ce19c31847) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc4d82302)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe05b924c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11361f26a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x123896)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x13225c4a889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1328b4)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xed5d3254)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb4561234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ca19422825) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf95eb25a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdd5b3364)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x17a2b44e88d)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110619430)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x122894)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x131832)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x104a07) (leaf 0x1488e0))) (.fork (.fork (leaf 0x103145) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x138840)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239462865)) (.fork (leaf 0xf21a433865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc8589310)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224447889) (leaf 0x151872))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xff5f725e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x115623444)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x124898)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ae0e264)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf0dda256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb8569236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6785f)) (.fork (leaf 0x1ca19431845) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbf57723a)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5602c)) (.fork (leaf 0x13a2444688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3384f) (leaf 0x145683286))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdc5b1360)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c440871)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x134838)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xee15c1b817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6b8d3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11ae2e26e)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a472865)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc6d8623e)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12789e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c5b8a7)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x114621440)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c728c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd5da4246)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x109e0c264)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xeedd63aa)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb6565234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x122e3e272)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef25c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdf5b724c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17a2d44e895)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11161b434)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd1d9c336)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x10f195) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x105e04406)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb255d2b8)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x10915d) (leaf 0x11ee36270)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da39452865)) (.fork (leaf 0xe21a433849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xca58d240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1005f93f0)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x128820)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4728a9)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd95ab248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1922a444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12c828)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x126645274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ca1d432863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d80a)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x87)) (.fork (leaf 0x15626c45883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf5de4258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdbdb035e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xda1ac32863)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x10e615266)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xcd593242)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16626c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a859) (leaf 0x1478de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1378be)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x19e2444788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfcdf23e2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d4798b3)) (.fork (leaf 0xf21d432835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe0dba24c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x17e2dc578a7)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x113e2043e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21b43582d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x720dc1a833)) (.fork (leaf 0x1722644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10960b264)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee5d5254)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb5563234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1a433827) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744888d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12e8ac)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de39c678af)) (.fork (leaf 0xde1ac2782f) (leaf 0x144858))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3345688d)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x110e1a432)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd159b244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x105603262)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea5cd252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb155b2b4)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11de34270)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xd219c32829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x120890)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xda1341680d)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xffdf825e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe3dc037e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394668c5)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1368bc)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c64869)) (.fork (leaf 0xe21b42682d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd85a9248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xae15429813) (leaf 0x133836)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf1ddc256)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb956b236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x125643484)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ca1b432845) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc738cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdcdb2362)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023f44087d)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10fe18268)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac3184b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xcf597242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x129822)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728e3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11be3026e)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc758730c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x15222414809)) (.fork (leaf 0x14224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfedf625e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x114e22442)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1b43584d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd65a5348)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x20230440841)) (.fork (leaf 0x1722844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10a60d264)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12b8a6)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11b806)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639471863)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc3d802fe)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744680d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf025c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021c436851) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdfdb824c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1722dc4c897)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x111e1c436)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x106e06262)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb355f2bc)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11fe38270)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea39462865)) (.fork (leaf 0x1d21e434867) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xcb58f240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x340580a012223846010) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1308b0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe5dc4250)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x117e2826c)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x1da1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xde1ac2784b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10d613266)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023fc60881)) (.fork (leaf 0x13623445883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf3de0258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbc5712e0)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13b846)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bd27a7cee915e53d367748af09ddb3bb456d4f4b9dda2b627a4ceed15ad3d1e7768ad49e8b3bb45694f439e0e2b2a7a0cef314f53cfe7798a789e7b3bcc53b4f3b9de629d279cceff14b13be677c8a489e6f3be45234efb9df628ea777cefb14713c0e5158f031dde287279acf0314313cce48185589e6324141754f2f92020b42796c90102a53cae480804e9e53244c3ef89c50fc53c9e469871510b13c9604d8f2387ca0412790c9130f5620143ee4f1f921a18fc4cc863c9e3b244424782e7067d3c6e37e886b10953c6637e886b0e553c5e5ff8c011e2b1c5c17489109e272f847678be29e231e5c3cd89209e1f06bc4864f0d920a17740b34f0b922201641a38daf02113bae14c829f121a176c3484ee5921e0ca46d583309dcf242c30b89930c293bd61ba83ab05b20e92778ca51011a294a776cacf1d9a2b42774caed0bba2bba77bcadd12b62b7a77ecafb1daa2bf2784cabd15762a544aa8a969e0f3c1c5558ab89e0f3c1c7848ef314fa3c045378efd14be3be45278ef71dd23bb47788ef51dce3b946bc8d7713bd3b9677289ec9dcf3b9c4fd4ef59dea2812778cef114253bb67768a229dd33ba45194ef79dee2902784cef31e023bfc77c8efb15222a4c53f8a8114f629ac5368a6114b6292451d8f091dde3bac50d8a1d142e282c71e8a089e1328ac07d8a249e0f3bcc7808eff154e2aa454a8a971e0a2a3453d8a6d14b229444a18a529e0b2a5c54a8a7f12a22a02781cf03140e3b245044f039dd6282a779ca711da629ca780ceff1dfa297277fceff1e023bcc7778eeb145a28bc5138a1b143a285c5058e3b14113c0677d8a3c9dff3be45254efd9dfa3bec77b8a3e9dfb3be45264efb946a3b4451b4ef994863b2c5224ef79dd23bcc5184ee99dda3ba45104eed9de23bb45084ef19dea3bc45014ef59dea3bdc6bb8d7513b93bde77289ea9deb3b9c4fc4ef39dd23bbc50f4ee99dda3ba45074eed9de23bb45004ef19de23bcc6ba8d7313b53bce77289e89de33b9c4fb4eef9dd23bac5064ee99dda3ba44ff4eed9dda3bbc6b98d7113b13bbe77289e69ddb3b9c4fa4eeb9dd227f47758eed1ade35b44ea4eed9dca278a775cee713e13ba67748eeb1ae235bc4eb4eeb9dca2792774c9f31dcf24144f74ee592022782771c0091322002a770c009131e002a76fc009131a002a76ec0091316002a76dc009130a002a76cc00912de002a76bc0051262001a76ac005125e001a769c005125a001a768c0051256001a767c0011252000a766c001124e000a765c001124a000a764c0011246000a763c90712062472762c9051202246a761c903120e2462760c901120a245a75fc00b11fe002275ec8fb00153aee47c800a9d7323940054eb791c6002a75ac8e100153ace44f800a9d6320440054eaf901e002a756c80d00153aae39480069d531c9c0034ea78e4a001a752c723000d3a8e39080069d431c7c0034e9f8e3a001a74ec71b000d3a6e38c80069d331bcc0014e978de2000a74ac6ef00053a4e37680029d231bac0054e8f8dd2002a746c6e700153a2e372800a9d131b8c0054e878bde001a742c5ed000d3a0e2f580069d0317a40034e7f8bce001a73ec5e5000d39ee2f180069cf317840034e778bbe001a73ac5b3000539ce2d880029ce316bc0014e6f8ae2001a736c56f000d39ae2b680069cd315ac0034e678ad2001a732c567000d398e2b280069cc3158c0034e5f8a92000a72ec5470005396e2a280029cb3150c0014e578a82000a72ac53d000d394e29d80069ca314e40034e4f8a6e001a726c535000d392e29980069c9314c40034e478a5e001a722c5070005390e28280029c83140c0014e3f8a02000a71ec4ff000538ee27e80029c73001c27d80049c6f001c27c80049c6b001c27b80049c67001c27a80049c63001c27980049c5f001c27880049c5b000c27780009c57000c27680009c53000c27580009c4f000c27480009c4b000c27380009c47000c27280009c4313840044e1f89be002270ec4dd0011386e26d80089c33135c0044e1789aa002270ac4c90011384e26380089c2313140044e0f89860022706c4a10011382e24f80089c130fc40044e0787de0022702c3ed0011380e17d80049c030be40024dff85ee00126fec2f5000937ee17980049bf30bc40024df785de00126fac2bb000137ce15c80009be30adc0004def856a00026f6c2b3000137ae15880009bd30abc0004de7855a00026f2c2a90011378e15380089bc305f40024ddf82f600126eec1790009376e0bb80049bb305d40024dd782e600126eac1710009374e0b780049ba305b40024dcf82d600126e6c1390001372e09b80009b9304d40004dc7826600026e2c1310001370e05780049b8302b40024dbf815600126dec0a9000936ee05380049b7302940024db7814600126dac0a1000936ce04f80049b6301e40024daf80ee00126d6c075000936ae03980049b5301c40024da780de00126d2c06d0009368e03580049b4301a40024d9f805e00026cec02d0001366e01580009b3300a40004d97804e00026cac0250001364e0028023000d36460028021000d363e002801f000d3636002801d000d362e002801b000d36260028019000d361e00080170005361600080150005360e0008013000536060008011000535fe000800f000535f6000800d0005) (ReplayFast.packedGroup 6 0x3b0a74ccec31d27243c7498e990e89411e8198035006e00cc4848da7007236546cb8ec9208e40fc2e7890b0c86243c822810f07ca0fa4370891312221fd43978f1f0be622247fb901b0df23b0a80dc9130aee1ed43f24e959216190c2f985b70c2940fe01a890b006e243c444903f006a369c6cb8d950066242401c9033208e043c3708e21006e243c48583e507d2244448987f50e5e3f943a387811ef6409c74a8e651cc639842c786d10daa1b4c1318fe303de176c34b4e959d92365c0198039006e243c01a890b122224243fa872f0e8e1e047f28d7d209e3a5436886d50da63f8c13181ef0d2a1a9c490889d20353a56488890b1d2a3f127f1c8cd1fc5413e2a68fbc9cd324247368e690b1d409e48987f5204d411e6d38d971b2a40cc822890ca037243c397901b208d41364868fb512c23e1a825c8d51efa412642e89bd10c1411e7e68746a08b0a6408750438bf241062de85b4a07f40cc6d38d951b2e40da81ec457130e116a808c48f202140ee6958edd1a5940e64b58262a06f0a540874fc18e5e1f92804cc97076232627e4cd031a0a21dc43c8ec69f9f1b2c1498fc6a06736644a48dab1b2a40cc7d48fad1e2a40ac4888343013a369c6cb8ec91f9e25246ca8d971b4e40b27e7c89b206a3f3c48a5033a06600d46cb8033007240ac4858037121e3f246cb8d951b4e25248164fc99112245448789091f92244c39787470f02242c7f29009202a1b8404e8fc10da21b54369826303de3ad42e78f7b1cd23f5c34a4fc1813a242480490150dc2243c7e489130e5e3f042ed8fd8a06b1b840844fd7919a23447e64fc19cd23f02816c94702114026484890f1f92242c36585f5201e40244895033813a365c6cc89492056369c6d58d951d9204244a386e1206600dc48780351216222401a8da71b2e36540198909129240ac816890b0212251c370809d1fae1b54131891503de3f9a7ebc033007200dc487803512123f248158ec91fae244a819c9111f523eb41a1889b1e2a24547e7c5db11aa3f9c7e788589f97176c7e5503198e6320a7ebc9090b2215dc7eb502f99a23b6c66950239a8a408a816c033007200dc487803512163f0c4894fbf85320422815cd95129224346d38d9720553f5648787470efe3f547df502b85320422814c70b1d8d409e2be88ef0e5e1f82812c911092e0d0a7f9cff31a9d408e7f98d4ca0431eac3f1501f8e5e244280ec86910ce24827c9c5f30bae3e4a80dc8eb11f9406646788c91241405e4878ea71d521d0a80ac26512d20982809c90f1d363a743a1501187ea115a807c90b0c2639f43084e819d02242a806c85b13a6217a7f6cfed12153a067428e810c1d402e2e18ec6a01315f439785930e8e399c7bd50078cca16d2802c9130afa23bc3f15003872225cc1c950019216190c2db86189fff191431e4ffd921a125c7c34ffb9a0610e46824ff98ef626643bc4ff7921e1d144e087429feb1f244904ff39a923b7c6a54ff1921a18dc30086349fdf176c42c4fed9cee39e43074feb8cf219dc7614fe99efa22ba7f3c8d50bb61a3a7f2c90f0f06220c3a34eb59fb21a3c75a8fe391a224827f0c6750ce63b0a7dcc90b121e1d1c7dc87590eb6181430486389fbf244c3978fba9fbb176c4864fb5836e24327edc037121e00cc48489130fea00d44858da7007236546cb872f02121b8414c8fdb1f661d1c7da86050c123c7a7edcfd9122600dc487872f006624243fa8035121600e42c78e6d11123f0648787471f823f127ecc69913661a427ebc90b1d2a3f127eace6d1cfe3b1a7e9c635135a18da7d8cfb10c693f464888f1d1f520d0c78a889b11aa21643478fcf8cea3df27e6c7810f0624827e5c8d5112e1a3c33a86731efa3b0c38888589f931fd44894fc78daa3e3a7e2c90b0c2226b43074fc392121b2c7ce4fc19cfe3dea7dfc90b121e183c3a38e831ef53ade4d28e95921e16f4761872d0df21d127dcc9150b9e242c48787450e8e1e043c18f7b1f721b443698e950b0e248446686a711723adc2b94fbd8f6a19d42bb854a9f77244c3d588050fcd3ee648586110c3a183a7d9c6070c1a3c7a7dac90d1f6a3eca7dbc67111aa1a3a7dac7591f693ece4898ec91afe1f843f385770f663b0c33985f31f653ed6489890d1d9235fc7d886350eb61f843f385770f663b0c3398fb38d1e22ac2da4fb1922624342f989ad0c6e1d6c3f087e70aee3ebe3d98ec29f5b24447d4897706853eae448889512413ea61a389109f4f19c448a4fa59dbe132a7d1c29904d53e861ff8f9f9e4e24527cec9090fea15f42c84f9b87ea11727ccc30305fe3b027cbc90d02ca12447874f71860e3dc27cac8d70d1d3e4e76686690b7616d27c8c8c711613e3e0f1826a9f1b0ebc1d58ec49f170eb425983a09f1317cc7b74f87836224327c2cee311d6224c46788fc9f071dd44de87789f03245445b89cd11653dfe484808b04ea038a7bec82110463b0a7bdc7850efe3b1a7bcc8d312293dde2ca89089eeb200440389209ee716644844f71860a3b027b7c5d7104616d27b6c113022a3b127b5c86b10913da63bb89109ecf0d341a98ec49ecb35ac6bd4f139e262fb27b1cf1317d53d867898be89ebf3c4c5f34f5d9e262f9277ecefd160d3d6e77e8b049eb33bf45814f579dfa2c027aacefd15fd3ba67748af89ea73ba457b4f519dd2)) (q (ReplayFast.packedGroup 6 0x443e83687dea21b19440ef8ec722173b5c7625109978e0a7c5e2510797322e2c4b68b8ca20b31543c38c56a2070cb448751019212037c4a680dca1ff3b3c1ba90b2a1fb126444c8910a1f7243c1988935065937166e28f0ea1f3100c24890f4a1ef06d448650f588be25f422b4f0384e609a27a1c5150e893c1613d82629de724342ed8e689e03242c79f828303313bfe1a289109e0f3b242844f3f82a217244854f419b9a37cc7604eed821225240874ee9875a0ea448f4efd98aa0d9462b4ef792261f844e387dca1e343c477b8efd1dd23d2c5758eed1e823cfc7838eff1e023bcc5658acd1e0a3d0c5408a7f157a2aec5288a53018e16144844f4394b229b47a18a7f157603ac5304f4394f629a453c8a8f15462aac55a4f3f9e7e2a247a18f09153d3d067a18f091e822a8c55b8f0715993bde5848b12a1e32c9c59290f1162a3bdc58b50f19e962b9c7a98f5b1df72c245884f4b9e963bec77c8ab721e23d045524efb95923be45558ab29df343c45508a9f1e0a43ce79e8a84a1e33cf479f8a8a9e7b3cf487890f31df23bec8778f02a1e73bc452b50f1a1a6299a877ca251fa2289a876cbd31db22f52875cc0d1dae303a874c913183641b460e50e7998e0fa466250e5a1ca34744458d1aa1cb243c8728d1b111a3472872c90b1a3611fc68e50e39a76423c69c4f399ab63b846ae50e19ac63b8c6b24f419e7e2a3c7a090d31e0229aa79fcf3f21c23bc479c50e1a1a629a286fc9131f5e3b0c39b87dca1bb176c36d8696a1b7243424890d91f1a05740dd81b4a1b324340df80571f0d435e5c582411719435648a8fe11f5e22ba869ca61013a298a868cabb157a16942cf8ec6a19f313c6308c6318aa315c6248981187d3ede2ed86db1f6d4336041807ca1970dd41618394a19314442c850c792261fd4862c915122622bc3ef87351fc1408648987bd2041430e48787350fea144c3a250c1922a22dc45c87b31fc1374648681af1ba206c285fc90f0a3a42f63fa8ff6a1773b1c7698ec4a1730fec1628414a16f243c3fa890f0a3a1ccc3a250b5922a230c33188b6a1670b8418482bca16324543d3908aa15b1e2485650af8aaa19fa856c78d1d8d42ae1b88787121d42a6681843d1a09429e42589b9109942960f0891e9cf324347348e790c71428e1b9836b1d89428604a8ec4a13f245445789c9116d42766d98db7041d426e4888f671d8a01647d65099873a37ec1d15097921611cc0cd50958c26242a849c91107ca424602f833ea11f231448a508d83ca079c760508b9182204c45c508988ca11bc48f50878b2e2422842c9450425420e48581490376067a840c22b0292085283fc0e301d21b2c023890aa0fb3db4762804301d141ee254822f042141e6487846506d20cc27e8cfd100ca243283bc435086e3b1283ac0bb017a3b02839c46708e2247a838c911068a24ec1a4506f8f2a1e7c763506d8e760c34488506b9ece0caa834c7e31225419e1168ec4a0cb022c06f50638b42168c490506190da21a4433886b1d8e166c2ce8920a0bf340c4378d04a0bb244c3f289a30fcd416e107893f042539a631a890c9f67117c4bf84589d33200c40489209fa3019c29689109f63244c47787b50b021f727dcc81f08ad3fc62d385a912413f6e32d865712413f2e32c865f124140de4868911204a125c7fe833f035e37e481acdd11d893ebe3da8fae9b2f365c48a502b8e663b0a819d01910c53ad648987b31d693a4e489890f1d263ad639987de9b2f00d44858037121e22246cb8d951b4e3ad40198909006a242c819810d205640d47df809d006e243c01c8d891d9235f426889130fea40dc39787471f963f6c40487590eb63fc42e785d51ef6413c76187b31e5216247dc4fdb9f9600cc48490331b2e36546d38eb5021a04244a3902b122600dc48790370e5e1fd4268809d00723b243f3901b0fc23a4c2c48ec30baa3f6a800c9130aee1ed43ef4fcb9d9236546cc8dab006e40cc75a8d971b4e043408489472056027481a8033006a40dc7e584d100723efc800890f1212242c48987f509a23b24488872f0e8e1d643ad85db1f61400601980351b2e36546d38eb5021a40ac0848947206a027401b8dab00723b446cc8ec920023f2c7e85001921e242448987f512221cbc3f3901b20023a6281bcd971b2a369c75a810d205604244a39035013a36ac6cc8ec91fa3176c7e84fcb9f96414624790509d6b00d401b8eb5129240cc0198da700723b446ca8d971d92043c8229037053e13441f4890f1212244c3fa890d12160f94488872f0fce406c3d98ec30baa3ecc800c5d5121617cc488890f200239a47bd8ec70e963a6c7fc504792be06ca731c6a712413a56438887312413ad675a83e512213ad67648d971b2a00e46d38037006a00cc4849033129241144868eb51d2a243c26889130fea202c39787e720363a6275ac037121e00d44858ec91b2e365401c8da7006624248198949208a24340878eb51b2e36546d38949206d3ad637089130fea202c478872f1fca1d1c3f3901b0f023dec7498ec31fc217cc2ea8f1f0c8a39a43698eb51fc6267c34b4e69921239a47ec8e611cc6163a819cda71b2a365c8199047021941667bd8746a0af0d0c488505596862d62829cb8b04622e32828c2e70695412e2ec904aa08f411c48a503f913640f272cce591ce2) (q (ReplayFast.packedGroup 6 0x47948f48b7ca3cb47948f38b68a3cb3d148f28b5a9e8b3d347a28b449e9b43bc7a68b30a1df3d548778b1ca45b35fc6be8ec900be3e640184ecb9d9602ec04081f300f948ae1b9878b0f260dac85d510d8c96075c88650078bfa205c76685d70b7e401a825ce291c4a412a827cecb0aba413a821cecd103a19dc821522991ea16b2913c2a50489438e1f583da9e730fac16a50e587d6014279ec4d305d93d2e7a58f3ca1a73d2c55790d321ca2b0a7aacf4b1eaa3ce4558503ba076438a8f8d1f121c548966808d0ea44733fc68752219a02343290fccff1a1948766738cf4a437339c6795219996a3bba90bcc95194d48566498ca6a4273254652521199263292907cc731909483663a8c82a4173144632520998a63192903cc5118cd48166298c66a4073d1c61d4f1397623c4a900cbb31e2547fe5c48b9ca3fb2e1c5ce51fb97122e7a8fccb6116e543c68788b50a3ef43c45a74f3d955e3d527a5cf4b1e7a2a1a7a5ca8315393d966a98f649e9335447b24f539aa6355a7adcd511aad47d68fa8b389df747d459b50f1a3ea43c459d4f579eae2c7a8fad1f51df63d6c7a98f491e962ba28facf57164547ce7ab8b209ecb35547b24ff39a8e3fca871cd3721c544a669a9128a077346481d51f19a2e40ea79acd151e69439e6898f349ddf330c7774f3799823cda817ccbf205e439c665502fa05e335a884cc431e2f43a46164f4797fa3d1a7a7cbfb1e9d3d465fc8f50a1d72fd47ac50e99eba43a48758bf31e2e300a875d0eb182143a68748c1e9e272f0c7894f6397823d8a7b0cbbf1ec143b65dd8f5e9ebb47bc7ae90ed177244245e450eda1da2f5a8f7cba323db2e3c8f5cb7923d32d948f3cb5723cb2d047a2cb2d1e9b43bc58c4f559582434a877d0e521de3d547a68ae1157e3d12877cb09161543965568f3995062a6279dca171e75438650a8f3a9ecb3d948708f391ac143868708d689ecb3d948728f391abd43968708d66a07740ec69490e51a4140ee81d8d309e6b3cd469390e51a3d3cd681d8d2e9ddf3bbc8738cce9ddf40bc66d4f379e6e439c6664f37a05e3362778cef121ce3322778d02f19a93d1e7a38ef11e2e302a778d0eb18313d1e8748c269e9f3d3c7a38f1718113d1e8758c169e9f43a46124f519ea23d3c78b8c069e9f43ac60a4f51a1d2308a7accf591ea23c5c6024f51a1d6304a7acd0e918413c4e7898f5922122f427acd0ed17bd3d8e7b18f5922122f3a7acd0ed17b93d867b08f5922122f327acd0ed17b53d7e7af8f5922122f2a7acd0ed17b13d5e7ab8f591e922b947a84f5796122c3a869d0d31eae3d3c7a38ae2a1a72c245864f3b9e76434c7788f371dde3cd487751e38a3e3be448451e19a4643f46924fd5903a16fc33491749cdb39b47ea51df84ea09cc13c90c912154776478845aa3b73b340af813aa3b309cc0a78212a3af3b3c39b87110de94756765854f0a9542ce76790b2a3a73b341fc8145027542161158149210a4202820cecd20814186765809900f9422e8458914a0c7219c434906320c14746765808106ee01f28e7cecd02c204ea7d0c3f51f413f1e3658fc69f7b3b2c7de4eeb852a3baa80bc2751f1d3c6676b8f189edf3b347b74f899d9a3e22879cea7121e3aa487990169dbb122c76e843b06b2128a8e6c3a312f20e92866c0c11d96025c1bb81ed2199472e1d38949074147264848593133a3dca8e3c90b0336255c0ce502da05a04327c9c8231f253fe67fc8910a38b3b4c05851c38c7e24328e0c63b121946fe31e890ca37b186448551bb9d9e1bd28dccedd114146de3b989109dc33b8426c51b581c624228d9c591121146c62c989089f0b20247c251af9d9e0af28d6ced10a7d46ae3a6890ea3531d2c4874f839f0624428d3c77b122146963ba8910a3471f9c48951a18fbe244a8cfc7e112254676766813a9db73b6c1f9519b9daa17c28cccecb00f9465e0738908a32b037c484519381c224228c8c0e51211463e194890ea31b3b24018518b836624328c4c7e51225461e76b82fca30b3b540bf51839dba128a8c0c1a1121545fe0cd890aa2fb3b4403d517b832e242a8bcc19d121545de0cf890aa2eb3b342da51739db20aaa8b8c7dd122545be1a08910a2db0cc4487516b865e243a8b4c32b121d459e30a890aa2cb183c48551638c2e242a8b0c743121d457e308890aa2bb1d14487515b9dc223da8acc749121d455e1a48910a2ab0cfc4885153916624528a8c8b71229453e77188fca29b22bc48a514b917224528a4c8b51229451e4588914a28b3b2c2a551439dc6138a879c9c30e913be60258049121e148c4854f499e923be45628f09158e2aac5578a9b21e629fc0628a809df32aac77c514183c60a54136513f8332242a89ec9130fe215f4794513b86120c2c7605139921a057c787513792261f744e19068a26b24340ad81bb1f6944ce59e8649167d44c61fe8ec0a25f3b8c26784e2a25b3b24398852b0a1144ae6d78ec4a1df43bc5144ef99df22aca871d0e31a7d44a68718d3c9de33bc452a50d3a1a62992893c90f008a36c419551258c6e2432891c747121d4486108895d0429447e0a68de10425447662a835518ad446e5c5869b1719446664b87c51931445e5c586a11719445648987f51d6a1f7c39a8ec2a2271d343a588890a42242c0248908a223243c1948dff0655) (ReplayFast.packedGroup 6 0x40ea79ad1e11e69439e8f090e6a43b438490e521ba1c2486a79bd2f91e6d3bbe97c8cb71ddd4f368708ce2a797438467253c98aea15e476153c78ffa456a9e2c909022a01048cb53c382c6467280bc295202d4f0689f8da922ed4efe3e687cb22954ef676392770e16217a9ddd38f1db6247a9dcc90b04f644fa9dbc89908ad46468c8893323694ed624881611e1d4ece46a933791824cda9d8c90b237a269484a522b98aa48ac62b53af971608fc5c653ad87660ee448f53ab811612bc1c553a9922a19c446b914ca74f23542ed8696a1a731dc80490d2a74b49dc4099048a747204c93b884ca7430a4c134539fa0be34229cec6ff1d8d4d7e681935f1a094e6e14a80b704cd4e6697d8f3b1e9a41547a2913316554e5e3f8857b23414e56239939388b2262422d539184f609aa9c7c34f06a2247a9c6c8050fd14e2e39a93898fde46828c9c909232624fc8c8538788e611729c2c909008e0f3c8325383921a0a4c9c0c16521ed4c2e257930aa6ff0a4c135537d988224446308c6326f744746249379985230ca9bbcb3d26321964485537598ba317c88e8c29246943c67f9912920464dba9b6d0490e2a40744498858a6e71cb43988ec2a3ef3cec8fb937316524dc49b690f0a6e73bec8785371a6322c52870ccdd1032337a79dcadd1e7e2b7a97dd2fb1e76478c87052fb92164bec79d93251212148487052fb921e43840268f3aa5c74b8c97d890ea5f332ec65c92f9268624229b7cd591ec94db67ab91f4a6d7123c2305369921202f413d803b23294d9e8998b16a6cb242c01d846d26c7053c89f536180aa365c8c6535f910221fc763535d87920f4c48f52678376499a98dd31b254e3b129adc2df0756472a9accabd02362aea750cea110c14d5e05f91a0a6ab017c9a9c03b23194d469249188a50f243c76392870dfa3aa48d5534f921e46a48d58521111644fa9a6c71510c94d2e14c9014a693448c751915ca68f14848c6534585c646ba9a1c7ff07a2243a9a0c03f23193b2e04c8eca9fa73f4c48652e7811e4b9a750cea110b14cfe13d8264a67b11b422c533b8532243299cc90f1ef63b1c37e91aaa66f204c8a952f5a5ea46aa99ac35b1d894cce231891ea663190c7634ffb9a12342c7fd8cf719f14c2e045930aa65f2cf40e88b3ea65b177434b532b97161a945c65329a2662cac7af532788f212ac77050d398f63c266458c9c9e973d2c78490d2a64b438477c8f3aa6473174990cc3318914c7e59e8655167d4c768da8da723294c6e04383af20054c6659e81c3167d4c5e64b83bd19314c564858ec524b601049545313921a17444308e85237d4c463548ec69c93243477985db1c914c3e59e8651167d4c365b18b6aa617053c106530985320992983cb8b0d522e32982c12d1d894c0e0f881f31d814c061478264a5ff07ac0f68ec0a34b24448d289bb1ed14bf659e864b167d4bee5f7870317e14be665c83d519754b5e21992d6a5ef37a47604e499c9246fa97ac99723514bce8ba8ec2a5e3126c8a152ef85320412976cc7f25d7323c65052e99caa392c8e152e780fe4662972cca119614b8e5f782cf17e14b8614c8260a5bf24447bd8ec70e12469a96eccef25b733ec68452d9a3e2439c7f991291eb6408c7a452d78862247a96ac29b123d4b4e2f985f71d854b465b58b7ea59f124422b52cd9212243c28c9123257e394c4cd9086a597143c7834e7b9d0e39ec34b4e4fa2ba393c8d552c988da3eca963c90f0a3a22248ae52c5892e115a961c6cb25554b0614a8104a57f394c72791b0a57b1e443c78920a57749dc94352b9a1fa116a95bc7ed0ff2407295ad0fd092e46da959c90f08e6011c8c752b19d864a8478352af89764532956c6c7255717d436052a9921645fc4ac9180a54f0b2c1d58394a49b3dec351924ca54b243444b8ef2a547144c78352a18bfe17f476151c99212418c93b851723914a7e37b870523754a76149826ca53717ec2fc8ec2a5331454783529787f20fdc760529580764192949c143252305848ce528f82864672946ced51f194a2e2fc9040a5133b1c7bd870b234d4a1e427884d0dfa17147635285909a3a9c4235283902a205c76152818df246ea93fc69913561a52936c81524d949f625e914ca4f707140e58f8ca4f33b0484691daa4ef21ac4368ec6a4eb20644619146a4e7242c0df8045238d49c64a28392a08f24348238f86a4df423c8a3526d8df6475a898c3fb22614196484828320c949ae16191aea4d30b948d75267829645da932c2c5235d498e0dd81bf1f1949860af919ca4bf242c23d925d829e44fa92dc1bb037e3b1292cc08b0719495e485828324ab050c89f5253807a4632928c99512123be4924808b2329493e40d881d1d8549367e6869d1ef5492e40d870f237549261e887f7121d491e8048ca0a48b08fc10552439212465c4a09192a48311ac180845c9de3338465e8ef0a47f326c655523d98f2323291dcc79191148e662c8c6ca46f43a46225235985e3112875cc2f189543b687690eaa4672e445d2523197222eaa917d1e516f5479e5b38b7aa3df2d9c5c04f459e8a2d62877d0ef16693d7658d8b349eb343bc5974f5f96362cba884cf172212316a78bd0e91e2e311a874d0e91ebe3d647ae8bf6a1d343a46184f5fa3da3d7c8f78bbca3db47ac8f68ba6a3d747a48f58b92a3d3)))) (q (q (ReplayFast.packedGroup 6 0x15847de552189a24522a8fc8d3229554760868953020d546e485851d11123f12a8cc8ef2831545e4639148aa2b235c8a455138802100c76055118cce451aa87d2a10d8154367f093b2aa1714648d4550991822452a83cecd29d554162be95038db619c49615501922a1e8c4699336a9ff245440c88d31f014176489918920ba09942bf80bf121153f67b894fb88d611629a2c401268953e66588f36a9ef01848c654f588fa3b82a79c27704de247aa78c86b0e1a2172a77cea11d8d53b613a8210a08b017482254eb8182030c76054e98e024b1aa73c10b12720432a72d2f92435538e77c9196a9c30f1c48f54df985630caa65c0b526a55326a6494cb123d53767a693cf20aa4c6459454db8fe241a2a6cc10b1276043a6d9cdb31b6e0842797d4511e5d535e64e94d5a79a32b481754ad860252b488754d3967a3f2c59f54d1967a074c59f4fbf80c63efa6dfcdbd1b8608426dccdb91b7e0842a67c9091eee264c84353318c8e4cc2a66d2490fe21fd41c582cd121d4e7e337866d1d854dbe55e811f157548966748ceb19fa48948f88ff326de408c894939f21cd52f66dc94bca5cb323c9728f36a99731548558c56a993315c62a835f06de531e4889105121d531662a898118ad43861af8363123d42ae8558363122148fe91f90e0a9874c7c91554c192265064815c735205552fe031890ca97b36fc107546ba8d62432a5dc90b230224dc8bb54b98236167c48454b78d2a269c3494f559eaa15fc5408aab1e953d564848a9701722a047aa5191a3222422701ce031d8952d61068dbb042552ce5bb911b16fe2e52a58c909152e3d529bed203175a482c7b190311e9e484461b92f9189a486c630921f18e247c463f8ff3191e4dbc6509023196244a479b90e725bb4f2c96e50cfa19e4df2a54d4a91225505e489857f282d52be4898f2113423eeaa56c7ef121d52ae0df81a2a953468c4d09170a94f201448850678456419aa52c909016e3dfaa51c5610cea3e52a50c7a90f5a3b0aa4fcd7d060e00f4a46549d807a463a999c4692665441e5cd910716ee2dfa974d12326924ba4763538b92261fbc3d3938b29373ad4761549984d2253c13054979026525693b8860a927244477f897520ad5246170837524c9422e469908aa91f030c8c6538992261e9c9c45269880249a2a46cec120ea4632a45c52b291317dca43c5111e0d521699593071d8d520e21f891ea90317dc896547f92121fd428e91b0a8fb244c3d387f1234151d60609474a8f7097c5d05479921609ec8bf54239226508c8b85477921e440c4b89168a8eb025c8cc5473816602d476051278796247a888d111224e3b12a38d24920d151be9e58ceea8db0b9c8e5546b892e3c3aa34c08b28b1519e4898eb523421cd47f55465858e3b12a24c8c12891518e4b88390a8c3125c920545f8b061604761545d85965132a2dc105129a041aa2cd2490fde0e42a2bcf3f1089515678a91caa8a70e8c4ba83a0a8a30b3c381890ea89f45dc9e09034a89b0e544a0838ea8970b2c7625449879e022c1c8544787ca2442a22c0632049510e92491a0a8833c54173943f90c626a442e5415921a5054a1ec911121a016c24b90571b623ff2816c059205950ee4608813286950e63658143121550c64858473286150de82b8fa921fa3c5442c54359092269442754338ce2235445d5431808e44fa835c90f060241aaa17c0590219464e0219192a85b027404d8fb6a7df0f949f7542b828e08329f7d3ef073a02747db51bb8e2646eaa14c4891dd1509e46188baa84b244c790880528471ce486f54219e522442a0fc81b28255076486918b127243daa0cd4191225506e0a18283041950662be94178fea4682a0ac063206d4ace48783cf2565504e3999280a8230d8448f540f83b20774774540d912e3c9aa05d2490fde0e32a04c29f0d2d501e08b91729f87242428e8fc2a80b15f408a8908a807026c083540182b246729ffc14b086e10529fec391072a020c1618ec0a7f702241c84db5821236d408253f98b063eba9fbcc3f1222317462f9105185648d29fac8d522994fce089809302154fc659e8b3f03ae077c76253ef87ca4fb604d839ca4e30dd4161927121954fae89f8dd722fd4fa648a88d521814f9e07b80f123994f96489872f0fea467a9f1c20d1bb208429f0c90f058e45b29efc1170232247a9eec13f02b246729edc37505ca49aa8e8c09923a14f662689146a7af36fc6dc820aa7ab242c0a790e9807e44fa7f4c91511aa3fa2778c3cf07aa244c82e872f121d3d569ac8f54a5b34b641c5521981164eac25792d993060e327a2d24907d2468a7acced51d8d4c9692792809e773cec5948909264a2a5c7ac890d20aa4d9c7a251e1a3c24b6297cd2f92431438687092f91de140be97c902ea3e73cec8f950eda5c643b297dcf3b25c64bec8748c4a9ea34b8c7a851eb9e764bec8f58baa9e9f4b8c7a75203a5c6480a77dcf3b1df53d5e79d8f56a1df4bec79d90eea3eb3cec8fa4f179e764b8c97d8f16a46f4bec79d92e3246d48be79d92fb245d47a679d92fb23d1442697d8f3b25c6442463653d3a5f63cec7ac51ed9e764bec8f653d1a5f63cec8f58ba4a79f3cec97d8f449e9b3cec97d8f4c9eab3cec97d8f549e973cec97d8f4aa3cb3cec97d91e5170147e68fb91f8a3e347848f8503ba3c2) (q (ReplayFast.packedGroup 6 0x1c346438e9d1d361c1c78a86710cc63f840f7891316c62d4c8fc8ec9174255f462b8d11188224445bb8e331c6e3f2467b94b118ae585c4888e331c6e3f2467b961b12220c046548b531eaa47cc90e8b5f16c647e4abe8d11188223c4124952d1a661e9c63b90711d9212bc920913101061034106507199d250d4424884f2aae3cfcad88b5d227e41c49be561b86025844485903d2869585eb0a80b7121152c6a5883012c2e11ac22e90cd2261585e488830114fe2d4c6888c41286a2124427890b1e7e56c4139913f1e8e54cc6548d3318ee58648389616a96329fc5b18b5323f22e84abe8c571852585448494b12c36022c13a8ec9216656fc0a390cd1d81586ea1a890b1e0a23c4a998ca91a6631dcb0b561995563d2ab0bd1f3243a2d7c674943526fa555c5ae507198560c848385615921e144c39a87f52351584e7198e3724ed5846239845aac1f54a43569534ac1b217c4df8860ac1704841b68edaac130b3490c5607a10e3ddca67804d2a5244fab02c90b007644fab01cfd10219580677c8047235157fe48481152bb54fb625c93ecabf715ec951544ba8963e34afd8ec4abfb0ebc04991ccabf741dc8c355f998aa428c62b55f7813657b2afacf61172a2ea27accc551eb2315aaf9c3751d8157c66ee8ec4abdf242c02291c71b4636b4a8e55ed873a260c1cf4f8f84e63e3a869d0d329a957ae7c6935b0746024c7624dbd871a36f41ca4f61a3ea3d82876d1f521d93d8e8fa8f62a40347d49004f13a3ea3c4a78bd1f51e2d48de8fa9236a21347d488455e99d8a3e341638392abcf423c8a555e581260e927edcfdb22c9578e1ba95e185b246baaefc29304c1577602e918cabb724240209242abb317547ea4e87aaba4a147438ec6a6fb47d45b891ff17063c4c986937cabaf0fd4236845cabab059421755d389764542ae8c2732539573e48795b108da4d24ae6c51d1215572e7d78ecd292157264e69188a5bb125c81e520d9866313c867920518e2483463f9211191e5394650921f29f24b748f050cf989e433aae3c3791e513e4648a87a71f214bbe03192eeab8b053c13992ff01060832ae1c91511de1eac8a65119a232321a986cb99220e446c98655c180c63bb2a04c26520725022adfc4af041956f684788c3041956eead8846b214d56e62398458ab6f2cf432e8b3eab6b31543c98c56ab3317d4acc8458ab671ce429591b6ab6311d4445890eab5f21644e7885aab5b315462b8efd2669470e8e191bf1fa243f48aa55ab853e528aad4c6c30d9a2482ad3c91311de389471185832849569676b8ec6ab47021407455a1891e10baacfc22b042556762398fb2ab37389471485f30b7a1754abc559988e6242aacbc8ef28653f0648988051f8156561178229123d564e488915712763bfaac8c6690cd63b0aac7cc5520de315aac6c6432335562e488849d00c64552ac4c0b71211449e1eb9126ab0f52d488f8ec4ab0b17648ba558386f24532ac0c90d05263e5a8facbb72a522ed290ed21d23ea55fc59951f5a3ea2d2aabfcb3d167e2cac4b28b28aafb31ac1bc8c68aaf715e49515579a49e4bcaabbc845139e211aabace511d8d55ce84788c1072139d687e84569cbb397473a8ec2aae31e1c1ad8910aadf423c8a853c383ca100c9e1556d81160a0c1068967041555ae4858ef905064602ab4cda31b424602928c90f22b249448d55567a1fa123c4305565922a204ca964dfb9bee37ec1c955638fde4924a2c8e010719558639a92caaabf24241e780472201557642489b71099556e0e081bd123d55667629067011236ce6dc8dbf1b664712aabcb171eba242c5a38b4926322ca47af5039a0720992aaac6df101223648a75553922603147d79170a53b078c94e5551993a327c88c8c872475553e13a907504c53fd63e38ff4a2c7242c32185c322c554de78392a32a6d55363d38912aa97023484355498da24072aa3c90f0df24b1a9cec8c124ee4e8ca1d85c3273955161099543928a0852a99c7a72a6555060448ec4aa7f071c0e78f8caa7b2e2c11d8b8caa770e4c4a28394aa7312b47705537809a243aa9ac26312a609a2a99c8c12a5947ee87e903ca3ff47fc8fd8b8b171a2e0c4b68b76aa630de489b552fa362399c8d9552d922a451c4d9914a9e8f13444778262a39f051c8e74f5198aa315c88e879d121d50a624a9428a7973ba448f84a9071d4be697c93ca9ddf3bbc9e5521b9dde486a7b0cf611ea13bee77d8b4aa43b47d45a653cba7964872971d3cb19e140be8178c9b195d3d3e7a792e31e8e30f2a95cf4f18714f367a78c36a05f40bc9e64f3799663cdaa94c28712160a2c36a8908a86f3eb4a1b5289a512244281bd0491222218442e889b1e2a0cfaa1ed43d206d519e4da9466a64b38ac9925527922a07bc9fa5491a2763b048989490a4b312bc92c5449a11e5122a00c13d2801499e933890a9b2b03f46ca80f524854d5605a9354a72f4e5c4895337a66e24529d9d3b31229492e3d7924aaa4b245446088131161494e1839252a9070fdc1729264a227444c487534586124d12a65c05d29954f6e182840127b53d663c590a30f263d62a0fc7b3283d520628a9480a153340c68290a9290542ce1fd8375058a42ca948c4032521548e05e9352a64f0f34993526d8f4a49b2799c08d1e654dde9bb8b3e9ebb47cc7ae4fbd8aa6) (ReplayFast.packedGroup 6 0x4c8e6208911121e30ac88e9322ad1f0c6c8e3568da7a65a1ab45c52b1e0d3cd679a90f0ad070334b4153a183c64e82b44d3171d8a325c1db8c98ad0f41549b38ea6a6eb31044888c3518924dd2b42ce331c6e59cab41c0cb227d5a067188e352ce559fe0a18ec0a74738c471a85c5274559f632586511d8d59ee0a193c2acf31bec9255677aa521b2cb295675971642045c65673a4ee218c824870b0ba63b1ab38c143233959be2e99048acdb3b4c76352fb8bb24102b2fcf15073d421ea6790870a4244fa6cbcd972cbd537691b9238a41b15ec28991b2ac6b017ca474eab8f163b1a980c271260154de2959536a04717748245129a252408ab17d62f1d5555f6abe963524193a9eb178ea729b94896b1a92249e773a9cb178f3aa73358bc7539398a3c358d48f05239aafa48e28fad62f1d4e47d497d51eb9d4e58bc8f5520faafa483a818d57d206143be75390eea46f3a9cb179236a45f3a9cb17922ea3d33a9cb1791e8a7a73a9c9e951ed9d4e58bc8f653d19d4e58bc9e853cf9d4e58bc9e74f4d9d4e3d327a5cea71e954156b179054a3cb58bc75391e4a3f358bc8fc51f7ac5e47dc5b08b749fe758d47f95023ac6a408ab35d57d18dd59a6b178b5eaccf58bc5ae5665aafa31c2b31c27f037a45dab30c71510c5597e029918cacbb1744436960cacb700fc91656598122041ab2bc145233944260ab919c9e2f58bcabe8ea71e2e48e4b1b9108a1e358d481d90f0acab414c5bb565392160524a5d8ddd04255946847808b25b1593e5cb8b6323cd593604595bcac9758bc75393d320aa4dc49e75649846e247ab23d13b202148c69188f60aa2324544619510ac8b3f447875643828e56fab20c3790f4e0e4ab1fd14913a2560ab1ec2e5074158ee6ee8214aa2f24543d39516ac73053cadf5637987e531462056359a82237c6a1562d970a441aa22d445122154fe93d953f1dd158c648a908f24de274c8a45081847e08ec762562f96a607bc5aa532788e61162801d0031225589609185aaab9f048c0834e5f9fa214aca495591808a0d4ca3b506b808a41aa9cdc6210c4a3a827b5d46f19f5584e39b87391d85400e8018914a31f41848c7549d879e5272b19cf8d071d400e74d90032c66584c0f486632c523dac8a588ef11e24e6c48496150fea564472f962b2b9e1ccc7f04e5f9dae397aac8c88b22c21474485846d23f54e6e13a939aa3f721ac4274e5f9216397c8fd4f6b9d3658cc33196131ed6564479f886b11122142ac8ce9b2c263a7cb1490030cc658cc7b5959110d63c644448f150e0e21448a5962b03d2589404582752b7d589647889112c560c0423581e912121fd428e874f0e6a1f6c72c91b32a5211644788911060211ac2579625041a084c9938353010644c48ee80550926121c7d483dd2b295646b148e9f0e163c627b5c1e91dae242c72f847323f747ec48556338cc6584c0f48e9b1dae243cb198f6b2c5621ac79f890b109e11fc8fdc27327823da684294ecac67400cb148e9b2c6624447b491d71fc158ceb1988f1121e0c048fd85db1d4148ce91990ecac67400c8a556259dae419caac9625042541868f1804d1215400e33190029d9715ec3fa8735233d400e80196131d363b2cb1586732c5211ac7d78f69060241842ed8ea0a91715ec39c948a9ce344c422c50619d9212bc1bc81e921fa1174898808320c21034106824923f53b2e74d890b2006584c139890b08e6397c0f48ed7210a4f04a764f699222225c38587390a563da2a76d0671d8a022410a5003a00653b41d783790f6658a4b098e9b1d9639c433496332b2139c648787a703d23b5c04582751ce258bc3fa9249210258acadf91212432051c83382c520ea4c72840c2750116242c98590811ed63e344358f3f109e56c49e0562f921e46ac8d495b11df2265cb1793b8ac5721aca1a562f9216397e79f814f1ed5400e3d996291d362424b0a8fe0ab9f243c8d591a92b9e14844cb890b029e09cc89f54ed81163a6cb09890f1ce21e9c1bc962903d23b5ca76890f20060f548d591a92b623be44cb93b9029e242aa76cf6b10d63cfc13a884f286a56c448593b9008219eca765633ac66243c39a8ec90f660de472f81e91dae44c4b1792d31c7e390c48591a908da1f2c7c194912c5605140209631233958be48787350f660de4b17890f0e6a14548d48295016e1f44b168faf0fa25202b16d29912223f44792562f921611b4b17890b08da1cd43d983790fa21f2cb168ef91c7658ac7c1562fa352580471d962b1222225cb1756338cf63daab18c1571d8958be3858f68ac5b1cd48968f0712223f4414a80b71e49572e1d2894b074d53b683382149ce31ecc1bc81e91dae41b4397873512223ebcac88ecd1ce23dac2578ecb216653b4ae5907526c2419ab15c90b03d209ec76593b926160514ac88ec9292158a674e8ea9287d589e180906d2546243a755cea72266242c9f8936f29b93a7e74f8eab287d404e809943eac130f3cb0456259c6e38cc79f814d24ee2122b11c149034558867538aab26b23d32b0fd5b108b5587648883e500c6244424b830122a94df60a391daa0e31cbc83692c512215866b0c8ea794fe03145404e9b9d363a9ca1f561ba79a3132b0bc14f2ad93f261c083a6ac27350c2ed8ea1112e43f4b09943f1f922452a58cf67046a4e3a7e4ce9f1932))) (q (ReplayFast.packedGroup 6 0x5a7abc9c8d5121a176c7f393a71c9239ee7328e7aaf23053c8bb578fa60e5e369d796e8af1756b4769958ea773242c236814f277148966749669191e4854a729224af133dc4adc57879222310488e9704af0b0a7c80a57838ce2454a8a7c80711b61b7c8a75781a0da1cbc9ca890eaeff15ec927536385064d8a73dc8611d4239ec763577d95563c5abbdd2ff2a9d5de67708ee8aeef09cc97f9534aeeb2aacb77577388da053c2578414aee3493ca964f65a90a3b44b3a4ff39fe63d92bb7c09302194a3ebab9276aed3242cbb4928eae235c4455e576da23648c2bb5c52b2af53cde64e8f36aed3050c0d39176ae8f02dcba35767ad523cda8edc14323b55d9699590d0aec754ac62651a58082471a976cc6125d95c3eb87958eaea35d4448652df92223dec96f852923494bce95092f2aec34a0ca098ec2aebf3cfcbaed08104155d6e4609596addf2ddc5b18b29162e2a54b0c8f5f12125bbc4864ff1957a3fc455d5759ab6211cc86157578aae1f0c3dd4f4f84e60832b8ed4e52e395bbeb7791e71e9d5d568379160aea731044888c35271e3124614911d2dc95d469508ec30a561b6c779574f91aa56ba9decf6327993d262ed8ea0acc3234cb304f5b9eb63d22b9dc5db2e755a16b4293bcae9b584c4885715a9d65c52ba5c28124853d3e919932b275e3d3cba4cabd157643440918ed72ce95d1e13d9714ae8b3d2c7af5743989a5d066309668ae7f30a49c755d98b02517c95095d8ab2f204cacb573d87924642b9dc8dd0e2a56ba8bec05922f95c065b18b6b23de5c02b9cc90b05060824a18573799223282907cb3d03b62cfa9c7d0eb2dca59ac8828c4124694f465b191e9246659549e854b1a96208cc9c7564997162e3486b96489e9f2c5c485923327a24c1cb74d6e9167959f659e967d167d489663d9224ab8b36146be95c4ab3738b4339959aa39f0fe40f591cea93f36046bf949ea40348047a74f139e263d3a901d20124053d4e78992029fe73fcc7a94f5b9fe63d6ab32d665241d5cd6b328c80acd3599463f4efb9df659a290ed21d2cd13d8e5d78f62accf2d24b335087a10e24228e1cf1f23855cce3979416ac4f15ecb13507faa5241fab55d6ab121548369068908ab235644487549da93a243ab31d663121558feb1f8914ae63201448883e900c6415aad9d5b31221555644e9554aa6754cc48a53259c4e4c92b97c81924dd5a9e05a96a6ac1f07bcb0755fb8e6a57ea765cecb1225578e15f95e2a803100ca0053b5a76a2432b96c66d102e1764945548386ea520a796cf3f1e5939767228e5cae57010408a81bf00ae45f2816c11520594b2e29292caa1db0b5c8d753d1a7a243b2912cca119164892b94c6cf0d8a4072878d4e5194243c2b2cc11f2cb15c9e36d86610d815a3e18c968e9ec32e5491851eba3d63d82b92cfd102095c8e2bb857b1d855c864888f671d8a0b5c7d4571f9c863b0a7eac5d71fa95c76a7c92db99ee33a482f92daae3741548f75719900a56ca745ce8b12414bb6b3292ed29f13c267848f36a2f345dc4999178aaaf555cb33566b98be59aab63d11b17294c8e99196c6ae2f2af40918abaacb7030cb2d5715853209b2b89c52923595c4655d96b5824a5ad2723ce511c8e4492b87ced52b5948de8689236ae1b21ac3858862a77b38e47198e3727795c2e9718cfaac5f0a5479256ef952a2c5cb7790551dae58bab84cc2b121e2444620911d2d3d3aae62a8c572b6a3aaab83cb171216243459593192dc14fde83a8f04a98b59aca6293f6ae0b3124b725703852a3e3ab80d4b320a62e52b7fcc9719320ed41dd891eadfb3b5476256fb80824602b7ccbad1ec55bde681886f1a09380e6d88e02adeb2d1cb3356f3a61e5212b78c41708295bbe54a8909162e242c82a8ea72ddb4bf486853e1869a4f82b75d2ff2ce14896a7c8c9d28de535491256e9a21a2cfab73c095044d5b9662e966aa8f3011ca3c56e385423c92b01c09d2c0547562ae91d4adc33d7c82a56df9b6e370ca2956dd9df2011c8ae506da0da244ab6dcc7b1915405e05b9016adb30d348c356d7841e255c10856d5a0aa2db2798cf151e615b4e84c9066ada3078c8ec56cfa0aa479a850cf8d21413d4662a8c571ea21e6449056cd986a3122b65d1e724655b2662e96c7acd631eab62cc5506b6315a9bad3752cd54c4e7249312ad87242c13994ba9b8337041d256c1acea3b5ca4256bf967a2cfc9f88ed32cf952ce5b694b2a7ab242c13993d4ad7b3b5c86850e9a1d2242ab27c03f227d52ce5bb94b316fe593ab5dcc8b29ad42861d383a305b64282b5ccba91ec15ade7628f67230d43c6a7c921f28de33ec68490e721e15ad6093891ea2d745ac48756b3921606fc6d591c6a3c30b848d754efa64659aa8b5d16d126e45aa8f6d1ed21d94c4e98994eea5b7487ca3792db23c15ac622284471d895abe28c9122ad5b340c4378d04ad57190c2e19166ad5331f464590091939539e04994e6a4a7017405a9252a60b04a498256a7807a48b2b52c09b28b55a8e05b8275228148e67b694d8aac31494ab05237a46e3c5c91c96a1a23a30a2b4fd23524715a7678a900cad37051c8ce52bd98aa4af462b56998ce645d62ea9174ad2740c4b495697851a09bc1345695a7be3bb2b49d21129c95a164d59684ad1b2ca4b46890cad2307bc338827304c5) (q (ReplayFast.packedGroup 6 0x49bc40c845904ea5eca937d53307260e2c1bc926eb1630a64c58549985320b1ca4c891524a6244c05b934b079e0b1c477913d2f060f3c045989eaf073b041bb9782b16302dc80a578381020e4ac57c8ef227952661e790f510323734a4c808b122a62bc460983b2f0562be1c9838b06f2423cbc1c91511aa5e0ac56c3e5020d62ae2e388c3109962a676080610371629e78a876722a962967b394b131470224b6b58a1a01232827c4c5bd1f11627e1ba82c3072562768479150b137078c1399084b1330d543c98910b12f56c422c589587d2467abb2d6f52266555ab70cb29121a242c58a91332dc161fec3f820b1bba374c7da51bb8df246ea917d22f2eca48cac49cf150e2a0e82c48c9150cc623547c0588f9222123c1719154b11b225cad74f6f8cee3dbac45d6c72d7162261f488050745621e9d793f0b10b3c549325883811a022c7e154278cce509a82bd59320ae016402f8ec505ae3b02bf1c22b2fc56206a979330b0ff373c6eb8fb4a86f0164a1b587da63a3e32c3dc7a70596607ac3cd4731d82017477650359b6240d2c3bc90d1d8a496c6e9941ca0d7243c2398d891b1641aaa32d2491f1a518c1ca808928c961d6045941b2ff53d3e79f8f4eb0e72434248935b21b261c28d2d1a51d8961c6486925b1d8a0574a0e586f82ca0a84113586d87be247ac35cf7d1d863ebc8eb513d92261e9c89e5869810e4642bfdd13b2ff5619e0ad97fcb0cb125c1809386aedf044cbb7574b921202d401d891f27be5d2ac31c803233d6186445845cb0bf1b747c2585d8fea616e484828300824402c2cc57d018a242414193e3278a3b12c2bd0fd091e125c42c85d7121961562489386b0a7175c9795851921a125c0319138b09f54a436386c92abe242ac26c97b22dd3a7674e8ea910b93e667608f9929ed518ea31838eafbf47cc4868b2b16665f7ac25cb6b170a4c32c24cd8f1b12024c7c683a2ae77225cb9d4dc181263704a8e58479b8636ec1c74fc986f63f22c22c64903922432c21c37505ca472ac20c3af0126044c8e2583f88da499abdace252f695fb625397ecb07b4dbcb8b8ec4ad8f58648f98b332dea2db48f296c723d54fb617293ecb0771e9c4895839922a23bc3d39146b06f1474444861ab06b1fecbab583388ce116ac18c51922c160be3c2950aaedb47a4bb6582d9ec65a8ca5954e78226539a8bcd179121560ae40c9152b0532aac9ac93d2a11b44c484657f18d3e4932997c3f50922117abcacc292f293ea6488916f12fe3ea2940c711250146660419198a7e32cf459f93f1121644cc486932f2fe1609e04e8104a7eb245433893f4b04b373c6eb941cb04719c48a65821922a234cae1581f86f20eaca26581d9f1a51329b1d36312154d96485828326c9572648995c927c9606e2be8912b033242404582832abd605e54b890915564d649e851ebac3247cc59996f51ebe4154b808b6323d247acb2a9230b02b11cc9b558138a364ec278ec3e51e39603648a88c1301949f67f5927cb023416c6d9580fac920d5ca08580da49e451a99ac3652669602e8078ec6b0130534c03c23b041537e682b8df922a95f9e14f97e6a31b02d48c65245810a4912c02c6ff2c55600e7f59146ad8b0d34b62575b8f4e5d6ac00d03124215ffe2a994cea9630d341a994b0affb496c0dc57fba6aa3b02a08cb8b171a435cb3a823706ba504277ed31f2b6e3b1abf0d29b2fc1429e2e1886d214d4b5614692d4a9635f94a5856c585b6455aba9d6e52ea65b1477e9675246544e61509138aff31964322941caf670c6418e9100aaeb4d24aba54e9921e1feca74890e9f23245433388ef1f215fd606c97f49b67419c6d98ec4acb35964bd957f784360884109537d83ca4df2bfac0d704154236760908d26f95fce3fd851d1fed5dc648a88c12ee1545648a86712a295fc60e48ec4afdf04ac0978ec4a1e330cc8678c4f2cd248146479665242e43c2845c9150f46422a7a1c90f0e6a3d0a6edcddb04155fb6bf2820aafd73b147b3805b06955fa61508f969bbf56c422e4dd59baa377ca0e52f5a5ea243abf3c5dd0c5a3c3abf2c23d04723b12bf1c15b044d5f862de915eafbf4ca49b896f4af93018c15097c89e573cac48757dd82323b6abedcd1121cd5f660ae81b8afaf1dc43b697b8a39347248318557299d5f5634889b10d253cae8aa834b0e5e1e1c8d551e3a3c63caabe9c90f20564b1abe8cdf71bfe3bfa6d9c0851b654bb696d93cd25d95f3e78a87151dfd4ca67ae96f52652599abe6cdf71bfe0d2abe5cdf71bfe45ba82dc22b20b55f261f296a4af8f016cbe2c3532925416e0a6905aaf8707140e58ec4af8323cc48955b5a292274c8a35207987e2444905920718aa315cada8c4d0f164f34a4297bf972a3d8abdec1491d895eee35295a521015ee643189ab10bd5d0e9e69742a5db313497657b784664612bdac5cd0b7255e2bd9c1231d895e86b0c97a0af6336fc7625517922a23bca8b57af92122a5cb1057ab9b165eaabd6d4f925f15eae6c48d8d26295ea66309664af4b48cc88d93d0a45f4f4491797a4af4f441461557a5a23648cabd1c90b08da5e42bd0cf5d2de95e4648582732f2151e6a3c890aaa9b553448a579f8e021d3abcec8132f255e6e4858283286139ee3478e7b0d2d5e6605b933eaf2f243c397875723555e564888c3f220a) (ReplayFast.packedGroup 6 0x176c36c91c11fea3dec742881310c9646613593912a52403ac8bc1ef04ea6422c8ac5dd0bb651aa7d0c0b711a609d47d181ef0d2e3e542af924c9d1b1e0c402855f1fea3a3475f8e890d2642540f7827b32113fd62af8ff50f8139de3d588052b4e644448480b70e721c544698e451c863c847e0877d11e21cf439f8e770e2a46dc7d0934b121939de73b80b70abe1f047378eeb04ea099273bc8131cee3dea7d0d4810bb6242c7d092c8b2271eacc8889092b4e405a8e8d1d1292164463fa857b1f8139ae7358e610f81643ea6a990da012327273bc86d10ca39dc4254fb98bba115c7dc84251e4d642e0f7866726154a662fd9298b213031435b826ab20f078c82d5905a1fa1172c81d1712952468c062924930d15e7e3fd851d11125e7ac80c9130afa23b440493e4b1ff242c94d915ea2e708d48b958fd8806115ac7dd2972d3563e61508063037161a64848f6d30d23b12c7bce2d1c523cfcabc5381921a12449c05499921e52648d558f59e2a1c54ae558f3a0c2243ac78cfaf12294c2e141930a9d4f242c0a581bb22f15a36b0c968ca7334e64753890aa8a7363c6c483791f1a514ac77c73125455c66b8c8910b1db3dec7c158eba056244a8c7c90f0602463ac5fce25317d62dec4d98b69df73bec59e921d1eae2c5c58a8963167d63a646f84beafe324249a183d8ad8f243c4458480a3c7478c4855057a0ae2442bb6d76d23d5614e7129852a69f4bd49a758d59c4a63529e7d3cf2d8d607e3d3981eacef1b24b3b588ba79e622aba9d753122162f6c5e8910ae3f1b2cb8f4ebf9d7e5fc2bf4d7e912194a0640a9280a37720548dd582fb05e243ab62d6c512213c7678e8910a27344e4486576b8bfe5daabe3d7c71221476e0f291dab14f41b4c534f6f8bfa3dbac20c087308160fec1f890ab04f0a7cc13537d87fa4df2bddc6a92f754d561859354aecb5d94bef5329a652555ac73c08928c563966c68d8927e1638e6c98d8f27e163860239256a10f0b1c1d5953a9eef3ddca949086b1bf423c461808b283549f64778faf24f963761d5953b1bee0e92b69d6d3044d4b0604d92c0b1b724447e68e991f0536968ab8da522a9561e0a782732a4e561ac6cc91511aa4352c6bd2771d8e1c34a1f58d59fc245d295dc81311864aeac67d8cf12295cfeb9f890e9dcb11ac77258d388d61172c68c8d52b364352c67cfe11fd1456e44388bf22b546e644891b89fbb115c9628fdd2acd5b862358e70aa3f204ca8f5823b0462452b46d68d2dc147268e48908b19b27448a65803b0062452af8d0f7275257c2adad5b51229456e369915ab1970feca7e58c9a0da6324836849708ad6326488872f264e243ac63d4511fed631679f85bf0425630e2e585b925e563066d59180b17f175cc29882f10c13cd66838d331e6954e62389538b17b0d6c16b8efeb177020c0f3820cae3f54a49d04e739ce65c7ac5cc3f51d8a41dc1659772b16f09ccac89558b16b199c4619150b16741848b45259859a4962aeec2c3071956ee79f956ca5c3016c7c34fe3921a0a6486c52db8ce60a7c14c82951f2a175448650198316061c8ca57b39ef6514497a5499932a45629fdc4a907864feac22d2ff1e0551de2399476a2e70a4408e9172a75343dc6d18f0e9d4b0224b97c3af07214e76062857d27096136488849d00c66134ac55479921611cca3c528587d244dabefd7df2aad36f66de8e030729428e5558f4b2c22242c58a9329263e56dc8998b2b21463b4c763845b21ea40f4446831506320c7c61583af1e9647cc90e91f716e247fc40c8915250a2d8cc259203011234ccb568ce926de4c5c7698d11122644f49ce8089122a23bc89e86712e5d4e765d0934b016e030cb7c80c119522a549e697832c9633dcb80939d2d7231dc1c9838b2afa423c64391fb0736235ca78870d1d4a58747c08689100a1f02942c5c711864a12a8ac91511de1eaca8a89d1275162c69278914a1475844485913316564c7c7a591f3243a2c5499493f11dae428cb08890b27e262c459e8b3f308a380c7b3891129320b1cbd98912a147242454a90d12c962dc48fb91ff167a58444858b3f308a380c8518f67122230fc9f88ed7058e2db45c291072b6e4c7c7638c57192e116c87a8319063a0c7c61592032416406487a8819122a58444858b3d167e197c9bb92db2c22242c489891521ea242436588ef0afa19c448a837910322424b979583228e023445f8fe30fda16747bb52db922654ec4779532a0332e84b7c93cd189a3184b329019122643d46fa903d19d2206422d8d33122a24244889611121644cc1bb8ca925b624541bc890926ee2cfc2ab87f1276607bcb0792e1018a533cae391b30b3a23ac473860b203a56ea96dcc772cd2484ca7292db1b9a577296dc91121ea37d414c8d1125c2030ca7597831d9a372c96d8f0f29f23f446508c8f190e20147c1904f2c25406640c89151212242cadb931f27e23b5c7638b3d167e197c9bb891320322064484890b2b6e4c7c9f88ed71d8e2cfc9bb81ef2c1e4b84062953b0aae1fc4a978f770c161674add87a71e5223ac473901ca03354ec2ab87f10f4e23047c091472696239c06294cf0b3a4062aeecec129d65772bc1d0f908023b02c1cc8c1307162bec578912a27b0de43d3953aae5f206448a972f228e23041c557b3922a19c404583cf11de))))) (q (q (q (ReplayFast.packedGroup 6 0x637c76693f9228d5c76062971d121209ecaed940512255c762be8912a6db015c77658a180ba3e1a867c3e7225d428e89191a9936e46a2997c46d265d57462448495123d61f6c3e83909f973f2c48956579d8244c4b2b5585a39a33daba3c8d522a13f2e7e589150d6e031435986bb0d7e16042c1857d1efa242413d97472b0a160448a85831efa230cc485585aa4e3ebc46a90c12b0a57fc9ce88372ba13ee60dd814b034539de1629846aba309ec48a808b2ba2549c3e88faf0fb2235486085d92b0a627434b883d31ee082c72797ba9f97244c35b85810b0615f412e824d0d761afc48489151efa244c7f48fcb1f5d3ac69fc9510b01b24543d3980c9f97235486085d931ee5932b2ccabd2cb22aea71fc91107ca0b9cac55239852a48e2c59c90904ea46d2ad3c50d284b149c7834e458f56201439c8e452312204ca128ca911de2e8468888f111ce23ac9248e452b4e30ac48787390e2a20143d58ec9316638fc7218fcb1d6239dc39c95a7121e3914a1288eb11ce23bc47898b31c7e390c7e59249100a3b24180876106aa3ee42fb890b2b3a45ac6f697769f731c5448692b50532018c7dc8f0e9cef30fc8db90fd112e43d44868b2b05323bec73b91f726963d5405b80c12fbe242454a978316e21fc469991ff18ee3d4c85183051ee2372c78780ed15762aacb258b6d170a441cb7c93cd189a48148188e6b2d7230cc8678c492cd2628463d88ef174223c447388d32dca59ac91a936d118662429b6d777162a4db49e885d32e394db69e8937726d9428e5d0889716563bec8fb97df16e247fc7a98c771a66234c87e90f5121a4d2c05b8a950532344438a92b92c2256c4237890b162a3d7c851890b17422cac77d91f716e247fc7a98c771a6602dc54a8909121a0a64435886d10d2407483190d129a63b6436890551ee62db40468b85220e5be49e68c4d240a40c4bfc8dcb29d637d46f695dd0726423c709915303de54d4c4594c907ce0e648a1588b98c259a4c508c7b2dca312461996b9040a5c02bfccb15121633a459597f922ca2aac2e3988b27a230cc8759235219e59acb348c7b242d428ec55885d16c61774c258f0f2df203b49e68abb15563134b2592052e0240c4b5c8c33219e3124b3498a118f65b94b358c55246a428c9e84e6bae02230cc48571db1c648aac50cce9242f324490b98a12e393f2e38a880511a61eac3be8f8321fa225c18090f5121a584414c806312163c3c7c3934b0bba109405b94f120922424436886920c64adc3f68fcb0da246b47b98e6b1d8d62ce9248e452b4e243c39c8715100a62cca1288ef11e2569c487955512fa5c6422f8eb3060a39147648299016e0304a7589091e82372ca9a93b704e6242ac59c90d0a56225c78391b720c20c04c5984731216144448482750116440273bd131018240529dbc7390a22522cb228f06ae333accad3890f284a5554182830111de23c447388eb0e721c544028ec921fa4ad42489719234e3f4471d96611e4e3ac4434901d0bba0a6405b8fb512125ddc48586d11f964ec2759d42511de23c49a55555a84a23bc4788e452b4e243c39c8715100a5554ad3890f284a23bc47888e711d639147648fd10a5638ec29382991d6602dc48487ed276e02dc48487ed01820a6446997831cee56c4239844912163e1c78785dd26da1b447544e7781825e0c05b89090fe2492438a880511a61eac22d92b9092a1224b30927720c64adc76c8e7703de091c6e691531d82423cbbc90ca9cef54d4a948e6b1ee54edeadc92cf276e625c48596611e4e21a495b85dd0da239dc7da55559e0e4ad4b08890b0a22242405b934a9cef3f2c84a4ea98cb24252759c8ef11e24d2aa12ce451c4a388ca1258b3921e46dc3be8f0706aa62cac8bc1ef229964462128f0e9c8b15ec7208e4532221f4c48488d30f56644cc8b88132299470613a92ff04d5644e14f82992549644639c8fbb11d6239c47885830af624247228e41018a1ce438a880511a61eacc88877d3226243495285db0db20a7c8e097991d66242c7fa93311d52204c43259138b0603149a55911912e4d2c48655a78e7220143d595a73222242405b99131cee225c48682992aaa3c8472099171f063e8444b890d0532018cc8a8893111e1c5440288d30f561fcc3f583e525de02743e086931f2a3ae47454fa19f7623c480a4f21ab4e39dc44b890d05321eacc888909016e1ce479088f1202955563d599111cee225cad3890d0532242405b87392aaa391479088f12029555673b875f0e721eacaaa87ab322239dc44b95a7121a0a6448488d3322e3e8414c80b711e240527d0c813229955567e087411e0d39de3d588053226569cc888909016e1ce438a88d31d92388c7128e772aaa39dc3d599111212569c47880b71f4202dc9a54fa1921a14ac952829f20295556a1291a31c8238f492487f30fd61df48db87870e7e555414c92b500c63bb4c8a8fa1229e3e146e88f6d322e39bc05b83e5304d39be3e0869307ca0b6c737834b1ef60c2497f99189f430a64031991512123e844848715016e0a64031880511a61eacbf38e8d0f061c5446986d912423fd47bd887510262192746cf871d1a4e443c189091ef619547428e89212a022c80c4e85924221d44098864a723242c9c888132a4d555640287150efa1e0c3d591a30fe6234c48692a52aaa) (ReplayFast.packedGroup 6 0x97ca7d933d312e031405b9575921e244c3fa890b0a3a1b1ca3f8fc32a5e1544aba87331d264d2496686bd301555d648787f51216147436398ff253617042dd9095205655d2c03c91304be53ec487933d1216625c12d80c5049612bcc41820d300e02dc48458079e7e244c99e890b0d9614743fa980722be17e42fd8faf1229601e99e8f3f300e457c48686bd258a50827bbc51d22bd581eb038f77121d578616095e0a9570114a554fadaad23eb46d898c0a2130504884559986025664486849708ad4ba63c3836b121d39f676193732ed549d6bf292752fca08ccae85275aba208d47624fd587ca3c543ab8fa906ca4cd47c695e49b830f946e095d3a66a3ea2ac8c90f08e60c04ac8572f810e5cba724c9b722454b7618092dcb0b3242c23981bb238d3e6e2358f9aa7b326bc8b255258f4e5492b27c90b08e644c40a7964ea567243402e97e89b2b31dc80490f0b05b40ac8cf553987a654e2b00c90b2c0246acad8913eb1c363844854ef19b22364c48883011ece0b742479592a8db3b0c79f881725e54d061839340a7cf1a5c732868eb00f3cfc0a78fc4a03f41b422e848f203e244abf9d7f3121d544648a88132a21441e711902b253146e63cd864f2371464689d92c4a82b5054488575d81a6034496c58d5a276115aaecc0bd007a53daa02c90d21ee24f47da566da63e59b49f84ee184fa3b82b43c3ab07415c7642795b108b549be14f86db04c94dae239936a9d6356c47d9528391ae2452c21d84312295286a5091baa6d70c049b55843b0861adc941982112254a0e410882328be244a976cf6325d9610e4899843211e16042c192830d7e4fa2c21c5810b064a0c7e5890d0d7e610c8038eb11229610e9ce890f219a15f448485830b02610c9378fcb121a1adc35986bb0d7e2454b8e956d03c63cfcc3a8f6f12224fe4a2f961325015c7648a890d2f3a3fa444b8faf12223b34bfd5843922615f4484827b1d9e517c2c1858130863b3cb8e8fcb121a1adc35986bf07563e3448985810b0615f4a2f96871211610e1ba971d1f96243435b86b30d7e4a0c80398531e7e022c48a980d3086423c9f45843a89a082cab682bf255f42049d3568784f64a0c803985331363cfc0458915274e2354840989d041549beb8e8fcb121a1adc06286b30d761afc93789130afa242413d9687255e3b3c20095e324d2610c2c185811d86237c25c8915249e5014aec98d50baa55bc79f975d0d2d610ec2183a91f1a0eb41bf8383070a464448a81170afa242413d8fcb121a1afcaec93e304ba094c88352afad0e49bc489857d121209ecb8e80c5255e3e34c03935300764f9c9215807ae3a4abc7c69687122615f44848583018a601c9ad95eb28da61a41f489111de22454866982ca55f4abcb43926f122615f4484827b0b0616047e5890d018a1afc9a9803b1b2a490c08b811901ee03c48e683ad25660dfc1c29368a5674acc9ec88df096a2454839924f27d6608cacd8faea7b357b478a9107099e41cc48a93eb283e576a957d0cd1d824bfca0058078b06160435f88df122a493c866982d3045576eacd8ec2a20f441c4c4848d2bb5441e22d90cf20e5576e8398458ad0f49bc489857d121209ec2c185810d6e031435f837906ea0ddcb1f891511be493ca889147211e022cb4395db2a4e4f8aaedc90926a600ec92180f71eda03c4aed5687a5fe637c76055db85be57b2c16cec1244b3b347d7526fa4de3f2c489857d1212243413d85830b025c7435b86bf122a493c912982d2bb65c74489857d121209ec0628d992486044c35f86bb1f9624342c085830d6e2aac7a58b2923e62cccbb28ca9152e4d64c14968724de2454912890f26aa24448828c3f185260b4927906d0d66441c12e980706f24abc9ec9511211e022cc2c936905be3d1472458078b061604927857d121209ec35b86bb0d7e601c7b6935b255e574c7d7964d0baa63da883cd11121a117c44b91071faa49d2aedd5db1be637a41ba845f04ba6034aec808b2c66423c9f455dba19a3b0435b89130afa242435f85810b0624549278ecd27f24bfcc6f9146ac674f8cb194e49a85a57b2912c9090116557ac16cd11091e30fc488845321fa244c2c185810d7e1aec7e5890d15563d2c59491f316665d94654857d152e24249ac98292d0e2454b8e86b70d66243c61491052bb2441ec068c771a662ca477d8b7116da2e14883982d279a47dc8ff9201241231346309665249e4024643890d16c65c04b518b7723ce48949f48fe90bb621043d99578a44b4894b728c49186648c472496c0a4df245493789131f962434c03c5830b02493c2be890904f61adc35986bf280a5764c4d814927d24e9c8479806abb3160c2c0924f2bb21ecca884fd59faa3eba937c9130b06160435b86bf24de1f447f4526fae3a3e34ad889130afa242413d85830b0241b435b80c50d7e49bcb8e8f8d122615f44848fcb121a11c4233827b0b06160435b80c50d661aec35f83c92bb656c4238847308ce41b44868ecf0612610c761891111be12d425c84b10baa3c7c34b8915123e55e4821868f1cfa076c7328f3f2ad64ba2aedd5db1b32490c7b682df122a493c46a942d2b0647341d083e709625d2aaedc9132bb62452937c915249e50148ca96dd28a249baa02c57d01162422aedc5830b02493c2be89090d6e1afc86692ff1d82)) (q (ReplayFast.packedGroup 6 0x5f7cc2591f723fe480c4868d33122a417c0d28aab167a457c8f58e6b277a3652ab7cdd12ade6394adb8f8d2cda54ec18c9186aadf41547358f63279a365455591eaac170f7cb0552b5892e2444489891511de4ad49fa53a991be3c3c9d480fb01fe0e9477a83af1f1a57c4c1286712ade084a974c91511de206446f98b516c658648f9921d16de5f7cc2591f723fe480c595890d19d2371c6e58f0f00c603b461f8aab1576592c7358f63279a31349029031242253949768c5518ae4ba491486712add5ac6486891107ca018cb589154a0d339cc06089152506095483490fd236e43f405b8909122a244c47788192506096c12a824b112e409c93d8def29d6371c6e58f0f11aa19c485a80fb01fe4544ac19099211e48a28dbc91107ca46dc489891511de02dc484881904be096c12a80c5049637bc16d94eb1d9a371c6e588d50ce242d49fa91510f6a423cc169229121e1b6c96183012c4946deb2295ed22aa50b4b585069818a030c73980c1122a244c47795131032095483491b727e941a648988ef20d2467c3da9035297e1764ba6503591aa56bab58d6b11b3d49ee486928304aa433c06096451e1e3e1c6e88dcb1b3e53ac93d8df5239549ee48783ad07560ea41d7927b2a7e40d47c69089079a36a48b4564581f603fcaf651b7922602dc48480c5018639cc06089152a2609543e791b70bba2354ad751b791aa56bc2ed94bf121a24448db92b52c89536e48987a729b5562640c90fd083e218a7d0c8190bba109442e57299f1a0b1cb6c521787c6247a739c9151ce6244490b890d018a225cb948fa12b115ca64879729060a41b44898fb111de56cca8390deae53097c22c8e73242e02dc4848fa1121e11ccb94890a9f43409c48854579e7e515c4e8884aae5302dc484890d018a244c47795029ce7244c739890f122a23bc12f972908ae204c0628fa10e6a44dc7d788d530ad3e864878fa111de03148cf4fa18fea02dc4845729818a41b448988ef233e1fd405b89089ce7097c90b90f521fa123c48685db2b5e235448a521784be485c739890f092e43d2739c25f122641c448a8913018a23bc8cf87f5016e2422935c2e124d53f6e46f9150a42f485c05b8908a5db204c6998e6b25d9508e4898fb130d5485e489891104be031448a902711de243c87a90fd09222354c2f88132b5e5ee42ec8869256a485c802943322e2508c3fc87ed105e20a4c64904f121659cc28b8fdaa56b124487e88d52b5e176440997b91226617c47786711f5e4ad439c86d7256e467a95ac91311de3ebc3da87b30e724ad48cf8e730fda5ca2c7cd8f9092e057cc6a4e9f8e1a3a7cb148f18ae535ca43604dd99bb237748bb4f219fa23e5a835c90f210a11cc83593e11d895fdeb3881432fed432e3d58914b06324243579599257e60c44875719ae322432bbcc9130fea3f027d6cfad21013dde7bb890aa5074a0c4098914a97f176ca5f9914a5074a0cbbc95c31225546e2ee81c3280950e6486985123215c36409970cb1f33ecc8c892c5092e4674c28897d31f23cfca1c81832a36243abbcc67112293aa602c916ea76f2434759c063121a0584b8cc49d1e1d5556485851d22c9485e48986cb0d62242cc649170a9eb12b4a7a50ed857e43b28a1d85129d5622eb2e890c9c27070c32a890aac4b584448554a19d8640aca504e51962a063458b5229a96a57c41094e8f8dfa3b1a799c5c3306d3bfe7b382dd1dfd5ac66e58f0ead87364c6c7890b0292496cb6152a7a68608546e98ddd28093e764888c412b5a482abc8c40129d5476648a8677304158e67e890fd0c663c3a733d0fd1e1d3b668cf89cb234150862e3861ab05b244c3fa982caaeb0d341a99558a7134c648f557f9829e4f02acfc14d2b3d4aa6b3a9230a9f7237cab74d9f9be6367c7605267921611ec933890ab00f3e34a31574bae960fec1fe94eaae97244cba588ef12295d2e48a974b0cce204c46188d522a15d2e060974b121e601c12f825b059a12bc48a94fb12fa3dc4b4d81470bba1054409886f29a6235443054fbb00e5d2c48780c11ee2092c062825b300e5d2c48780b7121224540a391cf121a540c4be890b278253ea933d26724c63e3402292a8ae97601c836974b2ff22454338891304b6097c9c489150f661ed41bc974b2aea2444c03906d018a092ca1089131db21fd405b8908a84312bc05b890928424f94a6988031cce053cb1c91d9296a0234c419791278244fc6ee8ec50a4223547ce86af254e0e2420a90772d62204c431876b2546412c7d74e67921212bc12d80c50496242c7e186cb28fe4a6c28e98831cce3ccc36095bf2c86156c7478f3f29d648a48de8de91ca25894b1957f9a82e562276cc915102602dc48989090d923b64906867d31213b66ba5891512261ed47be88c311aa4542a69d0fd08bd50862369420ab9f015cae75389ae96601c83680c527122452ba5c91311de2452abad80704be096c062824b016e0304180913b122624247d992c91116242caba8fc3011a051cadf54219212244c3fa890b0d961474a97906d0626222c8918f7b122a403c47785f90bf650667d79418a2bf4e6482a936f263e5af49f8580b829a1052881d69b028e5fda9a1cdd71b9e50128b6d16d2686243c881906121f646c2a7dc47b059a58e4257814f011241dc20a5807b00e02dc4845807b00e) (q (ReplayFast.packedGroup 6 0x204c36d8671122623bc8348e550e725e047c0914d31b21ed4c5f4e559f623e0c9508e550c8158fe1bc963eb05b60b4766890d1ce63c5412f82552846244424b80c12d626352a11d82d1d9a02dc4848915204e243ca1180c11ee1508e12f974b305a5cb4485890d122a02dc4849027121e41a461f9283315e402463b8c2b122623bc6548d111ce626f4b0c97071c4a2cac77d91f72fbe2dc48ff88d51026321c12d824b272a5a0486098b525da423cb29922ab05b02dc4848915121a39cc78a80c5122623bcc168915016e24248138c2b121e5d2c7398711137a508c489985f0e165f244618b63117e22f4941975b201231dc4778ca9152a5864bef867111aa204c595890d190e097c12d80c504962aac06180c121aa560c7118739233e49248439768b05b60b489b961d121d60b648988ef1e2a1ed4c16961d121d5da66998b771df62dc45c1930d23ee47fc901905f19d23444bb4978319ee5a04868964b2966479c7b193cd2afa4aa49188ed129095da66888efb23ee2dc48ff90f52ed2124424b929b0d965a0461f86c121a21b5cb2592bd25d95f2648a891311de19c446a881322a1508ea1197c91226031448a88ef251a41b48cf924922e20de47358e7325161c447d8929b1dee243412d82550d96409c487830524c23b34a755261aaa614447838fd129d644e40af84511f6a498479f8dd7030a46f40e88f8d2a75508e05b8908af9339acb96891525165f24813890f058e39ac365928d1bd25144739871120da3ec494d870b121a096c12a80c52846569c2888f071fa253ac89c815f08a23ed49308f3f1bae06148de8e1303a242eabe4c0b712114a3694697c9122a39cc429891311de204c9678e7325161c2cba5886d21a224345958aab016e2a54b258915204e30ac73588552086215c9418ef7201231dc77d91f712263d54bef8b7123fe34444778ca90e22321c12f80c52536437cb0985111e0e1d543b78c57187e4bb2946c0b712114b3e33c87b5229959b6adb966caf93244c9458e6b2e96245447788131ce61c4412f80c52f921ed494d92cf251a51446f6943511522294c5589090d961b04a759027121e243487c868d20914a3605b928cb157096c12590751b8e5932946d7c9122a39ac48987b506f25cb448a928b1212409c6158a951cd639cc388929b25063bdc8048c7716563bec8fb89131eaa5f7c5b891ff2e9634444778ca90e162434643825f04aa031486f96130a22467c5558f0724921d543b78f212a76315c61f92ed2c964344b8b928ca59f39ac945891512265f243da8ef72e9623bc409890d04be096c062824b312e4b3cc55891328a250d4425908f1e7e16f4b2698bb2b7a437c4848389070a3b24861927124f14b3eba58915102639ac12f928b1226625cc5597c90f6a0de477b88ef1ce6243478a80c5235e4b3c05e80bb20ea49e47668f3f2c2621348cf924927514b3e48a83791ce63c548d7825f25063bdc486974b2516244c9628c3f259e1ed45958f552fbe34444778ca90e16417c64380c512122a54813890f18564c9c58a8f5f2e0249248cf96131d9a53aab80cefb16e22d8cc2591f723fe480c6998cf7201231dc67490872a760ebc9f8905515565c049768f631eb24f3471a90f121a247aabe4c915122623bc40993f49def4a2c489891511de204c7398711018a230477b87a70e72600a945ce73121a4a2c78a961ca517031412a8915102639ac488890f1ce6244c47791371d2e4a2c48497c912194a2e48988ef226e1ed494d8889121a1b2c765982d1fd616f49458f772a3660da735c90d1ce63c5412f825b04aa02dc06089091cd663e47358915122623bc05b89091216243412f80c527ca3e5ac7cc4972d6263e27cbd069121d39ae5958efb23ee24344859319162e3d5c59996f516e247fc05b8a952c325c1c5b6962d12265d2c48a88131cd63d8c9009283018a242447794db18ee32a47398ce904aa092c48893e5121e30ac9e68f971a22624c1bc93f4b12734cc804809b1216204c82f8f15190e624ca2a95cb19ee237c07790f1316a2aac55d93889f2f3e5c48588131f1a235485a989a9f2f242c0df8045212d624e48684b92702498cc495769921643d4bc484732ed1366ea898d9b1f2d4bb648a8ce916da58b490192ed24165a4a9e3c6cf11d24f1a9c4cb2b121a242c58b9388a56b19c48a853a9a11e022c1c65911883e6442834c49706025842739cd111ce620649418c872e96097c12d8255018a092c05b80c30182242454a951320d24ea46f794eb256a39cc83480c30182244c40c88df2a2602dc484825f018a176cad790fd27794ad648692b5121a372c0628915122623bca6d900918ee32a478780631222409c61592e8a753030c73980c11226206483488df018a02dc484951304be4ea4ab793bda87e2454477867127ea176ca8191510f6a1eccc46890b105e20b441492a1122255e4861915f86025842ab7c8df21fa176cad753a99ce6206406280b71212243495a974b018639cc0608915122623bc40c906911be62d45b180b7152a58648f9921d16de5f7cc258b2b23ee47fc94180c51212536c8048c772a2633dc6998ca91a22417c6438ce904be096c12a824b2d62409c4878c2b24064ba46cf94eb2c22116c6fa8ded12162c547af93a91f4221b4435886f21a255bc59596191ebe2d8c8f9921d16de) (ReplayFast.packedGroup 6 0x3ad4a6d88131f6656c424b825b049660b412a86cb22b64a6c28e98830d82448c9538ebd016e018c7ea947f2fce2354831885cb1cf3e34c738ec49d63097c75698ab121a125c87a89151d5a097c12d974b280a243c758957728a243fc48690710fea1b2412580c5102623bc05b92cd25761554b8a920d244a50cac55c8c3122955dea02974b218655dc2df8915102623bc7d79432a80b02dc484568dad1a479a756cead122959de78a8fa8ad4b08d499a4dc185c237d4ae54ead9226536c46a824b04be09547238ead21fa2064c1683e904b603144778dc12e8e4fd484787b50f663dcc24b890d0db6176c95095af0d825e4c77993131e2a3f447698fa92d4a3d9cb3b89089b83536c46a824b04be095475690fd103260b424b890d0bb6218448685db0db623bc723974727ea20bc414882d0f6a1f543e587b325e645749508e3b1de53ab60608ead1b8237bca754ead9d5a2064125825504be5014ba3ce472e8d50166e38dcb280a3ab46e082db1bde096c1258255211e230cc5592291212243c06283011b3e11cca81890a9b3f097c22d54059d5a370416d8f151032536c12d824b04aa097ca02888b1112116c6cf833912263b346e58dc71e1e4f04819908f118639f2a02cead1b820b6c78a881929b6096c1258255280a367c19c8ecd1b96371c7878913089e40cc84788c32b7a084ca5a98832f9150167568dc11bde3c5412d824b04aa097c062845b280a244cb08941f29d6242c18f88191d9a372c6e39769310656f4c0187351cbe4a62bb4cf0f1fa2441cc6c540584be116c7568dc105b637bc78a881929b6096c1258255016e53ac48489131d9a372c6e388d5316a501412d88d5016e244c1258fc3011a56f43388f80a80b242c3389151313a4534a028faf287e20b48614e7d842652d473e57c9a78239f66ec8ec4a067507c06298030bfe558405b89090fea144c46a9151287e1ab4a979276b0073ebcc015405a80a060c9144ead91de244abacd063287d37064898dc111be092c12f82551c8e2064477914d0f6a1ecc7b98c412e9662d45b191f91eaa47cc90e8b6f23fe60b4654928329b642c48048f81117e22f463b8c87018a02dcb588909152a540c36d92a112162c5caab86c10d8a5d6475d8891124234447568eaf18ae2af48af8c29155640cabacc5db1f022184c5f882d10526364bac90c30602116a7b9d4db305a09543b68771297e56ba6e0d4db250660b412a881907d22354af69645285a3c3cb5885dd0eda1dc442c5033a7324bb280ed01d2065536ea6d891511de244aa6dc48f29b6100412f94db1b0e3614c6a54db84aa536c759c90d1d6653aaa6dd4db122a02dc484825f018a37047b983011226243c75887f5282e3ad48008e7d29d5566648995990d6a1abca87890e9ee7123c22b4dc1891e536c12f906d08ad39f69508379250602dc4848301121e1fd483682e704b63b349ee8faf1cfa589c2898fd11b82448a904cda51d893cee555890926b23cea9d8c90b0a224ec2902d205241258dc6265137a26e466aa87c7f50afa23bc75a90012a1d3936031849722a9607615f981ca49b125cc6a4e63ac323d7a75fc7830f023afc731924ca24b243c3fa872f2655444e889890ea657243c99593072225381e5c5964903ee0e34703838ea0c311cc22e51139ef65abc99c581d9b263634c0e4e499c92444aa5dc1c30c8160bec1787850a32392272acdf71c020e9ab7ed36f2e2e5bf48684e7996665bd2b43cdf72d0d51b6774944cafff24243f885772ffd630e7128e291c5a19dcc6155e78116579c1084fb18f56244ac10c8133041416e257905aa5571b6c955549d921e0c1ca4e4fdb9186204c7ed57299b263634b9457818eba5f5c41694989c8f07bc3388268a8470f3cb284e97a1fa5842aa9c1e10c92242ac29c27504cd3b96772890eaa632e0c5cc513790f621f4490536bae2e5b02b65d68d2d955c164888c3f220a5c12ac8cc2b063e30a2a6dc0c30182544a739cdb71b860e8ac60cfe330e160b6c1689149c072cf459f864d0ca62482c16d82d016e2422b28c8c12ca1631640c8458aa873cfcaa198c4aad3572c1d78f8d2ad23ea470198c0b05b031448988ef305a39cc78a928304b6092c33886db2a06242ca6d891107ca204ca1688d52bda53ecac8936b1026244c4778671250639cc78a80c529b624441f2982d285a57b4a7d88d50db6096c1258ecb0fea44dca988faf233e3ad43da83a530a641b41d598c5043e4e9c7c090812aa662faac8c90f2b2258fc1d28f8d2cee594c36094271d2e508aaa9d0fd1b494daea6d8911122623bcc1680c52a06242c06080c304be544c247936b31aa63f44878ecd20da3b2caa954db922623bcc1680c52a06242c813890f08e61b6c33880c1018602dca6d8e7304be096c125881311aa176c44b87111c8e3b54b4095132f024f6cc4e8fb129d651b495092931cf1391e388870b1c8e1c4438588970bb62354409891311de540c4859027121e11cc36d867129b6508c36086c931366274a3686411de6070c72a909729763b1c8308f3f209e3dbcb0992b09c8f225c2ed88d5204e243c48988ef2a06242c36d86711f6e4f9c76385291caa3bcc72391250d5e4a847268e571ee551b6388891311de14ac3b28fb122e2467ca36837927825192a11c91311de17fc2fe90d49cab14a444b85db11aa)))) (q (q (ReplayFast.packedGroup 6 0x4c34485827b174251ec48989152f82095c12e866130762e8412e8257121609ec489891501365e6c10186612f823f6c11388c3040e011c23993eb1e025ce484b8b171eae487491281a92aae2ca49558f5f20aa6394a8b8687309e6064c2090af2dd1545e5d095172a420de4c03583b921a60eca88530d96ee4c34b0c9556a8fb5d9458b8f57243a51f4aab922595563d2abb2d765243a58648f95765a3ee5d945b192251ea6480c5d0972716c609d49128f53174219840f19203254e0a4c4898915016e60ec4898275122a48d433095b511862452b93cb772e4e4c32bb2cb6f23fe3d4c901984b1742244c48a88ef15563d2c8f997652fbe541454b9706a6533d2c8f95727ae4e244c48a88ef2c324ca2b93d00723e62aac7a553298d8e4ca4bef8b150bea3f2cb934f3b879e0b1c96c583ba46a60ec1bc83cf0116026c8438fdb2fc641f41169840a54f2454489890d254e23bc5b895051e754aae5b892aa9e773cec955cb6d2c5948965b1947d244a405c48a92a78cc21b1c95388ef12254a9e953961926525f7c58a8fcb25554a9e803961923e5620e5bb911b2a61517e089808701d13e4e47786c70cc24aac7c993f911de19c446a945f1042453287dc2c921f551f68fb8b7123fd3ee623d8fb8a61b2dc45c1930cae0f2aac9ac90eea4d70dd4935515b9eda03a2b8acefb16c647dc5b791fea44b2ddc8fb91fd23fe446c5b18b6ea7b34f6448552878f4e244a8e9c16123a55e968f497a4af2b5e54487580392120f548da556988e6116aa06c5d728195f9ebf3890ca59317d4964890aa087175c82151db8a36448a726ce4d12214e8e045941aa2174dbcb8b910b21a146a67bd91a92225573648795b108da57347fb579787565172bc0c20b04761a5ab00d2f52c0162ae14882a328d937566ea8447086e43f4bdc5159921e456489194512815470e99891c2aaa348f4aa85751921a225cba855bbab76242ab71c0632dc5614e6c88d8904ea419c04281e32241644e295948b3226242405b98529d1f41b48c4502d816e40b2c86cc77247a6432c18c6b728cd4c4e05b934aa5bf244439792deaa5f242428e952ea98b4c644865787af0e5314b7252818e5e1ecc9404fdd811656fa73ac91106b2455a887c0c50afa098291ac8ef11e24e82814d02910c962362ed988cacd75b94b359637246939fe9198eafb1ca56dcb605259879e4962976c3cf2bb9459e4858273212d3ace48682991d6640529ecd3d922cd3a1e4888f7b1f06225c29492889e9f018c7fe58719b26363c6c5849130e150962859424aa9744c49644f91922a3e444e99516a17b243c29090bca0f7022c83d4e5391ae4bce7f0914ca14f222485352cb9eb613447f94f59957a2aec9b794b91eb15dfe2bb977ea8d72434031946a9d773104488920524165a849e6560788da053c106808d2c0d60ce24398329ee7045402c8110ab3307b40f590751d8244ec01d94f6a843045402080e89f6f3b0417083a4ab47044cad1542786f20eacae54f5586f20ebc1d2515592220b848aa582d874a472c04e88df0d1d565e03182e1092e45561849154a00f243459491331cf13ac6c2596f8a12b4c345c196a316ed6206c409094a9b71214246891e9d5b09cc8a0559d8fea40026ecc90b02923764109540592262454bad94051226567448787f51d5a097c7d995b1122a23bca6d88131d62092c12a80c5200e176c46a8e470db64f9c05b9597122a536c80388d50496097c12a8e472e96204c48988ef305a5014758959d121e1b6c7aa891311de1b24a1387d52a1d3d56c4e8ead1f6656c40629503121602dc54a8f552aae2c5c2ed93e7250658fc86e8fb7013a402463b91f3243a47dca1091ff0fea3ad46148d1119520fa4643825b0faa5664a878f730d9e1b146208ebb0f6a243c3fa85192596448c9798e532a963d3a75dce7b24ee3aec44894411d0e0e9445e83ab075e24847a892ed27e23abc82a8aab1cfd565eacb910f258a39d47ee9497262620b4c184e7f957a3d32743ce871cfe3a3c4275007a9b63ab4a028eb11226245412f8fb32b62567448787f5018a23bc75a90072506402463b8f5523e648748fb974b284247fc6148d11102632a4c1683e9190e096c125825511aa391ca81974731562354489890f0fea1cbcbc095c9203603142bd8ec30bb2412c41692512f2e1d8442c58abac7e62744858b172aae3104c4d98ab2b5a4e8c489891511de3ac406294052a06242c12f8ead23b54e8e5948f5f2746242c59e93f1030655a29d1d05525d962ae6c48d912ab1476e96291db018244eaab4c2db2ad1401e48787f511de5d2c409982d018a1b2480398ab27465444c0187d50bfe55842899287016e54baa10d1f3243a2dc45b795572eca2d8c36585f50a3a508459986670d82189c594559d9d5a097c489891511de3ac4a0280c52b3a540c4854eb19226501412f8ead121a4b14180890f0fea0c248368fb32b62096c125982d122a23bca0b8eb118821d748918513244a5c52758c2550496096c9418eb1121a456c7aa97071d5a097c48a8671258a41b4a02830111de0314a3e8c7720120c246548d112fbe536c643974b102630a4486849716563bec8fb8b7123fe018cb8a8dd11b8a2354c4e94b52b5a4bb28adcead1d624a0c12f89150ce22434962906d280a0c0448788ef282e0de43fa9001018a) (q (ReplayFast.packedGroup 6 0x245440998b4ad4724443979894aa3b3f34851584d92220b9c1f2984c9b434adc8d851a9a352243a6d3d2492345368e6d18da71b42026ca8e524b8e5a492aa3bd477121d368e8c08dad1b46026ca8e538d8f564e32c0dd3651d8143267128e27219150ce4099432a50f4a1c45d537bae824decb345631a0a657d2b20cb632b695546aa894d4b0275e1cb9f5163921622248b1933130263b1a753c90b08da3a9a84cc3e9100a026c84c55179222123ca8b4eada6de4fc2c41d88316c6612a7c9d4051f7d5f0661997c0a56320e441f91aaab830a64ae052399cc65b3c9198c3f12225a7c7ac8f16a0b3243ca979058a71b1fd49c650eb986a43aab5bd3e727493fbe46a8feeb21b2354c465551aaa26432af9c3772be5376e92491889bc337846ed56b5893a5c9a984c0b7261145b68f396cf26de5ba2a6cc4b7219d575624895d4a4971be492554c7921611b49e057e78d2a52dcbf38692abf3242c23992729d570cd4bb79334ad53321cb54558fab1e3aac487911d122156b6ad695f9298d440ebd491992cc9436648690d9037e0a7c996941cafbf58648038b16abef0b9c25c83e52bed3c9689990fbae8a5b3ac51c22d31453c065948f009f2359b4b675109ae8259a48ccd63718915766aec8ec0aff3242c13997f8a283450412e8257280a416c8cc809b22820974a0283fd22123e44487830108d643ec7c8890f059a11ac18089132282093412e83e50136095ca028f2500b25f7c88183fd22123e34a6c84cd099e15f43649241090e0cec19b916d023e5ad476284432d6d43ee48490fb247146668cc94909f23244cbef9141049a09741f2809b04ae5014792805922063e441fe91091f1a3b34a6c8fd12dc6243448a84d12562450412e94050136245412b8f25122609341f280592fbe440cb718f9312194ac6485846d3086051489f92b1013648e475680d301a20b2cb2096309d5b026c91c82cb2eb94ac648486c90fea63cc75a91b30aa240ac958510387fa442425791032ab20b6cc1095ecafbf19c448a5141a80a45040f8896b03e6524482dc05f1e4945068a09405122a416c180830b121e5f7c7668ead30365a8c4844eada80a244c04d82951d5a5a8c485949b1c4a441c1f29724afbf4664a48505ba80a416c8a089150cce244c47796a3121215f4bef86db2559416e756890aa937244c484857d11de3f0c3fa855129354506a0281e32282242413a905b2282242413a81e3095e4a748169810a0b712bc8cc808b20b641ec890964304da08a489d91d1052e40f49b084871b663e349ae82cb27554a768a08909280a09d494e890d0bb624548a0890904ea501494e890d2592614c48987a70fde60c416d990711de52b482192851dae17d436d91d52385410e48988ef20864e2ac83c7a711de16042c18fe8a05b0f948165853a2822424487830108d60f9481684af30a543ee487834d21f5614e487985304ea078cc838db31ece43eab13d0fd08b94b260f1930b12154506489857d122a23bc0f19405216646648a0906d06020c2c89d890f211a44c476687f51d6a567448692c91d86589c7e8962ea2835f7ca02891512264504139950512155f7e48684972079466604c83772331599eb7c961ab1a70fd4247830131a5450e8a196e2ab034e0c6d19580a6db04549b658f38a4263cab0cd6192dea599cabf8e62a5e7235497955b5ae3657d4b5c92a7a0a64892b93c90d00c60a646e855119cc62c541398fa2a15f5bd49b88f4ab0335b3c9b891e6a8070a84a015479a8f2375ca18584f922244ec71f543391824a1ca19546b921a0a64a3550c9a7921b2c864551785ce0f948485055adf23aea848c911227642447604f5f902624527c3ce632d9d3c8e0318f22a1ef54fc87b8f8702ba015c7c652ab900a1eb43e052df9222201496f522596ee5b3aac6c5c32b19425e487851d0fea448ab9cc83b10863fda7a5cf4b2dea599cabf97449e034ca45999667200e2c5cba257a192162c5489997a09fb73d74b6a94c5962e44cca628b149d6347e47585903b206244ac5fce2d317d543ea878912ae8f5d1c48a50efa65243bab34cc632cd15cd66319734accb318cb32520598c25cd2a95d52b240960eea958c4ea79b4f3490257c1a79a313a7b1cb971ec55ae65cb96b8aaaf2e0c5cd4efb9df62dba84acefb16e147de77d91f6a43b48745b7576da43a2dc28f7d21d23ed4e669cc91eea3cf4e648f34f5da7322db2b0cd6191eb947ceb0c91f29e973d2c7ae582dab9660b2729ce53122963de71298f6b1f7360cc7d53cfa79e5db2bdac6732f6954164779504a81b208ca0655cd88d657327aac7ab1ea93d3e7a7890ca84f1eaca1355438b7e550aa8fd51f12293926724890eab3b56744895821b0422452c1cd839122962d6c5a8914a75323049d453e1a7c2243a867c29d219d54e61449538b21307bcc8455d986065762a77ce25220d5496a928914a8a71eaca295753aea653bac38d87112195ca616d9728b1872074c614ed99db2244ac8bc819322d5dae398976aa3cb2aac9ac91e4a61b1ccc3d491baa71b1cbc9c6589190266242a3dc1c30c3551f647890689d6347fc758503984f640e2758ceb11e255d96bb28b171eae4874a3e920328f65d94a3e8f5324064c3484a96192aad425658b8f57243a2dc484a547b96c62dbcc2596192aad4c3658b8f57243a) (ReplayFast.packedGroup 6 0x4b6e99582731222243c489872f12121fd4486924b100a1eac46b94a92ef2406c26888e711d603142bd8ec320ba5a442ea92db28121efc75f8ff8a6572ddc488890f12261cbc48487f5305e40d46748c7723e62d8c90e97df30962e84b7c97431d624af48188b6b165224344858b1522662224a45959b2a8e398cada96cf26563ebc85a8ec31d7a48cc9af857718f65e5491e91fd1a223f04643938b201248ecbb3921b205e51bc67591f12c96488281ac4af121e24444849035029e09ccae2846d12265ce4a6392c303c65b441148f6905960a54a9a826b09a2133426780c32e6644c46fe8414a5872424487891312221cbc81a973916522c5c731905f23e62d8c90e97df30962e84b7c8c3f1852586c63b8eb1257a40c45b5890d2f1e3af46198c7b25861344a578ca92eea321c9c5924729f25e548048c8b1dde48eca6b923f25c633b4b258ffb20764b2c8948d1121cd4b0e81a8911121a31dc5b197df16d62e845949739162e398cbc78ebd18f6243c489872f12121fd4c17827308da053c89f98f31c921dfca428b77095e417c8f9921d30965be4ba18eb1257a40c46548d1115564b0c67b83f52726117c6cc841921725dda961ca9512124b0cb76927aa33743448f357399222244c4849035095e243448787f50e5e4b1c41f882710661474b9c88892692551ca458273029e3f84acd90b51f5e3b0c94c93310aee173c8cd86a504163e043429144a06b243c488890d1212242c444851d1226522c3fa872f217e425caa39739104e20fc7e286d10da624444878fe11fae3e0285ad59b21695896a948fc4a5875b3c93dcc7724665e5491e91fd2012484ca6b98f8a8335daca0c56edadda479a8dbc6751fc236563888f7caadf09cc1314f7d9efa3fbe44b8feea5d358c4bc753bda19a3dc285ad04f1d855a6e89885dd2d353a562d48e94a8ab5c5cb3a589396c648cc9b597a49def402477b4f979d7e5022bc7cb7716fe57d4bc795b4afbf47ccbef58f9a9f23bbc971970b306f47c4910cd0924424b2a7bbcc77257a3ddac5dd8bb1d89546e48a87ab11ae548279acd0919d633e479a563d9d8257ccb1e4f77a3aa40c49184f35a8de3cd2826c1bf05324132918cc87201248c2878c087075e0e4ab80c2cb24314c9e89492caa4f30a649b658bb85be512aa1ad7871d794ede14c93b6a1bf5d0c9755231a42248c2967d58f2d3d4b86a9f92e11f1942ee774935d0725384e05b8fa2ab4f41d4b7a528ba5165862a6fd2332e7d3ab6b678ead3031481690294df233146f6bd4910329bf4414a6f56d99df24572930d2612db14bc61f392f0a4c30efc1e0891ea463539491857d9a4b65f6476252a9a3e24aa277bd2132e6e55f2945d3711cf143be7a5937121dd39ae91194b2a4634bac918528da2523d6abc1cceb2f054af661f891124165e9c9e65705921e30a4b825231a43e53e48f88f6b25533fcc6849220aafb5394a7c921f1ed652ce8f88d091eb648868739128a05f327481752e3a5c64882b25d2e319f951bea379220af0751bc67e51fd9922328a90acc8f242947be8f791fca3f347e48fe51ffa3de47fa8fbd1f723fd58768fc91fea3e334cc8f8503b9a6640ea894cd33225145160469144a34f23bc48a59138bee644a850d0a1121962fe71498be9d570ccc75557f783ca5fdab75cd7f2dd54bce9798914a25f1234897582fb05e243ab57d6af121d5ad6b5a890cb1f735fcc7d57b59c5a5ed2914c4cd245143268648908adeb0c2c9b053999eba4e62935c2ff24d553be2c194eea0f741ec8ea4f5dac323d72a43d2e71d814f269e49486a1df43bcb7a5639a062484a75ec90f18523af27c1cf832c72469ab82cc332e0a31ea94cc7f5222563b648888050e5e63b272fc88d08b95da61e795e8af93479c7b04e7dab62117a819c913122a23bcc29534180ba4d026cfc49529b148a623484ab1dc30f4c770586d895e5e5a6fec4431bfa1104c369426a25f12d4897520d922623bc8d090010f664a8295dc0971e45543e36d950eabab0fd425c82df086a5752966c4a9123d3c66385877f1e315d0e614890f122230fc8829742aaef2a5cc144f919f2248ca7ead451258d3af66199704ae0f0f7cbee54879d864a6ca4350a1892e018c1f282a11ba23ff4a018dad2141569698f95b72b49491e6439246ac5f30cc8cc5247a48e4664647538b990e40249085199a40a4664b9a51c3957a169455d504d80ae41328eacc3f12225d8cc83528590de5ca28a3c379228d5e1e61a8c492f0d5376bd394dca0872e343528b8a9c63364c6c895ac9c5f38bc718958e9c7338dc71c958ea95b36246c595acb20f5d04bd39108b0a7245446a98b4a9ab2c5c73155a5ab4a4fc2a31c3b128c55aa6b5494d4a59349248cf4db39b661162720c223044a3c3a721ce431c821b0287dc90b162a4c7c87d4fb5922623bc7d791a0a8f751ec7da5303a606057cb2b4e4bae3658c2b57d6af136e392aa85d66b18f542be59990ae9f6b3f442ee862f1f69392e725950aad5f392cb574db3ab12116ac33d8671d89474621584271e1d4486b729734a71b15f4477938ca0f75d8c9bd5811992e0f1464c502da63e4342884cc3322114a76213842b1e1d4ab659e8b3f03a65c42b6ad6d52e355c9676a95aca20f024c08f8106a21360ec8845855aa266152807d00f20b1526e4449096b16b))) (q (ReplayFast.packedGroup 6 0x207433b920d19523ccc4858273190e34442ea917531ee5a045bb84b903c642646d18f68ad032ca4486891131f624242be890f0fea1cbc7998b171cc6242c8048c7723e62d8c90e97df309647fc6149203187e44149059031242260bcbb58b6b16fe5a048b697431d7a4bac63d94f919163bbca6b983719d221049f4527d921e5dac9408feb1026225c9c687f50e5e60bc477857d0db664342ed88d51e2a6254a1694971cf657b482781e324fa087c95095432af13cce48789090d9617d428e88892a5e41649a493311e6545b65b18a952fbe2dac5bf890922da38d471b93072f9145b65b197df16d62dfc5948e63121a5ba48b692d6af934344be452d7a79e4dac7b05681af7e3d8c98396e92d9d592e97594f91dde48ec91f8c8b29ae33b4b25905f25514b6e97e91e722da38dc868578d96c62ca44868f612f1a4f3aa59cced2c96417c97194b2a82f2aacbd2532b99da592aa5ac273095e11b46ec94b4b1f7245468898fb121a244c488890916c62a54bef8b6b23e64874c258ba12df23ac4995941725b632a447890cd04e65a0468898fb121a244c488890916c65f7c5b591f3243a612c5d096f918ee3ac495e90312656505c96d8ca92012321c90888f1219a30fc9ed967b16ee2dfc96b95f523aa4baca7c8eef2c16594c1bc91fd19d260dca6b8c8b18f65dd4bc3565392122434488891331f623c4a0b8b632fbe2dac8f9921d30962e84b7c8c771d624af4818932b25b64f6cb3d960b190e40245bb8b7f25ae57d48ea92eb242232a4a7c8eef102634442398273187e549cab2908f2ca652d467498372eea3f1ab40ccf7321a225c409905f11aa176cb05870b2d02412494f90d110de3ddc166964f2ee53dde6748f7715564ba28fec47304e612bc166964f2ff25dcc9ff843531cd3f1e7e394d6ac17176c46a8813112e522cacd93e931b23ebc8eb52d7a82e2434489891112122d8cbef8b6b23e64874c258ba12df231dc75892bd20624cacc7d92db27b659ec6888ca9099e13348048c87242223c461f90432a7a4b5c9158ce929ca4a7cbc791d525d653e4c1b94d7191631ecb729787189230cc615872f25025674aed9774a53f204c594890d152a24247318b172916566cc6c8faf15561cdc94f90d127a559ee139967aa5af2e2c5c682372a7a4ebc16683f531725dcc21892d71dd20f1cb055255a4aa3b02b3dc1e3052a59eca75826aa96b09cc0a797f9296a62e296dd6f1122163ee8669009282e09cc489932b18ee2a548f98b63243a5f7c5d08eb130965be495e903112222dac594890d12125bc4643921108e654d465481ef03c607ac7b898c51a224b3c22d8cf7321a43f482f88d50bb61c2c7c09681209243444188ce92afa4bac8ea978f15564f4ab78d6f111e252bc39c87372b095bc6b9d92cfa72a0c1c1829776a82f31dc8f98b63243a5f7cc258ba12df22dac5948b151cc6243448591332b6a47548049417190e4bac75892bd2062484c65494f91dde2444489890929164cacacd8faf259e5bc44788897102623542ed93e923ae6362b78d0cd201232a46888ba116c64f6ca7e8ce9306e535c6458c7b2de25352967c911121a24244858c77152a47cc5b1921d2fbe612c5d096f916d62ca458a8e63226656d48ea9009282e321c9758eb1257a40c49098ca91a224cac61f8cf7321a225c409905f11aa1c2cb408aab21a25e94bc38c7b1916535cc7c51d7a3ae1c444168864a9ab30fcbc38a951cc6244448496cf29aa48cc6249043260e30cc61587f50e5e222428e8f7b15561d3c37e922ea82f2434488891312162424a45941711e2561439b94aea82f2434488932b2e764f6cb78932b121a2444489890b219a5cec61f8b63152a5f7c5b58ba116522c5473191332b6a2424aaa8c2b1866312446b8c7723e64874758984b2df24af481891d52012484c65496cf29aa31ecb9b9417247a225c40985db15564d3491c886d10d64c1c91792ceade32ddc0f18295013612e49e1d535202a53ac9e1816303fe089aa7ec4af059a11ac1fa94fd08be07ac0a396f131f5505ea7c8eef20123444a6b983719d211ac1fa94fd08be07ac21498faa9ab5e1cb7292331c5e38e4a42558591e21eac7298fe113a2546aaaac80524961fd4397901b2bb55376486890b22662c545948a951212537491c90d11856170c32188892aa93f1ebc396da9c97592c954d2e325514ba6bc792e91c964d9c9cc54dd987e2444a6e8f16a06b417ca37532ba656078c488890f12261cbc48487f5206a33a463b91f316c64874bef984b17425be4ba18eb1257a40c45b58b29121a0a547e3827331363c0c1358ca909a20314a57959d2e664f9475a8c8706f20fa4804809b242a4bac90d94f91a2260dca6b8c8b18f63af4ac295b52bb653527e3d32b1222244c4848fc712195616c7296ad1f1a5614918583799d6592cc1b55dba916576a75bc9091216522c487851d11121cbc3fa8fc50b863adc2bb90589f8f243c3fa872f1216551ca45851d11120a540f1959b216a3ebc94c85c31f8a54a47e3953509a2505a995c913206a33a463b91f316c64874bef984b17425be4ba18eb1257a40c4488932b25b6321c804921525d6486c8fe8ebd18f6322c79b8ca929ae33acb258d11306f417ca379836a3fb2d8cbef8b6b16ee2dfc4878b29121a2424bc795f51cc64d7e8928889162d) (q (ReplayFast.packedGroup 6 0x5322bb3c14703d646728cdc6790f624532adaca952b6940b648987f50e5e3f7c40284d12b9203149a555b59e9a4dbc5b18b152c322dac48595b5205a38dcad250fb962a2a5448490fb233540b65b18a95162a58645b5890b12123d3481695b4ac9f3af48694fb59cc62d8cb0c8b6b16fe3ed28b9c1bd04fe45ca807c90f1212242c28e900ead7b09cc14c960b04d21344b99545595562a548f98b63243a2424c25953128aa43bc82196bc9d975c4476f8ff0afaf244c39797d7209652a47658fae9c6b363c6c997d8aea73104614968b186631245558b63152a5d4c71a936f23cd38d65b18a952c322dac5bf8c29121e2444484936b2dca479c71c8e349eef09cc8c04eff92223bfc76256dba0f65b6a94fc089047a0f0c8e256e78972078c1498165045a5b9a7e3c4b12ab540f6477903c9e9b2d8c58a961916d6242c9cc8f4d23f95e1e03092fea5bb134496e51fdabea4ebc5b195b52bea47b698395a4a6eb2d8cb729375295a5b048f65813adca604c7188e392cda4f429b5cc412d724c84ba954dd892e5372788cb8b171a445ca4286ab1e2151568f98b63243a612ca98945521dd3ed6b678fb49ec72d8c5558f4b16d62ddc5bf8a9523e64874c2589092f7e3d8c9b591e6ad172d8c5558f4b16d62dfc54a968b2bea5ae476b96752e2e479ab29d0ef16d54b5e5b192d6ac1709cc7d150e996c63d2c5b58f4d273256d4afa94d12c914b5eb8d92a6ad173d2c5b58a9512122dfcafa96b92086466aa5ec0c32029509e16d9426a07b125c9a5903d061253aa84ed09d297a041a84cd3d12d3d44aeb988df922554aee14c80c12575416e061905a9f6b2aac54a89091ec24dac8f54f33a7c2078cc5b57938ce2243436d9792af9348748ff4e95957a2aec86885a71d295b6e61992eb189253e4b7296db1c9558be5558b772cf23104b0d916d2c5d48de5559236a72f244c7128e230af64452bc6c29521665e34719562fae4a58bac49ce290ce63fa2a6ed13b20795e7ea28808d0f720e3a8b6cb632fbe2dac5bb8b7f22d938ce8669490ab3f54a4acf52058bea405291bd22f28972d8c54a89092d3e512c71c8ed52a7a48da8b6d6b92de23e1ab92cc332e493df6487948b0e5e425c3ae875720363df2b92cc4118925c9271ace352e1d3c0e0f182951e0538d671a90d0a8972d8cb4f8e31295a56b4b3a944aa6f75d049bd8e31295a59d4afa578da9d6416a7c3cb291f0e2432725d21329ae5394725572596c62a5448496e52ea638e4b4690d126de5c92a25d36f1e2d3aa617395fd266a3aa4a2552db957a2aec9b7859f2e1d5e3e5b197df16d62ca4486890b162e398cbc75379af52440c88e9378a45f2d8c54a8e632d9e48bc4845367921a2d8c555890b16ee2ca454a8b171cc64d9cbef8b6b16fe24247b092db260e470cbc658fbb1f624529e1c09b27854b6e4868b63162e242c5948e6325b65f7c5b58b7f1ec24ebc8b65367ad9e4d9c96d56f196c62a54bef8b6b16ee2dfc594890d2de22422b3ccb63152a5f7c5b58b7f23e64874c2589092f7e3d8c9b5968ca26f170c89b5907987e2444b7c961b320e5d04afa9043245563eec7d8911121262bcb3c52a7af7e4a9c7b154d5921a225cbce4f8792162c548998f86a86b50d463d5785921a14a4bc291bd921a225ca4bc5db1fa54a1e2ed97ffa0c64122725cceb1c955bc6bc793d32bea4dae8e1936aacf363ec488967911825bc4268954d2ac95bc640988d511825bc4409890d0bb6225c46a886110d2219cc86871111822424489948b2bb646dc85a97ff250e525c2d185a129f95bc6b78890aa9fb239c4758920aee35c5cbd256f184e6244ca9a81ef1f0159e6b3c93db31f62444486890912261e9c3f896f10972026cb3d890b29164f0c2688f290aee5dc2b78d8fb1212244c3f887a712225bc4268977eade359e448998fb1a22242448689112de2321c5bb90cd195240248f98b63243a5f7c5d08eb130965be495e8c3f16d62ca496794fd12162c5467491331cc656d4bb191bd29aa484490294e525d653e4c1b94d7191631f4719890b12261e9c5d0891112121cbcbcf8aab0efe1e14a4294dd2c1e4eca719cc2b155638ca9e1c29503c64f0abbfcf292efe54ca719ca951cc62ddc5b196cf187e242491c9043260e563cb4f922fa45e38ccc49567992122444c7d97f3121609cc48789130e5e1e9cb3c81ef0cea54d426893972ee159e63d393b2ab3f567caac56f19f7a5bc4485959b2bb6584cb3c57f3921e1c0444497f2b1f763ec48a52db952a242496d96ceb1f763ec48989112f923ccc48498fb122624344889505121611cc9ed90cd11de09cc7da87390e6e4264b404fb5921a63ec48988ef1f6a17f42ff8faf2d013ed6c7d8f331212244c48695050afa23bc33886db121624447da847327b6433413986c10b1a5a2c96b90e91f5d4b5ec7d88ef2d015f26486990d0e22235440988970ce223bcb408f810f6a62fcba84da3ab8e62548e650998ce21ed47d792a121d15a0640993f49f6b3ccc48498fb122624344889505121611cc9ed90cd0ce223bc2be8273241a3ca480090e931f61eccba88910a1d33b342ea98f721d23b029c6c9b7269d3cce486891131f62424489857d121e1fd43978f33121609cc93e890912262444c7d890f271a23bc3fa857d2b8e409c1f495fd15562434bb5872f1f6a) (ReplayFast.packedGroup 6 0x242c444851d3102443c7e2952f257e402ab5ecfbb122a244c3d589092a82242c85b890f121a55544888eb306121004962555589a24e5cac250b7921e222437c90b6a523243caa0890b1112242428e934b310203040618fc52a263cfc9489190a2c7242c44489090a3a24547e29163104a20f496986751f0145264e891489f77244c487872f122a1eac48487f52a82242c7dd977909a203149a5955512193e9625984a91f49604e6248c29152a47cc5b197c91ea64874b0c984b2df24f348819813233233a482f96bd19d22454409905f1852243c54a890918ee3bdc3d188c10e0260d4c0290a718fa563c77e9098ad7b31ec77b5541a53a417c48495411222243c48a98fb205a321c5d08c2923e62d8cbe48f53187e441490589132d7a1e9c63b903120124844139953509a2582c06287f50e5e62543da87b306f20a64654921d213a612c5b596f92e864bac80f814f095e5514b0396d304e6053caa295bf1b7612bc236829923a652d4a7595db2172106cc3956d399ee3444c7c90d31d7a4d7c5bb809b043e0874ae796d2a03f24544898909253a5504c7d890f12225af43d38c77174247cc5b1921d0f661ed484e984b2df25d0c82f8c292f923d4c61f9105241640c43fa872f2c160314139953509a240b4c4a8379195233a480f8b7725264fb4b3d529399ee3444918501f92124a74aa08911121e2454c7d902d174230a48f98b632f923d4c61f91052416244cb5e87a718ee40c46548ce920be09cca9a84d128aa5be4ba1901f17424a7448a890f1212550448898fb28aa5be482f8c2923e62d8cbe48f53187e441490589132d7a1e9c63b9031205a40243fa872f2c160314139953509a2625406180c10f6a1ecc1bc8c87053232a424895fd2a264a4ca7582e51a225b6cb458b17111242fcaed909728a2436cc3998c10f0e106c8c3501f99ee3444918535f921e24245bf968b26be57d284ed1f3121258649458b172bb62caaaa0c2732a821344a9a554184e6242448a9541121e54d448987ab272e5614399941f0f7a52a2aa0c915253a204c139953509a2550448689131212235484e8ce9029e42ccaa2901f2de2243c3fa872f321a5f5c3ab8833269d5bc6b789703043a5d32b78d29d16c65504bef8b6b16ee2dfc4848913121a2454139953509a24274674881311aa407c6888cf7190e2e8461491f32f923d4c90e984b2df24f34a998c7720624024908905f19523104b0d937b25d663e48698aab2de25c9280fc915095e11b41f2890f0fea123c1fa94b5203e2224acd9097258e551cace90d528a2576c9cb93ff2c6942765d08c2923e64a745b197c91ea64874aa097df30965be49e68915102609cca9a84d1122654cc63b903111aa417c4868c871952242448787f5213a5c0cafb9085018a33dc75a90c706f2344491896532e82586c620990d0eda4f9284ecc2923e62d8cbe48f53243a5f7cc2596f9279a2454409953318ee40c4804921119525394486890f1212427439792812b3a2aacaed8d112de25dd461991092e7e4bacb6b509d96c65f7c5b58b7716fe30a48f997c91ea64874c2596f9279a2454409953318ee40c4804921119525394620961b26f64baca7c8aab2de25c948698d11306d594e9618ed32b595506484960b018a2454139953509a20a64aa0890f297e2354b2993e50ee21db4ad756539226245494e82732a6a1344484890f2a82204cb0580c50fea3ad446a90c70f6a54cc63b8299297e030c06084cf099a018c1f2905f19ee344424b8ca9174230a4620915529d63b340a18faf20565514b2989151026551424b915511aa243c3fa84af2cae42746e9944f11123d0c84b8833266a59dc42e565399d2594c5bb942702be08b4bfe5653955647cc5b197c91ea65154b7c93cd2c3640c491897412ca6315462b94c91daa5a92aa0c497122609cc48a890f12120f94a9a960b00c6134406080c32a264a4caa0913b0e5e5cccc30902eaa830304c2756d7a9f2434cc1b502f86f2243ca4c8f1d0f0e4142a64ce31295a532481784a92a8a5b5c0a495409cb724547f092f31cb63f9ab0ac2e71b494aa6a7c8eef1cd75c2c73584d125513a6e74d96292c295dc655598e52ee15d3606080c32cad450e8a1890ca4f7417cc7c563586f23aa294ed891122541363978787212d5ad6486806305320f94b5a904d253a57aaa4cc90f0fea448ca4c98f30a2651447d793451d9a3b0489d9634a007400c7c056ed8532443ac48c91511866242abdc5db112e19029b9d29b1d864dccabd4f09990e402478450e7818a5b8a7fdd73729f137f659f930f0c3e39eab68c7872931643e91e990eae6f4024b9b55d3a012484ab29cb63152a2424ba0937b1c722dfc8689652a8af1bf4a2b53118d4a4c42b37c86d2cdd513e488814f08da4274a27913f05b663ccae98e48af3f242448787f52f3d4b0e1f28e2f2e1e49dc04983af28820e92bcfcfc32f3e4b1ab9cd7f3188153a6a748c76b11743f424b988aafc3242c365890f0fea222428e97e12fa547b69d791ec9cff2d8c58a8b7723ce242c73f93d0a40b42d49d255aba5a656ac9024e93921e2424485851d122615f43fa88ef1d261b2c397900f2b3a4a6ac40d5290d9654d28b1c9090fea242c444851d22c662042bd90b49f7b243ca748fbd20554886a75934aabc312bc76095f32bc2639a817d4ad2fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x560c61491f316564a2cbb691ff28ce40cc5b1984b240660e463b905f19521cbc813875d2a8234449588b1719d23d8c7da93cd221240c491896b519ed47f648689092dda244c48a881311aa19c47c0890f0fea23bc2be8eb527ea1ed4bf093192b06519c8199839313a30a48f98b2b25165db48ff8b633096480c5b58c7720be32a4c5191fd121a125c0318e41214147f64888c3f220a409c90595411a2240c458b8e6325ae5d0cc568cf7246233a4236814f107e20e413990bd227d62b648682a1097261caa33c9150f56519cc105839922a1e9ca339838afc3243c48597e10a3a1b2c444883d31fd5506487872f12125bb42be87f5122a1474365888920b2425c94d97b50eb663bc7d7549ba936243a94ed0d127a14f1e45f8885278d3b76c0794110382119c76e586f813612e4c3755559e2a4242b76c9152dda1344aaa8909253a55044858913216e2e8448784cd099e32a4c5696ed195224542689555190e242494e95411216244c85b8ba1185247cc5b197c91ea6487458a961930965be49e6890f111247f48b18b772b365c8ca748c412c3640446148ba123e64a745b1921d2a822c54b0c984b2df2242448a890b121e222448996ed216e47f48b1959b2e4653a4620961b2aaa43345bb83e51952134464387f52f923d4c9e6848f2d165d4c61993792716491ca7c8eef10262354c6895331a22431476487352186434c1bc9513212e5144c1b934519d23b049ee8ea8a02333dc40995331a225a2cba990d318664de49c59010b15b2444397959d1556576c484890b12225fcc8048c8723e62d8c90e8b152c32612cb7c8c772e864bac6148c3f2c365f247a993cd121e4414bd4921129f23bbc86687f50a3a2224397934931f642dc5958e632b6a3af48698c7b315a592c04d849109724e0c959953f1b465abcb1e564ba24a2ddc87d92332f2a3444b2558ad99ee417c6888e6aad5f3b34b915163a3fa5bb4654891509a25554484929d2a82242c48990b7121e1fd45d08c29152a47cc5b197c91ea6487458a961930965be49e688890a3a0a5404d95f719ee417c4098d111556566ca9988d531a25c8c63b87351d36522486185f72062458c7e896af2d5654a4c568ec721a2167c7a694cf221202349188ce92c865e32c68c915102663428fed6ed195224542689555190e242494e95411216244c4878ba1185247cc5b197c91ea6487458a961930965be49e68b6b11122cac73191fd121a018c1f284971212439ca749155228547f65bb8b7f23fa30ccc1d91032716413467b905f102654cc63b900922124bacbeb975321a63444c7c57d7922a204c4878889217e5f5ca74882d0af64fa2826c90d00c60f9424b890f11120b9c9db92bb2276613c826834aaddb244caa0890b12125bb491b96ed2aaa321c484890f12261fd45d08c2923e64a745b197c91ea64874aa08b152c32612cb7c93cd1216222448a8ca9252233dc68890091efa5bb414a89152522204c484890f12261fd4aa0890b1112147446a910f21e6404a7becb772b363df4b459753188230ccb0d9103248e484493d90d30f4e1c049d986752fa548de48898811d6d4a466548aab2a82242cb7691332aaa242494e8913216e2e8461491f316c65f247a9921d162a5864c2596f9279a2dac4878889122a4a445948e632c8230ccc1d9103271657dc5bb959b245e5c8cb9f924729f23bbca748c41246e52caa74c90f0fea1cbc84b875d2b915bb648495411216244c48787f51112147448a890d2dda6204a9794e92aaa2e848f9929d16c64874aa08b152c32612cb7c8b2b1cc62424487891312162434b76988128fe2aacada8c29186660ecbe48f53279a440c9c58d110fea54bc9a580c119520a6464383e500c6441cad28eb3121a018c14c84971ba20f9404d94392286573c7c68dc09d672ddc917973f248e3acc67b927b2d52434cb9c9236a9d324443979299212e57247408fed0eb21d4c40988d510c93ace486849705323acc18492bea023491c93d54b39a22402464396a9306e52cc674923f202248ec83694e8aaab550448a89130f56242448590b7121e555426893972b09555648a955511a64a744098cf718522e848f98b63243a550458a961930965be47dd8c412c36244448997c91ea64f34485890f12125c7c5bb98a722663a7cacd8d112ea65a2c7de8c3326f231dc8cc8c7b2ba65cdc654927b321e48dc5948299221d629eaa089131f76555448a88d3102624443d58909121642dc48787f5121a51ac24b80632dda1774863988111ce23aca3f906310ba0f943de98a723115c7e48a955511a6204c487971f1d3e0a5448a88d3221f2424aa0890b122642dc48787f511121474c40910f22c64582b8fc295122a5554469929d102633dc6148ba116c6550458a96191f762444484890f12261fd45b5890b121a2caca359851092e4d2cb8f8e630bba056c91096ed018254bca788efd2c8230ccc5e90711bde5ac2c5ec911061232a40318497185247cc5b1921d2c32612cb7c8c412c3624543d58909121e1fd444490971db24624c5e8aab207a0fa4b2c8d113025555648a89130f562424aa0890b216e243caaa891511ae2424aa089132d7a3eec48590b7121e1fd4444851d219a424c83692c7269262048b14e53a72e394a849c91105ce123c849951308ad4afec7e82612f22115a887c9090fea) (ReplayFast.packedGroup 6 0x344493d8ce92afa5f7c0319037155621b443590d121dd55f68048c77190e2dacc258b7f2df24f34b0d903126f64844975923109a255f293dc3e51c6620c402f9036a9d332a4b7681e316ee2a548f98b632f9230a45d08f53205a402463b890f1226498c48487f5190e1cbcc178aab1a2253a458b8f632d164f34619910920624854975927b195240b48048c872dda078c484891324c653a458b8f63185231dc5d08b772d16442497594f9152a47cc5b197c91ea64f3481892151866242c6888aab03d607b489d83e505ce123caeb8ce929ca60dc869973f2dde018c14c9467069644bc2688259099a3b747df8db5246636bcbec91e71c6a0d64b8884b12bd6204c1bc9526a4f733dcc86881311aa49ec385966f21a6521486891e729bd53a64878889216e576c2bb94e8a91f017ca47934706961e1c7245263a4c6244cb7687a703de4eca931d6ed24c6094c0f6825d03d6096c486806307ca243c484849728d644ec7fe85dd2362635422d818929ee4bfca899155204e1dc43b6974ea363243424b92632dda097448781ed03d644ecb0f825300c6096c48489130afa0f943fa890b0a3a1b2c8d88e93287a024c08f8110a4c740b48048c8718ee30a48f98b632f9248744868b2b2516612c9018ba12df24f34818921116d65bb40f18b7716fe0a640f681eb00c6244c484849728d644ec7fe8ca90bba498c48684972e4e5bb40f681eb227651ac0f1829900c60f9448981ef121e2424444964109a241342668f0d2fae204c46a8169204a50f4c4e958321c63a9470497f0ac83125c03183e52696488406294e922a9498e4858b1726323f8c9318e632c825b3c619910925d63cacae484d11952402497594f903da07ac89d8497242231dc48787f518521cbcc1796ad2d8248cc9c78c7b21a6322c68898f93072392aae4d84f26d633dc869905f1a2263e2795c49700c60f9448787f526964884b0f80c506ea0b848aa91cb1e561cbcae488df28a21dc43b693452b5d60e667b95d719d1546eb2093191e995c7638088c12e3940b68169515122541062ea9040a05b243c4848915205a5bb448a891303de078c46b98cd2a3630a40f6896903d6242489d8ca9307258bc48496ed03de25a40f689152a36244cc6681eb227660e4247913b08ae1004a8b562f902654047c08c771556176c48a881320be33dc620913b1a222ddc8f98b632f922e847a9962f227646449108def07ca3932b17d62f2cf245b49e6961b2e4a4de463d8ef719d240fc418960ca05b244481698faa29324548a4914cb0731eac48787f511ae1cbc925973b1fbe5de424788e711d60314b9184570baa544ca04805f291e4d1c75f8e48aa3724544878909121a546cb7681ef03c6244cc66890d122a07b40f589092276125cc1c946b05323d3cb9391912442116ca3394ff1bea37b46f78f0d211e2304726959302d20f846de90e31c325fc2a8dd02d1221633648a87ab11ae1344c66951aa8cf46442009220b203402479b5839922a40b448758539d7e5f9ab76d6ed1226245447798531212243cb7689130fea2454477857d278e60e43389901122a5bb448988ef121215f4487867128ce60e436d82732a2a1fd475a83e5102623542ed93f52b063e043da90cd2542473493e92ef1d9a45d4c5f913b2a8620bc87e944127de60b46d2821f07564aba977c9092dda244c2be890f3072245440988ef0ce2519c36d82732a2a4fd446a9583239a49f467b87f51d6a1ed495094051a2250b4bad85db07ca30a48f98b632f924874a828b172c32612c9018ca92fc22aac97795fb1d362ca47e892c116ee4f9c7b193672cfa4aa2c80c9110e5e6404bb594192a1e4004906924f22ea1b149f488bd107a20dc7e691aaa39b243c3fa88ef0afa3ad43da92a1219a50b42ed881307ca19c436d82732a0a57dc8e695fd271a4e9c1d5934f1d9a45d4c7b913b1f5a550a9a7c37905ce243c3fa902b1d8657ec7e88f1d1f5244eca008143266a4d3c4db9498a71b0de4477867104e6243c3fa872f204e50643ae85d5293263dc9c652c1a80a4b02b40d681122955567679555283d5f8648a881331b1519e48489152dda60e44899505121560e6487890912261fd448a96ed11de15f475a8ca923e62434595928b2eda47fc61493c720be204cc1c8c7728ce321c819900916c62dacc25867111aa4fd49018f812b061ed4bf0931923fa2ddc5bf8aab2e924f3481892112a822cac48696ed121e244c48487f50afa519c81991f325162d8c5b5976d3096245440988d50ce23e044778eb527ea1ed4bf0931923fa2ddc5bf8aab2e92560cc1c989d185247fc9018ca9092e3904b5a8e6b121a2cac98c890f1f6a2c5cb9697271fc640ac7c6979e9cd733dc68892a8aa83244461f9743220a1cbcc80902725d66254aa08d1129f22c5c7778fb51d7a5b6c8698ce91cd64ac467b87871d7e1244afe987121b262eaba4ca9512124b5cbdf93d320865d22954cc7718524f348188c8720124844620891510262354b7686711f0231dc82f88ef1852243c54a89091866442462492eb24624aa467490d3107e20e4b7290c31c5e4b6cc6c93752e5a2c5ab5ac91312125bb42be890f122a23bc3fa9467102623543388f811d6a4fd43da97e12b065ad2720cb77121a2424b768915102623543388f81121e1fd4477857d1d6a4fd43da97e12632)) (q (ReplayFast.packedGroup 6 0x396eb7694f8a3eb4f3cbd28c3523e944ae1f48805225538ae7118e2b1cb553d61e6828529e9624e48a8e25312536567138e2b1b294bc615184b525e14ede9db890cadd7361cb75528ba3e64a2cbef50af9e024ca4857503b9a1240eabedcd092fb5439687291e2b07730d4c1d51f19a2247c2b32d665242940c68189214af535ea49085735acca4842909d7a9242558b6b3292129ebb3d74b16566bacd65cd2974d66b18f95b96b728c7ca5c34b844864fdb9fb64ba2b00d60124f963e6c7c8912aa373f6ca8d4e359b1638d2c45c48f31153dde7bb890aa337466c48a5519aa32244ac0cd8192d1947968f28aab26b23d72714ce292f693f6e8778fdaae3743bc59593d31fb65c6c486564fa4024af29b8d6f91d624af2b8dd71b26e24e62b98d73128e163e6402961322e1399e2ee8e66af932d8c9b793af2d956296a5898a50292084a96bd4eb2c15416688593d2a083410476152ad96ee2c5454a922f255a39fac56d8e32215429659e8b3f241e42929e3c915117a232c8a553c9ac264f22889d8fb24fa124487a840124bd4f0e9ed93c2a4c30b1c9305815aa266052a0cd0cd27b65062a5ad4b51215630e4899613295d43be87797deb02b0c04c0a54198602123c1f298fd08b653ac760805f245a0c7482852978c8e145c8d6525fa4fa497cc7d53c389724f0a9a0c0c32681495648590cd04e649528e7d27d1212244c866950512160c04247965b20c3544c8305671ace2473a933c8ef122559c62019670a77b124423583f5277a1172bbfc9130fe224543d3977eace305840f59670a39f53ac9a08ec0a4bf43e49105273921611ec9ea927304e6497cb6191cf24ce0b3425795f32a76571418892972bc1483624883f521e94ef68e793bca1ef43dc486576b91ba59ba756cb8b2be943ee87d8ed71d5940b648987f51fbd40a693b9028a4fb49f4c488912a533243c3979298a4bb243c397949aaddb321c80492eaa4fb245493e89130f4e5bb40f793b2a4fb244c487927d12221cbc92e88ef121215f43fa96ed03de40b436d976b03c64834a0c98c3103a1754b4c88d527d24f9c41b9112a05b40b48048c8718ee49f48f98b63243a63ec595928b30962dac92e93c726322444c5688131a2233dc46a966f20b22c5c73192d72e864bac82f890f220a30fc61497c92406482c81892112dda078c5bb8ca931f23ed4b2750599212244c2be890f0e5e1fd428e86cb11124162c56c90924ba49f4c7d89132dda07bc9e38491122240b4477890f0fea15f4ae3872f312a57f4c568b771f862d8c8f98b2b25162dac5bf93191a2240246438c77220a30fc61497c9243a612c901920b206260bc12e82531fc64cbcc3996ad2d8233a446f97bf22921ecc65496db1f6a474458b8fd12e5a4dca7e1d27d1226243c488872f24ba23bcace8908a78f242493e98fb122623bc48793c70afa244439787f5305e242c28e86cb1f86222485b949b053251fc80790591d0239b494d8fed0b861ed472b93d90fd23a4432a87590ea640349c08fd72fa94976b7681e31226243c93e89110e5e24243fa982f31f607bc92e92631212244c93e891124ba63ec688902d2012321c63b8ba12dda078c5bb890f28aa5be4ba192eb220a30fc54a91f316c65f246148f53241640c49088ca929f23bbc555829912d207ac39787f50922400426889cd11ce23ac910905d1d9e10041f488031cfa117c8978eb7265e119c2388ce9306e434c75e935f2d162dac58b90ef0a3a3f947654eb79226243c93e89110e5e24243fa890b1d6e1474aed949b0da24d248278f7b1d7e4cc42e79136a0032424489927d12224974c7d8d11205a40246438c7717425bb40f18b77121e5154b7c974325d6441461f91f316c65f246148f53241640c49088ca929f23bbc14c89690e5e1fd480094e912162c5cb458ebd21a660dc67484af08da4cbc0a797a32ff260fc12c81ad31724f5c77652639026225c46a85db10c23e04b5b886710d222fc36f86d90c62636aa74d0b72bb549768168c8724fa63ec65496ed03c62ddc4898b6323e62cac9458b6b17422444487890926be3af48698c7720124874c2596f92e864bac8828c3f2f9230a47a9920b20624844a7c8eef12d21fd40f78d11306e33a440988d51f0220e441f90bf217a573492e890aa4fb49f448987a72dda07bc9d9527da4fa310448994e911de40b4487926318ee47cc5b197c9243a5bb40f78c291212078c12d81eb04ba25a40f6825324de44eca828b172c32612c901927b2276123ca8b840108ad49ee67b905f1026549cba394bf11aa34441bc927b27ce33a4961920b206232a491897411ec6586aa47d0fd092e5e7293ec91329d2242493196ed121e1cbc1f287f504b607ac12e896903da44ec93e82e7091e115ca479512b17f204c4778f81229262fc7d754e9a05a244c93183e5152a47cc5b197c9243a5bb40f78c2912122e840f181eb03da3d4c5bb913b195253a4620957d29d23104654890f1226498cb7681eb03da44ec0f18b7723e62d8cbe48c2917423d4c81683e5201231dc643921d12120b9c2478e3f2a2e55546d28b292fbe0dd4859840116d6612cafe934519d243b45bf96f927e25144b3a95f5279a30cc88490311892485497594e529f2344422e98372b62434c861936b2dca5b3cb878e63216a2c5aabeccf720be204c46a85db1f02) (q (ReplayFast.packedGroup 6 0x56d48ea96ed190e40249b89801195253e477792b319ee43346cf809b26fa0a4c61f94bb099a4844a6b8c8b286a5dc486298e32fc6056cbd284b32e2212240e3941ca18b245440988d52cde244cc488b6318ee026c93e8a951212442c9158f8d2f4a5b2459e8b3f29a24c840e68c2b0fea4a04862857b2e464304418904aa18b244c39782cd122a4314ae3913d31125382b73c90d09225b9cac083f52baa41dcc058ec4b0df49ac4868293122a204c46a890930de19c448992670afa617c7c093f5117e1ed43d993890d965cb494d93c91f5e1b047908e3b0dae1a3482497ff1b414e2648a927d30de2354b228813121232a48048c77152a49ac5959095251624348198b63309633a482991f7190e242c58b96c3263259c47318cf72cde5b5488597bf2c9e6004a7295e115564e22b22c915315e2422c37cce920be49ac59590952516321c5d08913195262445b1984b26e25be46cd8c7720126004a728aab30de2aac935890d195233a46cd8c77190e2e8454a8b2b212a4a2c489989116c6612c9b8900930025394b7c89151026417c46a89092ce2626c67b966f243e442c9e9951b23aa5bb4a7c8f6b20764b2cbed9128b0df2c5473195b523aa5bb4a7c946f256633dc7b5903b25965f6c89452b3a19a243414981e324fa4f6cbf4849125665b9c0b284b930de3b04a89919d2be207fc16f964526fd366e48689130526245440988d524fa24244608f370fe21e9ca998f81121649b426888eb11ce1a2cb07857b202a472482480c10922366c87a55e1a0be487c6748ca923aa5bb4a7c8f6b20764b2cbed9128a95749f48668f7108d609cc9a0814f226252acaf054bbb1964882935c9151212225c93598fb1026244ca5d948b11aa176cacd95051f0a3ebc8db890929162454acd8faf1f0a541446a8299102649f49a096711b2a48147f7966f216a6364b9185290a2e191c26888e7308a4a1c18282c3235a3decc4c87510ea6376a8dbd1d709a2239c92f8d95240a46dcb379049250e42d429485170c8e3e04414882f235a45948569548a4bf49f49ed925ea3af245446a881325e6475c9f4526d922a49b4a864f8fa4fa43349be8f7108d6078c14c82731f1e4d040a794eb260644c4a558f6905b24992a5dc91324d663ec48a881324fa242cafc96c311aa176c866829926823cdcb38904910de5194a5d926b16c62c5cb0c93a116ee4b4467485db122a235440998fb121659c4824886f24fa5b0c7f78f1519ee0a644898f3718ee32a47c291f3243a612cafc8f8d04e64024643890917425be49b8980129ca63d4723990909a2133c2668dc1222e59d495b82c7230e571c1b49664b1eb49ac2ed891511aa204cc7d890b2ce241244378fef1e2a0a644898f3724fa4d04b6195f91f1a09cc2398f81211e63d40f592ff2be64ff4161980731ce07ec8c3831b227d63d6674927d19524024643926b31f60a6448589131e6e31dc5b191f3243a2c5cb0c984b17424dc4c0094e52df24e845bb92d10bb6245446a88132ce2412443796c31fde3c5467b95f91f1a09cca9a84d1099e13346e095832cea599416398f4a9770b348989772a8cb24544098fef1e2a23547c6889724fa2424477857d285a19c4ac1989d074a62fca328739312963d61b49186a743245493598fb121659c46ca85db1226225c93e89092742388c39c852b31ea1b6c95094bb22ce160ca9b58f5922649acc7d89151216414c674927d2d86235440996712cde24248858cf705323cdc63b8ca9152a47cc5b1921d162e5864c259009190e2e84b7c9371300253946e08aab27314e866cf809b122a242c139923503c6176c46a88132ce241244378fef1e2a365414c8f3724fa4d04b6195f91f1a225c86091b721aa423cc5f95831d9a55649d098f51f164ff41639187099a0f7caad968eace3433493e93db2ce1370682f921f19d232a45d095f523aa5bb4a7c8f6b20764b2cbed9128a4d762444895403af064cba864d4e521913cde48a87a7102609cca9993b309a2391a818d03119164baca7294d71e6e4a32c28c90d05323d3c24b972700c64aec1f2927d20b66144a018ec11b5a49ac7c68dc0a51b5e0c94656dbabea5d8a864d21f2dda47c4a7c90c9259561ce64594d72f6a1344908532fa5c64c9ebed903b264d4a3682f928ca593024c7aa588992260eb425284b3072a62249644f858dbe3e127f1d4d72f064a32981c37506ee4c0caf95211ae16488c8f892111fe53cd667b8f34b19749f46c398ca9f87442c55593d2a51b4b8c94657b5ae16488c8f88f5b242344a4734d05f2fb5432688c9128a51b47c4bed928c9e6b5c2c674905f1e694ab695690d724653abeafa8eaf2d713ca693e980728ca023447789090afa3ca48648faeaccb59d4b2483c7210d5f1648880592f894ae693e847325714816484948b0bb6235490251199ed65f6a8fbd09523ed5c6677d91f6a12b4a2c84a56b9adaa4896b1892252d71562e48680632b1610b4b8c59019c6252b4b3a5735990e4024b9a911d2f5148f691e97373201416e14a905aa1f72cac54a8b151cc643ec486516b8b3e5252b9acc3f12225cd4bd497a7af4e4c826edcddb22d5542e875950aac5b58b488c9664a86b30fca1a54bba97639a290ad4d721d6542c64551579222122c1a89156a3c74024b165041adaa4a9a9cfd39f20813f6e5b18fdb1e99) (ReplayFast.packedGroup 6 0x5dfcaed849700c60a64c8a8f85165651ac7a7972725163ac4c2596f92fd6134426784cd2a664b8463b966f07ca49f418093db276e64449da905129d6117418e922cacdf33dcb379049221621ac43797292cda4e1c58a8e632d7254acc0094e5243e47c496591292fb63daca7c92eb2e8260ec55598511cfd5faeaed926b092e3e14b93946b0532018cc8a891511aa43341f2881324fa0c049a580c3276a41244379729258a372c91095f305c25fac1d795e4a70f0f94b2d925b270e024c6e595f31f6d3e1693595db0532018cc8a977f122a235493e89131026242444b959b1f0a522c7d791d709a2239ca0c97ff311a36543b78757252e4812aedd77f122a235493e926b1226204c484890d112e176cacd8f8529163ebc8eb84d128324124c468d950ede1d9c3b695db237a406c36c92b6aeff245446a90cd24fa49ac48983e510260c04484890b08e6596cbbf849700c60a64b3895f92d866454824886f2e523b1495c8ec507ca3c543b3876d25924774c8152b9b21a56bca3587710ed24ae49c384d11b9652a476082e125915dfe5d091f324d649f4489989116c6487458b961930965be4758890b2efe31dcb2d847319524334804905f19d20c0488e8c87121a605426891df04e649ac93e89133122245446a83e5060224240f195f72e0662340628f150ece1db48cf917127ca4924964906aa3bf5e3ca95980129ca5dd4c1d97412dda53e4a3791deb02b2c5c5948e63121a176c44b8ba123e649ac93e891331222d8c90e961930965be4758890b2efe31dcb2d891511aa32a486690091026417c674911d190e3c0cc0a8b772f1e33dc7a488612a5621bcc00972929ca3d94b5f921f2d9e48ccc1d97412dda53e47b5903b25965f6c89451dfa3e24b2c89497db1ed633dc247951308b95dfe48a88c11026242413989132efe23547c084d103de54d2935c91511aa49ac486927d1212204c8ef8f37206619c414c964524e6244c93386cb2e5a3e049fa93bd1f5e210441888390f6a1ecc82485110bf663fca3d93c89e6f49f48ef846b122a204c46a926b121a0b3425790cd1e6e483426894bb028e0ff4bb3902308294836935890d23be244c9068c77152a2cac945909530de620c5d096f9122a2354409989116c62ddc96892731e6e5bac8ea96ed190e47dcb279009300232a4a7c8eef2cde33dc4848aab2422535c6459435315a2454489926b121a2cac46a881323be2e84c488b6330de2ddc94592d1241a49cc79b96eb1f7230ac94089090fea433493e82cd268244c4bb9886f20964124b9185dd2b8e5d9ca558ec11ee262146ea58ad962a39fcc56922eadd749f4166928b1d5e57d4731953d162a52ac1fe96eb20465dca7dcd1df122649ac486891511aa204cc48920d24e63cdcb378cf71952433463b8c87165647dc945909530de620c5d096f92c9e4024c0084af24fa0b345b18b77187e475499096ed29f23bbc90894d7191650d4b648c551c6252b471c922b1cc62c5413993411f7244c41879773223e3754ac392ff1e2a0de49324f37a4d624348ef93bd24f949ce86684af24fa0b34235890b2d864f54939814f295644c420a96eb204721bc811520da4fa245440988d5121223043f887a72a663e0493684d111d6239c0f78ec90af6483414c8f372c1e4d2c48591c901824124b4d94baa3bf61bc5bb89151026235454a926b16564a2c48689090532477c819867116c64b44866891324ce15f4c2f8f8127ea22fc45e87b50f663ed4365972d25364f24b0997e10d8250947e88aab1d924ed4b3793a52bc23d8487d93192d9e4f4c8688ff1111e5a12af0c91511aa477c338964518ee321c804926b165647dc945909530de620c5bb890d20662d8c96892671212244c2be8fb50d96204c9fa87b50f664a6c360972d2fc2584ca128299219a4f247e88ec9276a4e94bdf964f300233dc67491d52bc25bb490d53a5971a4c1c34193a4a76b49f49ed93b51d813ed68ef96451952402463b986f16ee49ac595928b121a40cc5b192d119d24254c4191f7190e242c58b93192ce2398c9538cf72c9e6004a728fb52bc1477e6748a9524d62cac945909530de620c5bb89151026417c46a91f7190e24245d096f9122632a4b27989116c64b448ef8c7720126004a7296e71f865b9c935890d195233a48ef8c77190e2cac8fb928b212a61bcc418ba12df2593c804980129ca2ddc489989116c64b4482f967124be2c5426784cd1cc63abc8ea96ed29f251bc8f892cb22525f6cbc194d7191650d455590fb25593f0e67b966f243e47c496591292fb63daca7c92eb23aa3abcafa953d1f8538e67188e3932023e42b73d26b121a32a467491df18ee321c59591f725164254c37988317425be4b27900930025394489989116c6417c4858b17263259c473196b919ee475490f96ed29f23dac81d92cb2fb644a28efd26b121a244c14c89151026235448488c10fe21e9ca998f371f0249b426888eb11ce242cb078e470af647248ef87b92875366eb649901246561be48a881311aa49ac486927d30de11ac9be8d9b0ce20b3425790cd1226499cb738f711f024fd4ac18831107e1ed4825986b1d92423489892651e2a6414bdc4d9ba4d62434c37937d219a366c26894ba9b3749ac6cd8c7717422a545959095251624340f1891331222d8cc2596f930de3e3c58a8e631556)))) (q (q (ReplayFast.packedGroup 6 0x245482f8b6323e62c54b0c976d24fa32a493589110602244cbfb8e3f19ee402488e8c41190e2424a829693152a47cc58a96192eda2d8cc258909122a54145d096f924d6310483d8aab1e995a4e5d096ed1d6253e490596931ed55e4ec488912aeb743340f1926b12220f9493e83012fee393417084972d8a5f1c48596c32cb609ccb3f91cfb122244abfbd26b12225fdc48a890d24fa499c8e783e50602242448988d50ce25d6c2ed86db2a0a242c23997932fee245446a926731695e4e13988132d0258fcc4e87b50f664a84bc98915102609cc935891107ca49f418089133136078ca139575286e5562bc9d793291e3a5cbe296c504ba3764c7357f796524254bef890d201249ac488927d223a310448a8c8712122e844898ca911aa176cbfb8b6330963ac482f88132df2482ca7691332b364fa458a8e632d725d8cb9a95f716ee3e1c96584d1139a23ac473941919ee4bac48a84d110264334935891124fa0c04489890908d652f48ee96e112a6559c9168831106a20acc798f812c1e3f12975cce929ca3daca7c92eb20f6448463b93212d9a1fc446093b3300a30ac91986750a3a22243808f1120b54b2ebfb8b6327d257dc5bb8f8724fa49ac6208911223a2e8459490952fbe3ac4905984b2df22434a769133162a398cb5c97632e6a417c65498bf18ee41ecb7694f91dde4b2c67498d319ee61ccb668aab245d4b2e866927d1952402493589110602321ca378f6b23e233dc96593db1e3a3bc424782e72a2e44a402c959308065f6cb3a845d2f0648ccac89214a0b740ac3a755f7a4fa49ac6208911223a2e8454a8b29212a5f7cbfb8b631d62482cc2596f9121a53b489993e9162a398cb5c97632e6a2454409905f195240246438909052a57dc67b905b09a252f467494e51ed653e4975907b224231dc99096cd1182601461590a721a2505a82dd26b122257dc67b97f720a649f4620911d17422a5459490952fbe2d8c758920b30965be448694ed22664fa458a8e632d725d8cb9a8301122a204c82f90cd0bb623546548909317e31dc83d98732dda5b34a7c92331dde3dac555905b19d247a42359131157a2aec8e1962722d552f6866927d24d6244418094bca7d32434935891124fa0c0448997f7188244745d08a9516524254bef8b631d62482cc2596f9122a204c86685db11aa32a48048c871212596c9f48cf72eea13444e688eb11ce3c0c74b93d516ee21847a481ef10da21bc74a93b32e5231dc5558f65300245b4b46977eaeeb245446a890d0bb65fdc935891124fa5dd493e926b1222596c23989151026433418082cd095e053c993577599d24334b2d93e919ee310488e8ba116524254bef8b631d62482cc2596f920be32a48048c87317e31dcc0097752012321c9358c4124fa244488e8ba1152a2ca484a97df2fee2d8c758920b317e31dcc00891530965be440988d507ca244c484989b2e060314b2b92eb2e825a74b0d8c2b0fea3ad455590c727a6509cc1e56579952595abbad4e51ed653e4975907b155645b2bbfd76324665dfaa76d26b188249f4488911d17422ca484a97df2fee2d8c758920b30965be482f90cd1952244c48a890b2cb653b4bc797632e6a5dd426889cd27aa552c0f78ce92766539463b977324fa49ac488965b06024e54aa58cf728c15dd693589112fee4334485927d2cb64fa467b8c41223a2e8459490952fbe2d8c758920b30965be4a76978f2ec65cd465498bf18ee61ccbba96ccaee741ec72d53e9a4fa4186180848f20c151866748f6aa9db2ca458b8e63121649ac620927d122244745d090952fbe5fdc5b18eb1241632a48048c8731363c0c26898bf18ee6004b4e96ed2caf53e47779656ad3b62fc63b926b17422a5459490952fbe5fdc5b1984b2df22434620890920f65ae497e910b15563f6aaf6c1432a895fdec488912acaf417c0f190cd24d62444afb8cf701360f9493e8301122a11ccb2d82731ed633a416690b3095e053cb2b8e3322625fdc20a85dd2c4e57b4437969cacff59fca7654bd88d652f2badd75b122962fe48a88d52162244a9eac2732a694c9e898845d082a21bcab34f6b9ed651bc993577fad9a61ce8048c8722425bb4a7c8eef2d9261cabdaccf72f69416654a89092bea4894a9e9058a11b42cc846526b922a49f4935977f27aa235433898bf1026244c7c08831053252fcc699048b17f24549ea977f24d6450448688971226473cc5f53d5a4d64f5414c94bf122a2354866977f24fa244c96e881331a65184824913110623b249f453d592122434935927d12264f54a45977f219a11ac18089151026634cbb994bd09a2566c6ca98d8a97b52f47385773921a0a7c8de876f32194f56bbf926b219a49f44868897059a11ac48a890b27aa38cc89897672ee61774409886f083a2354430577fa4d62454484881307ca5dfcc57891324ce15f4a3284970532235433894bf2b066274b3895032e5a3d3cb938f291b5a3e4ab38d27d121657e4b61967131ce4a148245465b15e2454bbf926b12260f944868897285a473cc5f94652efe2454486891324ce24242be9502a8cb242cc48989b28ca242c93e84732bdd62fe486891510265e4c46a86710bfe62fac57d77f122a62bc484577f922a204c82f8ce924fa49ac180911d190e2a548f989091742402448990cd19522354c488b63243a) (q (ReplayFast.packedGroup 6 0x9ecaf18fa520e612a4bf298412f7a082a9a8c08b26a24624a1087ef0fea600c83293df031e12a410597e51c2a0afc1c5533d87f64cf28bcd07322f13f3e6be8d852ef5514e8908cf720be5b12823d0fd21e952c6c4898fa9c735b2471c9792af1f2d8cbc79053296150562e786a50d2d5e9e6f18e111c3e247ac11c91511aa608a95ad2b5122958de48a98df2a3d3fee48a87b50cf24532a22d4451ff559a6ba096692c6e5e9aa6ccc872dda4024c0094d8a8af612c9b852b591aa4ad2a47c9150ce223543d388ef2291427e485847331c158ee6eb963aaf0307bc8478f8112253b56489908d90264232b61d24f0f6a4522846c67111aa423447788d50ce26274b61890d0db63b5404592dd04ea4f8cc11825d03c607ac0f687b30f6a44ec95097811f5e4fe47649491213e243cab09727291e176c86e961f27ce08ec763927728ae082a846d5c324d55c9ea8998d4af0323542ea97812d31374e6e98dcf04155b0ec4896c2b0ff373cc3f509f81164f8c97f9583213e4bb2c3fd8911ba644e410556c3892e244cb61808b122623bc33888d5227261fab61c90924fa5b0ca829726b0ff018c1f2829928b650b413a987eb0ef364c6c78d8b05060524105823b21ba61dabc0cf3f2f0144e6409989caeb7375cbad5411921e30ac88e9765241550ae97f942b1d81603ec07835928215ede05b8262aedb3d2c4868b2922665db2a61c7f530053c2e48883e51e164fce9f98ec4ab4702dcad15887a43a612ca9898871cf1641eb7c8c3f2c36641cba094c32da95f0e6c98d8f2f865edabbeca972ef9451e1e782c7210e59448a34f77808206fc7bb567da60e59f26d3c9132952369c8ca567fa5ba07ac9d15487a5fe521a8e7d07501d15e8e4858149095e5e8cbadcddd04153e961d483c90116243c3978275016e04641ef8edb1dd252943c38ef90fea3922774c119079203a2864d6b9219153ce2669538a38f13444779312ae27410c98396c11ef6146c3239712ac8707acb2151ed96c65efc8f692a6a0832d8c994921d1e02612c594890d12162c54899974520815ace48596b32e55446ec708f70a3ff586496892dd16c547be8f791ff22362d8c90e517b921611cc023917aa36b021408991b4a6c7242c2369362a4ab242c141890f008e11ccc7093eb24aa471ab4bd1d522120c0461454b1962e52c2955c29f0db609aaa31c90b123e556c23b91c6a6af49249ab8fa2a28b15848a2946325556246c488912b1af635c9355235853e0a549d34ff3a0f658dcba04f2596523c9448654818b065202c31c72f0fd6618a7adcf5b09a23fcaa03c28f280d5e4eb6696a1aa165a84b6458dd81e6637299cc889267148f663b96c9247944f602f949e9e4b242c58a8f24a96357d49ac9398a2fb0454021835322f93b9e82f97daa4ab3dc488851bf8c9246fa84dcef121355db6ba296b8b17f42cca8b52ddb122244ac8ac4d103de1ae47824ffba1d6542c8f18ffab1ab123cc6a4f6b891e0b9cac94ffb9ff63daabeec3572fb93ffe48686d91ffd5aee64390092d7541a6594890d12162c548998e632d9d5366a7c8f6ba9ca3daaae0c0b72b813f8e23884672dfe42a47f15667b106599a85dc08b28da12a485d50c9990e600488490c8a88b43acb354e5b987e2444b8c8efb19524024643890f185244148f98f53241639e4c00984b29ca5be47b597431cb54456b91959d222938fe88495f52c324b42833c1e324d64a0c9ea57c7a6425b168f194e52d923fec7b557f7a0be3daa935d1f324fa49ac488830107ca5fdc24b96c52f8e59d48338b7723de38fc67b9445201244746208915190e244c65494d916c6487482f953120d22c54b0c92d12f7e480475d991524ce4b748ee8ba119d25644afa961b26425ea489090c8b22b245446a926b12220f9493e83012fee393478a80630532645471f881310ba125cb6297c7317e5db4b939255095e20c4c7383792a5949569358c41317e31dc93e891106020f94bfb84972d8a5f1cb3a906716ee47cca6c8b63243a54c48348b152c324b44bdf891511aa393478a80630532645471f881310ba21ac92a966d2eda2cac73196cf1ec241ecb769009190e47bc9008ebb300232a4a7c8eef20be33dc6748f6aaedb4954834890924fa49ac488830107ca5fdc24b96c529b2245446a8e4d1e2a018c14c99151c7e204c42e886b2dfa56bc31586292eda33a441a882b1dcd41a693589112fee0f9493e83011c9a536486682e12cb609cc97f8ec102865514834926b12220f9493e83012fee511426784cd29614956866926b12220f9493e830112265fdc72682e1092e5b14a2297c7122a242cb6184732cb609cc7c68ec524aa4bfc7608089062e0c6c0a1913d2b7a5592a6cd8911225419e93589112fee125c93e83012f8e0f94b6290670542245446a944506a20d3c7268f1500c638fc48981e3322a5364409885d10de5e4c2689267246a5a5c13b94f31dd23e92bc9c90924fa49ac488830107ca5fdc24b96c52f26245446a8e4d1e2a018c15099151c7e204c42e886b2dfa5d6c86681e32fee0a84935891107ca49f41808e4d05c2125cb6280632f8e619cb2d8273239e363cb3f575baeb64334489809b05c244e484688311d92430289ccce92eda51ac89c9415208e0894a758ed328a63f3c7cc92772aca63cc32e8829105e4592bb6d8bf18ee) (ReplayFast.packedGroup 6 0x9d459f8b3d039a534414c80b7122a4eb48e2946d295230a4abf989116c65c6477d8aab215e612c9019319162a5d1448581e316ee4b448f693cd31ca56dcb6081eb26ee2454ac590cd26b20a6499d8ca9121e0f54c71968918ee4bfcc3c805d1eda034c06a8e31291a2a5c18591e7122230fcba18f611fbe4c84b1c96ed1afa5b24a7c8ce92d763bbcb569402a8db384c13684cf123e12a410888d50ce23844b1f946d1bee54548e551c5922a02dc1ba82bf303a42ec84784cf2696204c95a53ad967e2cf40e694d131c663949f88f6d29ce0f9c9d6533bab164ddc04598e531c63e3448a88d5267607bc8e2533ba6ee022cc7298e31f1a245446a88131bf2384a8e2c915227258fc1c84df9922a19c495a963f2ae551263d5951ea9536394ac598e31f1a4ddc045931912160f3cb04891529523644b3694492952562c9bb808b31ca638c7c683cf313e37e41bc891503d623548a486711c2537e692994b4a89351241c994512c5552a6ac5937701166394c718915079e4fc4af482c706f2594448a88132a5958ae409962aa6ef49ac9bb89130f5624529bbd4a7122649ac98c8909167a2cfc485865f22664ddc14c89152a3e234c40988bf117a3dd4a548df924d6245440989131c8a1cdc9794df99222125c031946b0bba0f946fc532fa4224cbc67b978309223e6c67454a7922649ac93e890920da0c04a5394a8ab17562c48953ad810a539c9d6809307be4714bf2891eab17245446087a72ac9384e13a8e12a42f0f7490b4df9922244cc6fc958b29e259b2a57c909295e49aa726c91107ca39326bed2dd122a639404598e304ea590c2578f8d1afa51341ba8377303644cc4868913238e4cea6bed8e525ba022cc718913122a582413a9643095e2cfc59e9451058a0b2c83a93f11da652d46be936511aa44cc48694d1039a41bc98f92dd04ea022cb2182c505964fc4a5a8ed320ea51444899609095e1cbc7bd925125ea49243fa9803232a4f5c6cc933b08121344c4b506f922241bc1858497130e10248ee820b2eaa5f941bc931b26ba133ca6e57558812645c7ee506fa6ca4c7c899890d1222125c1858061292641bc13a97551bbe270c928575592224d94899931f121a125c03094f71bbe524c77c9754a96b41d4af99486a6774b74b0482750116590c25798e531c63e344898915267652d41bc987b28d20fd424792dd04ea022cb2190b320ea12bcc7298e31f1a5842a34d469289a4fc448882c51da61cbc83a948726ca56dc98f9338a96b245446a92dd095e022c13a914903de19cc33a8671296a56fc8159133082624349ab92d8a677245446a84af011609d448988132676245440988d525ba582413a808b2c8612bcc7298e31f1a2cfc1bc87b330f651a4a2693f128a20b1420990751fba521c0f78ec926ca5f84444966d25f617643018e9d22c14cee8a495652a4e624c99d86752c9a40ac062841328854cee48a881325ba09d4a939681261609ac48591332675510ea2192d8ac230de4c3d944d27e2103ca43830b08b9394e48a890924d6204c98687ab1ca538e65b18e38af135d8cb9d8c40a6a324546c3cd871d9e361426888ef139a4d44484927d24d65e249ca96111026234c6fa90fd1f4a3c9c93e94f518ee584487e8d871b0a5e246fa8ded31222d8c54a91f3243a49ac469933d10264e544848ce91742597483393d516ee07bcb9d8f491f02244462090d11556423cc198493092e44748b690ef2cf2381c654968d2ec63ac475d92332d9a514a793c90d28fa24447228f270e2a3f842ec8f811d865c8c84791449f4b23bc13988d3139a134499b81ef2a694d4647792dd16c609ec268933d19d22e844e68d871b0236140458ca926a25e2422c8457185243f47d282bf1556535405b93d52e064c4cbcc93291e025c9cc8a8b77121a2ca414f921d310e3ac4968923511aa176cb7c88132766559c75093e71cf64f34bc08c7710da3d94ac78ed12bea4204be0820b28a6064c990891511aa30fc89d8c4125ba022c5b18b171eae487448590fd092e123c19e970d121a2ca467b95232e76417c40993b31d823e0463b90092be6423c65496191cc64bb4c0e984b18525afcb7c90c89f4b4d4447790ff29a94d4647794f3011613444e688191bda37d49a898331f4a02dcbcc9301053a64549d993ca9f4b23bc46a84d104f60f249d48f8103de54d29a8c8ef29ab1344bcc829f016e64549899703267a33a46c38d8529aa5e2448784d1267a33a405b970326266454bcc829f29aa11642338d871b0a5e24594829d26022aac48894f31b021cbc9a88fa50f9a5d14c148b17152e57ccbf992c728a242ea7d2c911220a32a45d092dd16c62aac994921d09a24c4c780984b2df202dcb818b7725a24dc44869799053a4c0499e8d85187e53cc67488eb11ce361cbc484591852119cb0d9351100a200c64390091f4a5ea4b24907329ca57d476f93211c064484b6796ed246653e4bca92e919165aec7f197b4a9ab2354594890d1b0a244496e808b16c636045d088191bea544c7c08cf729aa5cec84788c120be225c2ed8c7725da37f472d535189a2116423398971b0e3614bc489110e5e4b7498980b711aa2434c8a9799053a53cc045827b139a23ac4738ecf26a21f4cbde93c52e46162c2ea8f9722455ef66c38d852f121164bcc92dd016e0a7498089110116))) (q (ReplayFast.packedGroup 6 0x56dc48a88d30f56239c4758ff49dfb40544778914ab6f4c6448595b724ee3bf448980c524d62444402963312121344ad287a10fe21bfc74789150e2a234ca1d95cd1b65569698c890b2b4a0224adb92771dfa244c062926b1222201482387152266243459e8b3f0cb2197c484963331c66394941906d122a234c3d588e711d63e847478f830fda3a8c4908f8d117a58ac20394cca50731dc48a989116c6244498c890b24fa638cabf928b24d64a0c5d08b151cc64254c258913263e44ccadb9277208e1c544698fa12b123c3c7e898ed1856641c61f96f92c3658cc2688db308d633a49b8922b2d5a32a455591132b6a33dcbe35047ac6649f498c890b226624342688b3d21ea12440d589132c6613444889319121649f4823926b0e2a2424c7d8b3d167e196432f95b72196201448a88d311de239c4759661202a4adc80e927720c61f1c3e08e61018a533ac7dc81312294c66c48927d2c66134498c98fb06023a5c40c95b89d2f58cc59f8b3d26322434c4898fb24d623742ed84d124fa0c0474b81e1241e457c9ca84931d425afca7a95aeac672454b1988c12a9a5592ac5c8d5122958ce48a96333122562cc7d927d060249ac4869133121609cc97e930f167a234c409963703de176cade958b121a44cc485989131f658dc0f78671102649ac469927d060211cc1398b3f167a193432998e31da6157c9f88f671f62244ca9a8e5322964f1c26684cf27c251dc45f83c703023dd4852954528e209047759908ab7b5ba4763927701121c3443289131ca63a5c3d584cd099e452c84795bd314a0604a3b55afab5e559c78a886f24c158de93588d31f624522b19c9152c6607bc0f188d52272022cb1b98e531c63e341c8891310263e0445e88bf2b162434c03890f0bb607b40f5913312162cfc59e864d0ca64bf498798db2b162434899890b1026639446a920f167e2cf4aa9930f1dae4fc4c2097bb219e4e6c9d358db9d8e5afc9f3981d0dbe188cbfd89110e5e636ab19c9152c6e022c96e958b121a44cc4858273167e2cf432686532c66547c84791c5122a0f3c489890f0f5602dc92a51c5aae638048e2551f922a547c3d589129c0355cc70093a8ac67244cac5890d2266242c48a881304e6483c59f8b3d2aa658cc2548e7329f637e49ae84cf1c3e391a6fcce7311be58cc847958b121a44cc48598e531c63e3448a92dd2616204cb1b808b04e60e4ca288df91dae21ac80191fb27e221242158421084e56c479f919d2c0a52d46f4845c9bf358dc04598e531c63e341c98e7311be58cc254958b121a44cc485891510265afc15f8dff1bf24c3c97e8ec71da644cc48596bf29e64b740458273241e638c9ad9133121609cc59f8b3d2aa6050c0c090752a9e03a426793dea6b7551498890172a6a4d6c12184cf244e63a2739d633211e562c486913312166394c718f8d122a4b7498588132c6e022c1398e732b162434899890b29e658dc9078b3f167a554c85d958b121a44cc48582732c660804a18890f095253ccc7298e31f1a58dc045920f167e2cf4aa992fd261e0e1c72a83e9242e2444397889725123b4c9f88dfb239542ee85d84cf2b162434899890b04e658cc847891510264ad4a9a4e73aa8a3cfc0a18e730952423cac5890d2266242c48a92dd2616204c139920f167e2cf4aa983cf26ba243c267955d10d65afc84792b52e8e553c71082d91f9139ce1c99451109221acb5f8dfb239558ceac5890d2266242ca7998e531c63e3448a963701164b74139920f167e2cf4aa9967f04220e4410698072c660f249248f3f0306243c73984cf26ba5654bf28e1104820afcb4388d50bb641d404e92ab0d2139ceac5890d2266242c73989151d9236049fb98431ede3ad47d78feb1b4d39ce739958b121a44cc48594f3122a204c1398b3f167a554cc218f6f30461ed4c75919f07d23954bd380b704d939cebbd8de91bda116272ace551ce64fc2b1bc3752c6e562c4869133122a242c1bc93ad31be5592b1bd0752be62cfc59e958b121a554c899890b04e60de4a798da7241e022c9d683752c6e6394c718f8d213e4da44898379275a022c96e827306f659fc10890752be63b24b4083c9122a204c9d694f304e655bc13584cf053e5e9caca935d1c560904c6785db1fb21ccca09809d1e8a597a9b4c913122a204c96e8ec900764da407487f5306255bc13584cf1b7212a49ef4db9853e244c1bb98e531c63e3448a8379011644cc4858b3f167a554c10892d91b7251449f88df71c0a38acc49986b30ea244284fd2dd121e0f3c84f4e058432565410b8e05073d369e48a881311aa4532b1bcb3d2b16243459f86530c9a44cc485827301160de49d68375122a204c96e98e32a3e58dc9e3908f117e593483a81810306244c92a8f75121e369c1e7906d01d236e48885255922a4eb4139951f2c9a060445f8813278e022c4898f75261a369c39a92f2a75b4eb448a5707a49e43029add8e531c63e349ad84b52e0e429284fc90b121e427c0238473122a022c139837906ee57cc9d692551bd65272867c3c907a608f49ae94db096a433a6f5c37d1bd6506c6dc91cea38b36fc9f853ad83de23548a44e158952084470a8390a24f247c89383672e0d534645e8914a44f489c260533b8f5624529bbc1ef3199562eac593772676244c1e483d331ca638c7c698910116) (q (ReplayFast.packedGroup 6 0x3d4cc488b63243a235424b8ce92012321c654808b18ee58cc5c695312df24f34c0094e51e9e52dc04e8f229e9f2cac73c92d11e9e57d46f297c12cd25bb4a7c92e1092e2c5472895991bda1172970d2e12fee398c1c896cf079248cc854950b2805493693c945112265934487872f03c6235489d8497139a4c64045827531220de4926961f103237b4928989d25fe56643c2820b1d920184b7a94f712165eec7d78ef9217a566c7fb8ffd24923774c3e5345841a235489c524f84ea022c48788d524921fd4c3e806321fd49e646a913b1226273498c808b04ea62441bc927903c62ddcb26890f23e647bcc488b63243a30a446a94dd19d24c6448987ab139a32a413a8c7706f2097412884cf099a2e847a9924f25fe4d148f08cf7089a417c89c981f289a0ec4a9f8f191eca54c4b7c93cd29b238fc58a81a32eba570293cd24d10326274c0f820b308e49e44898ec5211a4c4a927c9130f6a273498c808b04ea62441bc8ec900c25bd4927989d303e082cc2390ff1d89537648989cd31224c64045827506f23f74257964330f607bc0f181ed041653740f682753122022cb2190b2a9bb5374a48913b2dea4d84c239080a1670964a6e508191aa09d4c48808b2c8612bc8408ec530fe5d6c8595361a632244c4e684af312209d47ee81ef11aa0b1497f806104a243fca28964d29ee4d849a98ef912160de492c890f0e5e12bc98d92491112457287fc08b04ea6244c3f975b092e06e2b26d64d139a244ab26d64d0f56244a7bbcf7712155936488964d03d607b489d90ff11aa49ac13a808b03de61fc6d78913092e6244c54908f2eb65e1c76480611f5e566c8c55787a5fe0b8472658a9ac9a23540f7881322a142ce24b90b3292262a4030829f274e462ab26d0ff122624448468e1324d536be87f8913122242349358e1324d6244448581eb03da566489d82e11c9943fec48926b011609d487f8daf24d6244cb26931912163ddc7c694f31222125c045837903d607b40fc959922760e44170981d2f0e0f24bf282351b6e3b347aa50ff842a082c0f788d522715936935881304ea593495a8e129d9b0f8c8bcd55b22f136be48987b50f66624498c926b011609d46d78ecd263249ac1bc90ff1b5e397c935908f03f24ad470950ff9d922444489808b04ea624410690ff03da4bfc6f78f411c993b36766908f249e6382766c20d06f249ac4898faf1d9a37cc48881ed2276125c04584cd07a6115c752838d1bda5e1cad392fe9be7078cacd89111d9a07b489d81ef092e49ac13a83791be65e1c11a823f2dbe08f4031926b01163e341c883c92b36235476682751222524c7fe8e0d26ba485cbd384cf22aa41d4b9682649ffb3ff48c5829f265937ce46a81ef1222016ca49835d1b620d847fe918b04a2094c12792d50bba0904a045787811624447c68ec5071e6074bc397d0a8075aeca0157f799d233dcbfb4e5f91aa244c935891126320de440c88ad227243fe7648497011609d4c48820d03d607b497f913b249a4bb487f8e5f04b251448618f43249261f26d7d89124d6022c13a8215041607bc46a91389b5736ac6d780e8acff2ca47ab8e791cc65ae26c1c29f0db64702c70c8d51fc2454298cc7a7122558ce4899633263223bc48a5319922a4c64c70890d2266242c6c1967f1be6361cbfd967f10324c6413a81eb1b8e5934ab44d87ac6659fc6f9881931c2243498c88e7167e2cf432686531222361c99f90751d3222f481c533fa67e31dcc7d8ba126324b745b1957f1df6243c48898e1121a44cc58b961930965be4ba18c29187e586c65497191ea64414905872f2cfe2064b19890b1b0623ac4738b3f167a193498784d131ca361cc0d93f720ea33a40f1903916ee22f4b6092d11f9a57d47fc932123c537cec70890d2266242cb198df326a159feb19933f31c22434899931918ee242c6c188eb11ce63ec614957f25ba2d8cb8c8ba11ea62cfc59e864d0ca64c3c4878efb09a26394b3f8911187e4414397920b1026631440993192c664cfcc70890d2266022c48598e331ca4d446f88de9272a40e48478f8d071d63166c393f7303641d40f18ce920722ddc45e97df2d8254c49688e991f9a5be4afa8ff92c365d0c9908ca923c7478cb649737243653e494687152d754e5605b93189b0f63844869133121658cc2688d7f2eed59fe4098b3d31c22434899890b2c6613447d981832632022cc70890d2266242cb198d83261e09d496e84d131ca55a484788a7114659fc105913b1b0e176cbdd9075281155a698c80b720714cfe40988c1263202dc81cd63331c22434899890b2632645446a8f80b1c32454b1998e111de244ac70d3192c66134498958fba632244c13a963309a2245447798fb03d654d2c7dc9152c66244c4778d831ee263ecb1993191226245447784d1121a44cc48598e108e6645481c933f2ad24e54c62829f21fa23542ed8dfd2f39360e98c963309a2360c7e758e192164c6423998e12c6602ec83a911b26a13d1e7a38914b1f74c64b1991c7a38e245298cd63309a249f49359319121644cc48698fb1dfa125c180891511a659b4031946b08ae17742128fa0acdb3bf498c890b10de21acb36972924f93e867d094f12f9e0d34b364efda632242c899890d0532244cb1984d11dfa49ac4888913100a1c5498c890b167a2cfc32c865f2c66) (ReplayFast.packedGroup 6 0x5b54ba285db2a2a2c5c781989b319a401488557a192162c54bd091332daa5d142ed95152b362ca4aef84d1319a379434098c32b1a6134c6b55df83c60a842ed90ff24d6577c07680ef3212244488987151fdd549e5bb951525a23c047a597a1162e566ca9384d128fa4b3c91155278532176c87f926b1ef249f448494a72292549c6f2960b318603b407789111c6a40dab8dc90d16565c6c9458abb26de4b445bb9515054258cc0f196d52a225d1407680ef162a44d4bf48f0322161344bb594a72879642687f926b1ef249f41809567257e40da802c6812b1944ae93e830108e65c5c9b78abb24d64cec48482a1092e018ca3e98671b264f84895924928e24014062960aa73349ac99d989116c649f454a939921de2c5458b92d108e644cc5bb96d52b3654549e98f031652078c139829909a26334a2494a71ca63794c84908f31f2626cc5189111ece125cb988f329e8751341c8945124923d0a82cd5f520864162734c03b007e49f2b16d62d23b15c2e777970aa4475cec4884eff92122a548858fdaaaef55dc4844e35893a38d477f570bae16488c73491f0a3b722248ed57c9af9238dcb3e57c9952e2aac59498172f925ba2c72cb6325a23d84b5c8b8b171a639498797baa5cb0c249a856ffa00e3d5c9ea8b14a3d72ca458a904123d641ea8c5cd8b2315420e485925b2105601eb0d8b632daa4decb765859921649ac045804730b257e4c03521f990e123c249921f2dfe4b92773d551206b5e0c81a8ee723e14cae99597daa317244402c8d8924d6462c8be90fd237d3dae7b589109c732d8c9688eaf1c7144a6c488b63225160665b198192a364c846cd9792a3c337dc6ff8fa8aedb5db448556f396ee2ca448698832a625bcc73c53bb96c65ae471c5157a2ae4eeac3ed1092c71377683a8ffcacfb2ca448698172cfa48ca7fec08b079e03a2a1acce929f2486c90fccf719d2417c90f50c1ac3e5b0c86051d998ee4024b1c5129962a242cb0c8e632251385e14c9318a8c709d4b215305b08e082a94ad2490fea4a52ac5d30b03de562c8a457efafde4c14a3150f186f243c26e4cb292c6639e27b0cf612c665b3a6e2d33b06f249649354f0f9e1e37146e4820ca3172444180918aaa73022ca9c8e1707a60e42a18c90b0506050ca1851199ef645627afc5d110da3d7c9a6526d9226391493656fb850606fcb7d521fa43e44648f85129a5a23abab62d7412d895ede13a97b6b16f078cc4898b6a22762448894e539ca6244aaf6c1eb312257b28f8d1f12251512ec48944a9e67624479950e9b12243a288ac913222a24529cfc5f5273d48bec48922ea107420c4855707ac3e5c1c48a542bb12250aaa43d075290d5e8ec4897a2a4db52dc93658cb84ea4c5286ad61f21a94a5694a8908ae7b5cf448455a384ea568a700c08b1c02245289cd139122946d68da8908a5f7205c97d551baa363f6a8b6d89122d951e613a9478a183587c860553b86f254ea7fdd1a71ff5501e13a9406b0c7618c4895643b122590a6c2cd8531955a2ec48968aa4f349e48ec55c5b1225712a3ac1ed28e95a86b509434af275e4ca1a589bb122626aa9dd4510f6e54ea7add89116c647cc90e5055b0963ac482a588f9fa214acc4755ed84e657b2bb6cb152ed93f6e594890d27a63f6a894d1291eb55c5659598912e2942f6595989116c63bea7d7d89116c647cc90e5433a8662452c3fd87f12294d169a28914a5774aec48a564dac9a245276aced512295b0eb618914a9fb53f448a561f91aa24528a3d14712294b269648914a8fb51f448a502da05a2452c61d8c31229499e9338914ab5756ac48a4fef9fde2452925d24b12295416a828914b217642c48a540da81a2452940d28112293d567aa8914aca3594448a5423a8462452aced59d122939167228914ad335a6448a4f899f122452c6fd8df12293dbe7b78914b0f761ec48a581fb03e2452c2fd85f122950b6a1689149c5338a448a5661acc22452b48d691122955ceab98914aaf355e448a559bab3624529fcd3f91229507ea0f8914a64b4c9448a54a3a94624529d3d3a71229412e82589149fcf3f9c48a4fdf9fbe24527f0cfe1122940168028914a8071ecc48a50a990362452bfbc7b5122939464548914a5c319cc48a5669915a24526f2c675122952de3d38914a1ff204c48a4f4f917e2452927c8eb122949364738914a4f3208c48a55d98cee2452a19d43311de244a976d2ed008e456abd8d3e32f61456ea39915a9e170a7c785573d82325cf28f4cb1516522a548f48909121a242c91995051741462e7b39492a3270314b91811523254f3e485890d22662ca458a8dcf174215f45558a9726b24f3a6e7c90b162a2aacbb64e39a64238e2a17c115285d5856488848f2c29469683981a2a1070a0c84191a4a893512448a4dd79bae373c8c5525381160f3caee925325fd5376555935921dd4c6605b936ca2f345e44855345816e4aee95d8913139a4d1445688a9256a07bc709534592262734c48808b04ea4d140f5820d11aa44e29a2c913139a62440458275268a244c4e6931901160de446a94dd079e576489c95dca9bb235489d94dd12261eac4e6964d26320de493c924d04ba094426784cd174244e4a288913121e1cbc6149891011609d4105924f2c021dfc3c28f4f11aa018c87f4f4fa622078c5bb91f323de))))) (q (q (q (ReplayFast.packedGroup 6 0x43d47a590ff24d649f4268934b018a030c0608def060225f47b889111eb233a489894d32ece17747cf4defa1ea6244268934b0182030c48480c5122649349278b631f5e2e849a08b152c323ac4b2a984b2df254ac4858f4b19ee32a482f927d1bde488497f96e1310233a47ac911d092e018c962845b1b9651ac7f79341162a43d448484d126960314060927d018637bcb708ce91eb248849628dcb28d6125c48592ff3102244c926924f1e9643fc9358f790fe24724b8e943f18563c549364fef98ee3fbc7a5891321fe49ac7bc890918565644a3f97cf2eb13fbebe0926d2d8a3c54990990d188137be87a84d11b0a33a4484934b018a4d0458a926b12264cec7ac8497258a116c6f7926d18565644bbc9592a4db393487a8ba131222d8c7d79341162a5864c2596f92caa5f04758952b1e9633dc9358ca920be49b463b944524d61c549a08b1521ea0a64b198ba11e962aac87f8f7931222a5448494bf1fde5daca788b2b25393d66c488b631f5e43d45d08a952c323ac4b2a984b2df254acb198f4b19ee49ac489933b19522aac82f927d1212244461f926d0e2a5de4bb18c771856511499096c51eb25e94c868b2aa68343d414c891324fa4d04a3e84d1308a0c149a8547da8fa43d4c48926b12264cec9d693d5099a133c1399449211e529c93e849700c6629496b9492a8fb4b5c48850f59226545493555c399d251127a5c91324d624247a58c2b2b863d2c615926b1226242487a947d205a619287ac48f24fa3d2c6158e5309a243d47a58c2b233649ac489933b12124c34486927d1ca61344967890b2b365c8cbbc848f0602108cac9831f23b9570e48894b128fa40b28cdd26b12264cec87f8f791212469c8cd95c32bb253027a5d26b12263d2ca8a8ba09e9762445b18faf1e96612c654961d24fa3d4c77f944b24ce4c84c8b927d24f24b5c26894192225645e488911d24165be4b0d99172c625eb27a5caab1e023d2cc2a8b14ac634484b16544ba4ce2aacb8d989116c63ebca25963124d6244c99d90ff24fa51f4c268e452d1558c6bef94b130965be4b0d9917264258c48b6544ba4d649f4a258c7724da422c48884d12831512e65494f9122649ac93e89092896410c9d7953d20a66404885951531a612447b384d1269643d487c97909ecf244c935933b21fe3de493e8909229a624c6f298c33099634e489926b2a2a2ddc6548aab3122417c93e8a951212243459494b127a60c04c698f67303233a4a3791f12fb65e0caa8969f2dde39fcacd92cf1ed61344c668de531855bbec4896eea89732a4a7c926b12265c6c82f927d2bea4c84a258b772a2a078c14a93c7122649aca8a933b24fa242495f84d1319a624c6f298c330994f1ea58911d31a65b24674946f23e25f6cbc195512d3e4f1c26893c2a78f24342ed94b1122649acb19933b155662445b190ff1ef249f44849449229a4f1cc498e53211e3d3c6f298c31de262dc8f48abd1576470c2d485a71f55512e489927d28962ca424898fd24d6244c99d90ff1ef245349bb8e45295e1cdc7f053779652613493e544b995253e49358913267649f4a258b1526ee32a4a7c944b298a5c6cafa932131222d8c7d7961d1ea6555cb7c93cd2c364424b168aab24fa2a5488e96c920ee5544b4f92332d9e4f4c9b7971720c141de93e905f25c647c4bed978331a633a29bbc91126ee52c2933cc41187e49f496b84d128314b5e489926b1c8a4cec87f968a9dff2aacb8d98912bea5954821953d162a615477f5917a4fa447493591212e6e5b2463b908b09a25062b45d4af0e6e4bcab2ad71b2bea5954b45547d892263f493e58b7a4fa0c0423998b6a57f124493e911306024afac7ec4d1234e444c9a5830101860304c7e9726b0cb613493e5855a4d6244c99d8f7924fa6154c32947d322e1004201951525ad61569358913267649f44889377a4f2444c1399377268213447d194a701826152830cb1524fa41842689267259d418693e8b1524d6244c6549449211e418493e847307ea053c83b82cd08294186b2d90cd20c1512e82f927d28964b8c8f897db2f0633a4c69926b12264cec488927922263e6c26894a6a4f3244c8d39278a89732a4b198a951cc65c6cafa8aab31222d8c93e96cf24665e4caa8944b247141868309434a4f343fc9358f792336242448992793185567e02f95f2a3d347a448a54afa95e245291ad23512295c76b8e8914ad6f5adc48a5397a72e2452a8cd51912296436c8689149e67204c48a53efa7de24528eed1dd1229463e4e689149f3752c493e84911f353b9693e8301312212bc166846b03c63b948c78f3327c2567c7e25661a4d61c5487f8f792cc2399c42e5529921254a4139890b266217dc9d8571b95565c6c48951c39212470c55e8abb297249dc87f926b1ef249f4a4a88651de21c34b7e571bb1222d8c87f926b152a242499d971b24d64cecc488b6324fa24249cc8abd15764dbcb8b91c3297249dca9389092732470c55e8abb297249dc935989116c643fc7bc927d2f4224249cc91c3157a2aeca5c927724d643fc7bc96e92daa0a8448491c3157a2aeca5c92772e2e4dbc935933b21fe3de493e8301092e018ca3e986722920d340f797cf225650fc8168ef0adab244438a88970bb62192b74d399157a2aeca5c936f2dd224248e1927731222d8c9358b291e02) (q (ReplayFast.packedGroup 6 0x3b2405a94cb31e2114422a97e71d7e4944414904b25e23f1a6e6d26b1b9a4e8ac1fd26b2a2a3e9cb0f91a722920de4c1f9009190e62440458c7716c62c5c7ab921d2c3a242c1418ca930b230a448798770756607cab1981d072254e4a288df70792472cab681432182050c8e58e1d05460f9c70d83a508be025ca16818331423b02860d6a32b960e945bb809d012e3b04bfd8ec9299601747348911218241b4b0c8f4f233e612c96888092406481caad906d2c3e243cad8844b30a646aaaadd80122fe0704aad96490962437aab6d26b1f4e587c8d3914906f254548e598910116242c1419859121e55b41058e1122ee06f4aad95d11dc60f9c70d83a5319239f404e90ff2c02393c95a97bb29a23d3c93f97e70dae018c7e68910a2ef49ac4858283230245dcab595b11fee5b748368e4cb0ef49ac7d3961f234e45241bc98910116242c141987724d654547d3961f234e45241bc983f12160a0cc2091731b8608f475298472a720f24ae892e724d661046db837930b20a8c1f38f552bfa379c79782d328b63cf40318f30a5cf556c8bc907322fe050c0fa845d1cd2032497392f6b0ef3b14841987f0292378423384712f8655b410590ff30ee08e495a849528524d74ab950dfaf7e437ca1a56a387ca5a8ac1fd26b3122022c4858283307e5eac236814f095e4c6cbcb8f8d2cc60f4c1e493152fda51348bc95d108160f9c22f8e1b30915cb6a8596ed1e125aec81a5859a4d63e9cb0f91a72292500cc488379291e545489c98592e5a09d487f90d51d92022c1e795dd2e5e3de493e92ff27c549f693580b720f93de693583cf1ef1451e93591a72a4a43fc8a34f7986f252dc84356a7ad4e49ae555989116c643fc9358f7924fa2a544848f4b21ea2e84b19934b121a2ca4a5883012cb62c547228e95287e3c543868faf2dfa5e927d7ce9521ea3d2c5d0989124d62d8c7d7934b2fbe612cb7c890d2e365e2493e94b1223a5d8c6158e4518824c848908eb12a5658c484583011952244c87f8f792e125b94b9b943508d647742ed9566adfb5bf4868834d3116564a74ad0f52c663d2c5d0989124d62d8c7d78a9526965f7cc2596f9121a5c6c594965b162a5e2493e94b1223a5d8c6158e4518824c848908eb12a5658c448589132116493492784d119ee4cec6548aab121221ac4368e9527a25c2491e96e52a1254043f8973703de50d4415883510665d5c94793310a2e62048b24e459e9649ac9a5890d0e2a6432bb1d34b121a3d2c935891326762424bb18c410e2a3914bbc940d0aee5d82bb1d71b21ea2e84c488b631f5e4d2cbef984b2df25d8c9358913261a596c58a908b09a23ac4a95927d2962447459496331e9633dc6548aab20be54d40f781e32a022ddc63b922f1f125b346c296c49f134d2c48681e30bb6596c48581ef1f1225a40f5908b09a249ac97f94eb24de3b24a518ec2aa6b596c4858889121214749a5890d24d63d2c7bc90ff1d3e244c3fa930d2116493492784d121ea54d4c408fc50b7a170cb91947f2a5e46cc831952931ae39648dc85a30b423e04a6894fcacb7422c268934b296243d4489927d2cb64b94bbb508bb1222d8c7d790f517424d2cbef8eb130965be4b8d952b24fa52c488e890d1e9632a448990ff24d63de4845944918ee40844148839287e33a438a8c412ec6514c9908e5318554086935908b18ee244ca24989116c63ebc87a8ba126965f7c758984b2df25c6ca95927d296244744868f4b19ee32a487f8f7920be2424810857725e638b4389930d318650fc6158c4110625f0499096c4a5e7244c48490210af649ac99d90ff25e55b1667496c4a043408496b8c40a043394c615902124d6422c63b8913289262445b18faf21ea2e8454a934b2fbe3ac4c2596f92e3654ac93e94b1223a0c044868f4b19ee4cec6548aab21fe3de482f89092ec64c84b628ce908d620c4420943f0e1a1ef4a388ee527c22ddc7b296fd2d954086935908b18ee244ca24989116c63ebc87a8ba126965f7c758984b2df25c6ca95927d296244744868f4b19ee32a487f8f79121260ec7f991d9204243d45d0989116c63ebc9a597df30965be4b8d983b24d6422c63b891328923ac4a95890d1e9633dc65490ff1ef2417c4848715205a50fc61588312b8540866209793247a5cdcb8494350fea20c4a1f9021122948f663b97932d9a5cdcaa8923d2e155c6e9a58b2921ea58cc5d08aab2e3662445b19058a6974d2c9a092d718814d069a08b152cc2244c935934b289220c4674927d1bde44748458c7731222d8c7d790f517425864758965530965be4a958f4b19525d8ca2993211ca630aab30cdef00c64d2c87a8ba126822c54b2a82991e965984620914d2642394c615514da4d64d2c8458c7721ea2e849a08b152caa62445b18faf2c32612cb7c8f4b053237bc0319661188241ecbb1849724fa4474489933b275a43fc7bc914d294e5124758952b121658cc6548aab20be2424b6494bf24fa37bc88e926b2696422c63b849721ea62445b18faf17424d0458a96191d625954c2596f92a563d2c654976328a633a4920937d07f653acb7154bfac62514cb9b8b7719d253e472994bf248220e44208eef265e30ac42e83fb07fa5544b4f871329d648bc7f08fa316561444b125661a1fe49ac7bc8715287e59826f7d34b25ae24429a5d341162a) (ReplayFast.packedGroup 6 0x2a5c94d932929ba33a490e984b20aa5be4c0094e52c425ae483d96ed29f25e4cb5d9034af2749ac7138e252e462a5ca6e91a7174258ccc488b632d725b3c9ac8aab296e31dcc0c9793185248cc1e78f79232659d2b10d26b12220f949ac8aab2c424f4c58a8b292c16565cacc4f07a4d6469cc4894b72676402463b8c8706f23b247138e2516ee2d8c13a8ba10e7214ac783926b234e52dc1bc8ec92c3e3e9c98c8fcb25fe384a98cd3191c7a14ac48795612c3e225c87f8fe7274e176cabd8e651d0640a2783cf0715560314b9187d10fae4d649948ca9152e43bc90e984b1d625be4952926b06f2587c14c91c11f96243c79186d90dbe43fc8a894d11e9e5472791d61f1f96243c14c8fe7274e55ec04e8e651d063c8c74352a59fb65a34a959801254a402463b8c872c3e2e840f592ff1f96243c61491092dda53e477790a30f0a1dfca42923321d6542cb5d903520be33a491d8e332f294a9695592a4a147428c4875319a4d652dc99d8fa71952469c71e8ef90a566244045900918ee0de4764961f16ee2d8c13a8ba1053e4c645559359016e4c4c9948ee92382133c266921d23de3f2c4878c2931de1454ab08f53152e2c5c9dc96c121d23d748ff91e719d25efc71f952b30fa48cca72972c9f9749ac0458fca9f4f49aca5b808b06f23b24b0f82751f4e02dc95592ff1f9649ac8d38ba131222d8c5948efb155642bcc2596f91d6202dc9ac8e3d1df214aca5b933b201231dc6438b7704ea58cc4878c2931de1454ab093cd152e490c58b93b92f1e600408a905f1952605c67491092d8243aca8594e52dda3c5c784923a9f4f14ac9524fcb879e44e4aee51a7a34e3f2c7d395252c3e4524bfb94032b763894ba855bba4d63e9c8d395bb2c3e4524bfb8fcb121a500c950989101160de413a86db2a4a5c1cb6198f1211e4e7c71491750baa242c79f88370d2e4f9c78f9245221a55ac8bd890f0e5e4462addd8911f4e3f2c48691a72c3e4524bfb9403254256ec7d391a72c3e4524bfb8fcb280654947129750ab775b0cadd98f09dcf53e477355bba4d6587cacd9175313a56eaa92d26b1f4e43fca92943312223f2c48691a72c3e3b54b4085db256a3feca01808b254209d4a02958305b651047b6882f105a20a4a618f6f2af2430c81596d92485560e93589111f4e3f2c48691a721fe587ca0282750116560c76a9821285a0f949f783a51c1e3e3402c8f731f520a3c14e836126ba36aa904d4f92069578e48882e707ca123ca8b913b2bc64822a92d26b1f4e469ca9289112d4e0f3c0459147282241fc1419505286257ccb0f8ed522724bb2a82cfcb2a0a243283fcfcb121a54144855411a4d6022c87f83cf2866469c13a9101064e594495a5433a4d631044888fa728663f2c48691a7121e30acc48941116c641fc2be85830b024e746548a971556603448593cf26b2410463b913326424c8c8f5961b2c5a5cdca1a890f12223bc476a926b121e41fc2be80c5079e3db47bf507fa4d6022c48783cf12223e9c7e5890d234e587c36d8ed522925fdca018f7925423db4360940520fd50cea19990aa4775a84aa8923b25c648fc99591f0b21749ac045990b122245047e5890d1f4e09d4b049891280a587c1f284af21ba50b4a17948124d6469c7e5890d04ea624c7b7987b2ebd52067d391a72c3e63c48a456099d924a6a8a0d90b22822442c85d26b321658244878fcb29022432c85d26b1216642c8d3961f2c7e49ac485828301165e8ab1fd63f24d612bc485960930b26244b0b974b029e0a0c985890f12221cbcaff926b121611b48d3857d0fea5464c4a825330f6531cb4193f2b0b349ac485828301164d5494d55ffa4d60a0caff8fcb121a587cc8584af2f2e3b14c20823f21b94a6eb218e329c2f385c9354fcba4d63f2c7d3961f234e4524bfb940325360de4c2c890f1112022c89c90ff25f64ad49fc98f1205653447a7827505323b24a77851522b2617c9358fd13122125c1f2876322aa516c04b942d1e1e3b02c2fc91130be618c3c18fcd2b521b5c72154819f4e587c8d391492b365204c784fcb92163f2ca478fa72c3e469c89c926b1f4e587c8d3914906f2242c14197b100825acc08a96fb2b62119c2388143307e49acc2c915b234e243c045985d2d46015c067985b24d66164487972b05061cbc3c3936d24a25144c55585b9222125c9aa9155219a3b028add26b2e5601046c68d8b01160a0c48792d922b6616ca288de71bd2393439796d0b07f02dc92157b1b0b2243c8d397b12d465ec4c1f95153122242c6e68fa72c3e469c8a48379299649acc2c890f0e5e60fca8a9891121637348d38819256a3e9cb0f914928065fdc1bc808b050651cc762908324b661fc0a495b108924604ab5941d2dba4a84896883d2d3263c2a65c9111daa51cc762585da4926172bd8d26b307e5454bd8926b1216616448791a7016a532c94a844f2d46539c84157b19f4e587c8d3914906f26244045890b05066164487945928165ec46f692fea8e749acc20984729ce37b4a395515a4d662444858dcd234e206495a95151f4e587c8a4837901160a0cc2c890f0756607cab1981d1c0254e4a288df72d460f248e595cb074a027404b8ec129960174734844f08a25f2c8bf805d234e206495a8fa72c3e4524c2c890f0e5e467c404926b121e1cbc7a782832c3e))) (q (ReplayFast.packedGroup 6 0x3104b6d576daeda41ec7f98c413076522c9c25769a4d602dc1e7808b04ea242c023942128f2517cbb45901922652dc63b8c292212243c7e58b29121a62448d38ba116c62ddc9eb92d131ca57d4821930732025d04b0d8c411cc63dec58b925d2aed4f5e7e58aab1e013f2e9358913296e31dc8d38ba1267662445b18b771f9630a455580b71c264ca490e93d724d6244c8d38e1303de360c8c797f728064b4cacd8e2731e14f5e59590af31064b44b7c93d72dda5d0c88492bb2bea07d45c553d7a4d64f5c6748ca912264cec64394b718ee40248d38ba11f9630a45bb8aab265247bc7a993cd30025394a7c8e1331222d8c59590af25a23d0c0fc8ead24d6244ca5b91a71c263f2c9eb8ce918ee4cec65481fd268a3b0481a4f43a4d6244c99d8c87296e31dc80491a717423f2c6148b7715564ca48f78f53279a60046c193d7121e2224c48808b19520de413a8f4324d6244c99d8379296e02dcb8a91a705324704c0e8ba11f9630a45bb8aab265247bc7a993cd1c2607bc13a9309099a133c70b93d719d262440458c77231e32a4b0f83a91f1a54fcc3f8de1304a507493a91849e873d0cc7894351c4a12440ae975b2839389693589131c2e52dc7c691a71c2607ac0f780b72e2a0a648e090cd1b064f5c7e5890f1112022c8c797f719520de4b0f8e25286a6274c27981d28b251343978fd521ed3d0e7a1926ab04b0a64c1293432dee1244ba18cf729b143de9358491121e022c8d38275016e0a649848f6d099e1334a61919721ee3be4c63944c9f9749ac48991a71f9607bc7094fcb922652dc8c783792c3e3f2c9358913234e5c5497f8e12ae2b49ac48991a71c2649ac9eb8d8312263b24c78959b2e2a42f4595961f231e5fdca5b989128063f84c4e8ce92676402463b8c87234e2e84654837916c658cc5bb9253121e30a44448f532c9a07d45c595312df24f34c0094e52b325d0c8f996ed1cf253e496895f52e0a5aec81a564d9d925932accd26b24a6243c05e8d811afe022c24b830b00c25664b7a94f71bae3cb477c8f8d02aa5164a268f3928a23cbc7fb97d0ac9b49ac6548913296e4cec63b9345234e2e849eb8d8331e2566c85e96331656243cb2691f31cf2620cb7c97432dda53e46748c8720125c546148f53220a30fc905980129ca2ddcc488b6325a21cbc44485bd2c3e463cbfb94031fc26274c58808b06f23c6c81a96bb2e0a57d482193071eca52147bd956323b54f5e9eb805d24d6244cc488379296e49644878fdd029a593439784af04ea022c9f181ef1ba63784be197971b165fb4bad91853012363c914961f25fe0b1485c92192816118c87f83c926ba3e0493a92d51dc653447a792b12be23f3436c93a6a7af49ac13a9891122652dc0458fdd029a12bc1bc97971b165fb46e9975b1bc246149f1922927ae49ac48994b7312212bc13a808b1fba4f8c0f7814d06f25e5c6c597ed1ba65d6cc049229234e587c76480bd31e21764a0484cf04a206e42449694a7af4bfc16290b92432118c1e4927525aa06e27eed26b1226469ca5b84af06f25e5c7ee926b1c2e384c76281f530813f769358913296e12bc1bc97971fba385c7624fdda4d6624448994b704ea3f741bc808b095e082cb21930527ae36dc1629075208a4bfa6c1d26b122652dcc48808b06f209d44858d83029e12bcbcb96432b8a3a9cc0d820b1cee632a6c1c90b1226360c267979b0292050cafc95c1162e5e6c9358913234e2e84c488b6316ee586496895f5171607d470955f9a4d652dc48594f301160de413a83cf1ef257e402395e921e24fec16197ef1bb957069358913234e5e6cae08b8b03ea384aae0cca9122652dc99d8c2918ee469c5d0989116c62c5c7ab921d2c32620cb7c91092dda53e46748b7723de3d4c9e6900930fa5394485979b02920de4b1990352d765c14a8592332d9e49ac0458e172b825ebc7098f8d01aa07f41c8579ba1fe49ac6548913296e4cec63b934531225e6c8d38ba116c62c5c7ab921d2c9a243cb0c98832df25d0cb7694f919d2321c8049457300253945bb92d10e5e3ddc6c184cf121653cc045837904ea58ccb0f90352d765c14afa922517162e3482193072a7a435c73182371ef63e348bc8b2b079254ecab98e87277e58026c1d26b1226469c9894f35ad763cd2760d7052d754826a729208af9349ac5b18a9726b22aacb4697c912194e1654b93851cfd6276c58989c9c4f587c7839148a85749ac13a808b219a0b14a15547587d2468a783d26b296e469c99d8f073122022c1bc8ec92c3e09d405b94751c4e3de47e592ff1d82360c70994310bb644e48c593e331cd389e9358b7715564ca48f791a731222d8c90e94b71e0e244499d808b1d9209d494d8ce907ca0de4a3a80b71c4e32a46208c771c463894b0f8ba1121e30a481595611ea6537454b851325461fd47e890a32ede455467b905f21fe176cb1494852a625be475d961b29b25d049bd970f25a24f9c3188f00a9bb49ac8d3989116c62aac994921d19d202dc9ac94b7267624446548c41201231dc6438b772c662e84a6e962130964b4482a92a7300e6064c0094f924365aec81a515592220f94a89848f05ce3c748aa916f22764bfc9ee93349c4f49aca5b91a726763c1c4888ca918826244045900918ee321c7648e271c4a2ddc5b182752c662e8406297231556) (q (ReplayFast.packedGroup 6 0x3d1cab2507da4d60f3c13a808b016e41f4bb2989f064e244c7e5984128464b640fc8f472ac940b693589131f9640b4bbc924b238e5c8cacd890cb13f49acc4f8299121a09d41e7808b016e03a407980f501f20454a2f907d22025d9479d89131f963bd4a90952d1d9e0c14b9093512ef2242cacd9722aa5b49acbb28913079e022c13a9101016e517c83e8f3b01d2627c07c80f31dea548426891a725fe5edaa90c9131f96587c8a4939725c23794a504ef5a4d60b1c48991a7016e3f2c13a961f1dea508c97f97b71e8e5484a96939721523f82c4fd26b079e09d404580b728be41f479d8913234e09ac97f83ab313d3cee9358913234e0f3c04580b704ea527c01e80e901ea4c5abb2d26b121e0f3c04580b71f9609d448991a72eca41f41638f3b0756627ca1184ad0952555c98b828f224e41e418392ff1e8e559298bd26b1f9609d4135901509a24eb2aabd26b016e133c14e9014a96f4c84a2950afa34e2e845bb9128aecb49ac4878c2b2eca244c8d38ba116ee62445b190af25a252dc77d95572df24f3463b9317275e57d4c3e9109079e568c01e8275016e4f5c8e0828f053a36fc935890f079e0ebc9384dbfa5fe3d1c13184cd1b7e46d28e0d26b1226469c48783cf01163f2c13a961f04d6470480a81ef0586548484792d89b7f49ac1e7989104ea12bc1668dbf275546d69358c77275e09d405b890f079e46d4ad180471b12244c8d38ba1185662445b18b772676542a6c4cfcb2c3e45246f2890d1216566c1d7926b2e6e044c6c88d89121e6104bf2926b195233a4a7283cf29f250d481a96bb318624441f2830105ce455a99dd2331fb72aac79253d7a4d6244c8d38fcb238e4eb470954b7a4d6244c8d38fcb1652471c9d68e12a15f49ac48991a71f9642bc59491c7275a384a857caab215d3f2e7e5989116c62ca477d8913234e2e84a5b96f927ae612aa5bd26b3122244ca5b808b06f209d47ed890b267612bcbd193b926ca50ac0a7987b00824c14762533b9f962ca47ed8b171cc649ac489933b253224441f28c4119d252dcc8096ed195253e46438c772012469c5d0989116c63f2c59497191e260de47ed976918524f34c008eef016e58cc58b8f571cf224348c78b772d9e63949b1932105c20c24c3692c91b1659d4ad696152d923cd294cd26b19d2244ca5b933b32025bb465494f9190e31dc80491a7174262445b18fcb16525c6478983791fb65da461493cd30023bbc48790cd2c662c5c7ab8e79121624345bb872f1cc640d4a1a96cf31ca5aecb82950b091e4d54919951320864c1cbe487f5253246a444598611df2495c89d5363a4d63104990986d1b16244448594f33122022c8d3827526c635fc0f594632836050caf68f05238233a42548de3099e59d402093c12302119c8398dad281e36c49ae92171db54d8e9358c412642242c63b8e6926c633a4b3a94ad2d925aec81a4d8ba4d6022c13a8d8b2f4633a4b3a586da4d631dc71896c92d7640d4c368ce8aceb31dc8d38ba12cea48cca8596bb206939a69358e690082521c7624fdb9fb649ac48994031f962434bfb92d3296e4cecc8096ed234e2e84c488b6316525c64789808b201231dc643918f04ea57ec935891328063f2c48697f725a66244a5b808b231e469c1bc8275079e566cc788f0703de09ac70a828f053a3714a79804708e65084774945f123e57a40ea96229b8b3f2c486891328065fdc969918f312252dc6e2959b31e23c1c0f78ec926766404b768b6316523bec8048c77190e469c5d08ca906f22c547ab8dc91ef2522c82a9801286a24441f28301219a4f6ca8995fd21364f74a8b4f79a4d62c5448991a7296e09d47e598911b8a33a47bc83cf26b232a499d99012dda53e45d08b6316525c64789808b201231dc643963316ee2a5c98e8f87225259d4555952b246647d4c0096a124365aec81a55fb98524f34c0095fb2b3663c47648f07253607bc48892ab0a5646f27edc0b724d557ee9358ca929f23bbc614890f26b2244ca018fcb121a5fdc9698b29296e4cec8048c77190e469c5d0918f06f262445b1963316ee33a4acd8889286a63c48158aab1e0e3c040f792d12bf62a5cb468fdb2cd254f4728926b29e6469c13a826b053a0a3c8668ec92a2662440458ba12a7a4f8c0a494012c7657d425491a5032a3b0424794db1222522cb9e4ec188ba40d489d8ec0a34b49ac77491a49ca35bdc9198b1521d63c5c91d5669a4d6624448991a717423f2c486890f15564d641bc933b2806463ca5b97f725a6566c44498f1205657ec54b8fdb04ea3c1c0f7826b2cd239446748c291652022c63b8ca91cfe49ac7b680f901e60eac16f83a49cff465c73f926b296e53cc8d3827504d60a74147890f0a2a2224c48808b26760de40c88041031606541068f8d095262cc935808b07925cf4a9d90c2b167247ca6d98b324d6430c06d953ab16762cc9248e492156460c21d843d1d8a213476995fd0b863deca2358b3a4d6022cc59986901f2637273fce7f2a165aec81a55fb9d92243c866972329161fd4afd9097312a3f44afe9154b20349ac7e58b29121a244ca5b8c77234e2e848c797f728060de4c488b6316ee64047bc9359016e5da4969959b31e22aac7838f0103de4b44bb6926b234e02dc13a826b053a0a3c1e7989101162e84a79955f28425324a4596752e82) (ReplayFast.packedGroup 6 0x4522a5bd26b243312bca159218af175e2ca5b56edadda50d4afe84012bc55de64858889234e2e84614989116c62ca4b8c8f53279a2c5465490091f965de489293071d5e5bb4b5d963924114be693592f909a2536405b8913234e2e8479d8c2931222d8c8e38b292e323d4c77d890d219a402476b976518ee09d4b198b7719525a449358ca925f21344a6c8d8d2dee02dc48991a717423cec614989116c6471c59497191ea63bec486924f249a3b5cbb2808b18ee3f2cb0f8b77309649ac05b891325f2471c48684d1234e2e841d590cd1dae3cec0458c7704ea12bcb21970128ba0dd4bdb9557262e07bc7d9926b051e0b2cc4884af01163f2c13a961f10321034202982b07ea082c418943f0bb648d478a90490482461c488835926b93ece7d991f324393ece93580b71226469c86683ab312212bca2e9317051e4be426897b703de555c13a808b2c8657ccb8083c9238e24347d9926b25f2134405b8913234e0eacc4884af28ba5edc0f791c7121a09d4866926f195236446c696f716c62ca477d8ba1201238c479d8c292eca022c63b961f16ee47cc3979043200e599c96895f51dde49ac13a808b2c8657cc764959b24963b0c2ed94a29ddf321cb7694f91dde39ec93582753122022cb218ca916c62ddcc5c964720d25b3273dc89721fe176cbc28e7a9f67244489d805f1f6646342089333246a0904bfa584b99d2612cb7c9741279a47cc3979043200e599c96894e52bea4424b9d928124d6123c16d83e5016e244c39784d1219a3f2c13a961f22763d1c0f7972731aa017c40c834b2f9a46348a995711df2594492490a2a5035c14b9b94f9251a43fc2ed9281112e5e14b5d95ab1ffe3d7c76388050e2a4d344338ff4ae8349ac6748c771c623cec6148c41016e244c8d38ba12eca624497c91c730965be4b0d9741201236445b18b292e323d4c7ce921329ca244416d83e5121a566c26883ab219a09d47a39557262e49bc0f5828f227639d4acf83d326ba12a47d48dff289a0dd4af990911d92528490f4fa9922244ec1f2890d1f52415c7e890fd292d567e935891107ca0eac045959f095a5f74966559f92220f941d592d90722567c8f0569192162c5cb488f572c3249bcb798e792df24b94731926b075612bca2e83753035398e488974319d2398cb1c94e531ca4b7a972d26b25ca5fea96fd61f2e0a5cdca7c928d0bb6225cb5d93e71ebe4b7aa6cd26b1226469c0f597b6ae7731dc67b973b29b15286a5085db29455f76bee926a9ceb24442438e74b09762445b18b291df65f7cc2552f9a4d602dc48991a7174238c476b8d8d1e7630a4bb2989118ee3f2c5b18275275a09ac7ad829919524be4a7c90af24d60a64594890d1f96587c8a492e11bca40ac8d38f5b174230a4c48808b16c658cc5bb91f32de639e4b7c92d1303a410c4858b171cc6639488496ed2e6e630cbe4950aa15f244462082db215e5d04b0d96f930962aac78050afa4d624441f28c41016e244c8d382751f964eb4135829916522434b0f914925c23794815829d174262440458b6316ee5bb4b9b97df2d924b4499098e52bea42bca79980f1f5203d4a61957723463b64b9187bd283d4be693580b71226469c7e593ad1eb609d413582992eca587c8a492e11bca40acb338ca925f2244cbb2923b24d63f2c9d68ca9016e244c8d3827504d60a64594890d2eca587c8a492e11bca40ac14f8d8d174238c479d8c2918ee62445b1963316ee4eec9aa924915563c04c3a8f171fbe2c5cb5d8e632d925b3cc7290eb2f9248ccc1796c0a6ab49acbb28f3b27763f2c9d69355122649ac7e5961f22924b849d692812aca5f84c6f8e011d9257ca9aac91126aa5594c6f95f31c0148ee91d926b1f96587c8a483ab011609d481a8ce9095e590ca2e95f31d924a047f0523ba47662fc908521da4d662445b1921d18522ca4b7996f91d5e5d0cbfd8b14b03b49ac14c91a717424d64c488b6316ee57d488496ed2e6e630ca858a9724662aacb465667a4d6244c8d38ba11e7630a4c488b632c3a3d4c594890d201238c476b8d911b1a5d940458c772c662ddcb3391f32de639e4b7c92d1279a61f4c7295f51cc6410c58b5667b1222d8cb0e8f5318823e74b1c97412fbe599ac3ad26b1f964eb4866989112224d54ab2908f31be61d4af9981c9e2f24347e5961f22924b8494091bd0a565f829ddd26b1f964eb465480b71226469c13a826b05322ca4486961f22924b846f2902b174236346149891011631dc9ac8b632c662ddc4858b152776410c98396bb2aa2630c54b8aab1e2d4eee935890b016e244c8d382751f964eb41358299162a3d5c8038b29174231dcc48963316ee24446208ca9277649ac63b8e31016e244c8d382751f964eb413582991652310465490af26425b24aa8969f162a3f2cb0f914925c2379481591a717426244b1991bb222a605a9ddd6bb1cc64eea983cb7731222d8c4858b151eae401c96895f51852542c8349232a08749ac05b827520864c1cb6097131ef6146c08d94c3214562fe9358911219a022c13a9643317d48ee67490349d5f2ddcc488b632c663d5c73c92d11226469c5d091091cc63abab0ccf57243a244c8d38ba1279a5be4b0c984aa42333dc90856cd987e48ccb66969f24753ceebb289131e76627c193907d24d60f3c05b8fcb04ea421ca11837525fe)))) (q (q (ReplayFast.packedGroup 6 0x61f4792926b2146022c13a96432276468c4884f2599d23c948d1926b1f96244489d98df2ac93c969358ca929ca428c594989116c62ddc5558f011852242c58a8f2511125d148d19349122231047b28e391d5648ccb9b8c552d3e3b9a85bd7452aee2c5c85b9114a48749ac05b8913234e3cec8a481ef2626384c97c827501163db4bb294c31f9613449708de52056468477c826b24860a7c8d1926b016e244c8d38ba1262645240f78e13165262445b18b7725f209d40458f6d2eca530c7e584d125c237948158aab2652621cb7c8f3b185231dc78092d123423be4ac593491eca57d4884935922ba1be488a8a972d1a48cca8597371d863b247ad961d1ea64f34804987d099e1334135828f248632a448894752536016408094351d8a3dac94f90e0ab1749acbb28f3b016e244c13a989101164be47b694c32626133c266914903de4b846f291a71c2609ac1478fcb09a240ac8d08ba116522d8c5bb8aab2652621cb7c8c291eb658747a993cd1df2490c780890d053e32a463b961f1112242c58b958b29925d1467498e52f82468c4888c4128ea3ccc99080592bce514cbf290e11ed5468e7e591a123461d6c3a98759264a39747795243a056428a77cd26b1df2162c9215475a4d662440458275016e4be49898fcb1eda5d9448994c309a245249708de5205651d48d381ef1c262434135961f1e3a5dbc0868ec5013a43fc2ed8ed11dd6579c81b886b2621452698984d11f96587c8a45313a4d602dc48991a704ea022c97c8f6d2eca530c8668f3b2626536448691bd2be65edc80a926f03de5dec926924f1b2e41b489d8d9d1b3246249214d97a4d602dc48991a7237a4054bdb81ef26262434a6c95f325f2365c7629841047e48d2bbdd26b016e244c8d391bd2f6e07bc989890d04ea49bc80a94d92be6022c97c8f6d2eca530cbbd926b2be602dc7e5961f20da3674a3a810d013a176c347577b9b2e3b14c20823f246946f693590cd29b2244c79d92f91eda5d947e5961f237a41b489d977b1d9e37a472492ab22915dee93590cd29b244ec05b8913234e4c4c836890d04ea022ca61977b2f6e40549378ec91b3a36640f792432b3a49349279188a37b49ac05b94d93122244c8d39313165224345d0827501164be47b6976529863cec6148c771f962d8cb0f8b77237a0f944888c3f23e61cbcc4394752df25d0cb0d935324d60f944889105016e244c8d38ba1185262445b1931316525c647a98c3f2416402463b96390e5e32a413a808b298636049a8890b1b9e4c84b82973730e649a4a288889258e538c8ae5873a4d631dc67b943530e612bca15839728994d4ebbd97b7202a49bc6cb81ef02063b149a98ed33082242ca0a81f92f66611a8ded26b1226469c989890d29b246f46c094a519d212bca158e3307f6520c48891af1e2a6432a52d26b29b2244c8d39313121a587c6c094a5095e50ac71983fb290624448d78f15311952969358ecf294a0f4c05b90cd29b232a448991a717423cec614989116c64c4c59497191ea6243413a808b25f23db4bb294c3201231dcb198b7727aa4d444858b151112566c7ab9007310e4b44b7c93cd232e5c8c28e977912223104b0d937b2c725bb47f087350bee5224b3f96ab311e5e2a7f0d26b12220b84485959b1d9e4be405b8fe11d8615847858fe6a32f49ac05b8913234e2e84614989116c65c647a993cd26a2242c4448b151b0209d404594c316ee465c8948ef92f82417c934840128a245847fb89112c2a3dac24790e52156117424196c6a0bf6244b198cf720be605ca2253d5a4d63b3c65491a7174230a4c488b6326262ca4b8c8f531df63f2cb19961f275a45249ea92e11bca3f844858b1520564e5c28a88892dfe4574b3f8a972aee605c8f2988328a24a9cc1d950b21d659ac93493cd30fa5cdca1a51bda4d602dca6c8913234e4c4c48692f92ef65edc80a8d9703de3b14c20823f24694aae9358911234e4c4c48680b704ea07bc7f092ab27aa14ac8de890a9c9349ac7678911016e244c8d39313121a39240f799151fc2644c4854e49a4d602dc48982750116530c724926b016e244c7678c77234e2e84c48931316522d8c5bb891123e6621cb7c97432c6639e49688ca904ea022ca6192431e323f046434f19922244148d38ba1185262445b18b292e323d4c61f920b24d624448d38ba1201231dc7e5961f21fe454c847944d07623c647b295f52e0a40c467493b9107e20e485f4e49a4d6244c927924d234e4c4c9358ef91222243472487831d7e1e047e5961f21fe4e9c8a986d929a224827e0d26b249e49348d39313121a02dc7e582752c3e3f042c59723214617547cb5189a4d6244448680b71f9648d47f38ebf013a04341f491890b16428aacecfcb2b3a3fa2a52d26b25f23db4bb28fcb2c3e5294af18ecf1b0252dc67495fd24d6360490c926b1d9e02dc48991a717423cec614989116c64c4c59497191ea62ddc97c94d904ea3db404580e91d3e4d447344e9f962a3d5cc4396f9279a242c80392d11df252948668ca9121a4024bb28c772c3e2224acd97232ef22444620961b26f658e4b768e9f12223604b0a8f6b0802123c76290e508ba3a942418e0b095a5b1a74fd0ff0bb63a7cad58f652d5657d4bc555fda72e57f2af1d26b29b202dc48991a72ef65edc6cb8ec5308207e475255fd9fc2) (q (ReplayFast.packedGroup 5 0x340cc048ce91f964eb426898111222469c5d0953d16ee2d8c98b8b291df654c4b7c91f9240258cc770975b280e3ba411c820b02922c547ab8e7925a257d4a958c7723aa5cec7b89392ae0b5c14b9b921b220960469358c77216209d4c48808b27c607ac0f68de11a06602467491a7262e3f2c9d684d11dc25d6ca038ee9302208e4105814930fa44ec8ee9445227a4bfc1ba95dca88b469c98b8c77174230a465497c1b12242c4a9e8b7716c62ca477d95312df258cc58a8f571cf24b44afa97c119ee47e4900952b288961f693591a717426244858953d16ee2d8c5948efb2a625be48fc92012c662c547ab8e7925a257d4a9584d1079e32a461497c130fa5394882913b23ba33dca2251dd891e4772882d891216254f45bb8b6316523beca9896f92c662c547ab8e7925a257d46149109121e32a44888c3f2e0a44148349737246653e4b4f95512519501e9358233280d3b86770926a9dd349ac77490b104ea624404593e31f9660249d684d1234e4c5c4868ce91bc2340c0f681eb03de02dc93795570232364c89d92e507c2116c48590fd0bb6580c7f34d93a4d6602485882753122022c9f18fcb275a13446748de11a0607b40f581ef1b265adc9c9906d1ee2366448792ff1bd237c47245557a34e555c48f8fdb2d6e536c9c9845f1b32544ab01d6031fa55ade93591a717426244858953d16ee2d8c98b8b291df654c4b7c91f924024af4488890d016e09d49378c772c3e5cec2ed97432d6e5e14a3c4ee9a4d642c413a989101164f8c7e593ad09a2469c98b890d03da07ac0f780b72c3e3ba48c185db21fe555c93793eb123e4f9c7ed8911112e5e14b394fdba276121c22d5445a88a3f6c919573ba34e4c5c4868ca92e75460e93582753122022c858980927c63f2c9d684d119d207b40f7975b1bc249ac13a9891011602dc77494db16ee2d8c858953d23f2469c98b8b291df654c45d096f92402243463b955724de4fac22f9393123e544c83683070616460c4878ca912224af4ba1878723e64764a4d900729ca55dc9688f6125bd60268d3926b312242c498b827501164f8c7e593ad09a22434c0481ef016e49bc9d35317a4d602dc14c9316a16349ac48991a72162134479d81ef2f6d3cee79d8fcb2c3e4cda858c9131e76587c8584f3ba4d63cecbb298911f962ddc48991a717424c4c268914903de4b846f28e13205624345948aab1e024be485b98e4a5f349ac79d80b712265d948a492e11bca40ac13a989101164be47b694c3262613447e591a11df231dc80490cd03de469c7098ba116522d8c5bb8aab2652621cb7c8c291eb658747a993cd2486428c135829f2d2e) (ReplayFast.packedGroup 4 0x5772884c90f185244248ec930719525cdca7294f9206a5aecaa8902d2ef9378693590b104ea624404593e31f964eb42688de11a0631dc654941924d642c413a989101164f8c0f68fcb275a13440f58ca92eb6501c0f78dd31bc231dc8048c29079e0c9496c5009a4d64024c4890b12a7a2ddc5b18b291df654c4b7c9633162a3d5c73c92d12bea310483d91f9240254ac89d890d1a06022c6c78fcb2c3e4c84be095171ed60b9c20083751c1656842ed90ff096212d48a9935d29a255cc1cc8c8720625b24b878f510db24f9aa0cc90f18565064be052bda4d63b84858989104ea022c5bb8b632a7a47e48d39809262e2ca477d953117425be490093e31f964eb42688ce91bc2340c63b80b72c66244495e9743079e11cc58a8f571cf24b44afa91d52e7640549ed92d925fe0c8ca4f80f51ff95d0e93591a717426244858953d16ee2d8cc04931716523beca9896f923f2480495e8c772e864764488890f04ea022c9f18fcb275a13444868ce903de02dc65497df29ca4b44afa926f25bd3b8693590b1312209d4045975b280e2ddc5b1953d23f2469cc04931716523beca988ba12df248049f18fcb275a13446748c772c663b8477482390416052458a8f571cf24b44afa952b302247548ec970524d642c413a989101164f8c0f581ed1bc2))) (q (ReplayFast.packedGroup 2 0x3f2c13a808b27c607ac0f6980919d24c5c9d6924f249a3b8495e92e51bc249ac8d38ba1312242c4a9e8b7716c6602498b8b291df654c4b7c91f9240258cc13a808b27c607b47e593ad03d64af49728b151eae39e496895f52a56242c6748c7726b2442493590b104ea624404593e3257a44f41e792ff06ea) (q (ReplayFast.packedGroup 1 0x6246489926b3122423c05b8fcb04ea587c87f956522a607bc7a35891a4d6624485898091f9609d4b0f933703de022c9f15809a4d6469c5d098912162) (ReplayFast.packedGroup 0 0x122649acc4891a7202d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000000000800000400000000004080004a000000820040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000000000800000400000000004080004a000000820040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000000000800000400000000004080004a000000820040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 59, 85, 87, 90, 107, 114, 158, 183, 229, 231, 234] 0x4a00000000000800000400000000004080004a000000820040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
