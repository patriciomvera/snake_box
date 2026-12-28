import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc0d7a2f2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf85e925a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c437869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdd5b3364)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc7d8830e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe35bf37c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394568a5)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114621440)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124818)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf05d9256)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x122e3e272)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1a433847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc4581300)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6a054)) (.fork (leaf 0x19224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1a228448889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x106e06262)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11a804)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ee36270)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcbd9031e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1308b0)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12266)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x104a07) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x126645274)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144681286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdf5b736c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0x102159) (leaf 0x110619430)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a472869)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105603262)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x106a0b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeadce252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xffdf825e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe45c1380)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac578ab)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x115623444)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0xde19c31847) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc658523e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11361f26a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63bc758cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1a625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x108e0a264)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xee5d53a8)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1398c2)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21e434867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcdd94242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13a2540e815)) (.fork (leaf 0x13e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e634c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe75c738c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d82a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11d88a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11e80c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf95eb25a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xde1ac33863)) (.fork (leaf 0x1422644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120810)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xff5f725e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe3dc037e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x17e2dc578a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x114e22442)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d418)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf15db256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a844)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11f80e)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x72064)) (.fork (leaf 0x19226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x111e1c436)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10760740c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb4d62234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11fe38270)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121892)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd260)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe6dc6250)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43685d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13b846)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xd219c31827) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110e1a432)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd259d338)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224446889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04406)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12a824)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11de34270)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1005f93f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x10615d) (leaf 0x1368bc)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1338b6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbbd702de)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643484)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc758723e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12f8ae)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2043e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4346)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b414)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12b826)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121e3c272)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d21a433829) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10813f) (leaf 0xced96242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc838e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1378be)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3ac728ad)) (.fork (leaf 0x108a0f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdcdb2362)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xbfd782ee)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf8dea25a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c437831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12681c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd219c32863)) (.fork (leaf 0x16e27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x103e003fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11b62f26e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639471863)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc8589310)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11620c05803)) (.fork (leaf 0x1962ac45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe3dc024e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e2226a)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x124898)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d264)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12363f272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1a433827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4d82302)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x6d05a)) (.fork (leaf 0x15226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfbdf03de)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x111e1c268)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123896)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15a29416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x107607262)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xed5d3254)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4561234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f637270)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d2394628a5)) (.fork (leaf 0xd219c32829) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x121812)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x101dfc260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668c5)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12422)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43a85d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x126e46274)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xd219c31847) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f23c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdfdb824c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1422741081d)) (.fork (leaf 0x14224446889) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04262)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeb5cf252)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1388c0)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf83ee)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x128820)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x10215d) (leaf 0x13683c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x133836)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x125643274)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc6d8623e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2026a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4246)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1a625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeedd63aa)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12163b272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a433849) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10613f) (leaf 0xce595242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc8250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdcdb224a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11e88c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e82c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c436831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdf5b724c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x110619268)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1318b2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea5cd252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f73ec)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xea1942a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe45c124e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622bc568ab)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13a8c4)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11f88e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfcdf225c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12781e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1358ba)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1328b4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee5d5254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5563234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x139842)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21c434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758cd)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13b8c6)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1bc34867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6704e)) (.fork (leaf 0x15224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x102151) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd2d9e33a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0d416825)) (.fork (leaf 0x16228448889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106605262)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12a8a4)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11e635270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21a433865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x130830)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12589a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10c611266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x102a03) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbc5712e0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1bc33827) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc758730c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe35bf24e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11462126a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c264)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12263d272)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21a432849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcf597242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac728e3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a62d26e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c43786d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdd5b324a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043e879) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf7de825a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xc05792f0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba2176c2ed121d0336066861112290e26484871f0c8a0e121c3c74d0f110e1648485331106199a1c0c90d11d61b9a1bfc1fb0d72180c2fd43798d72236c45e435b83f6180c32085fa86b30dc41b681e086af0f2424743538fd20d4a196c32b065a072a1aac16f0f820d4e3f681f086a31e943d481d4869b0ca419381ca82df24443de816f0f810c6e18d831703950be617982f903c10d2e6c38d9684ef09dc5f1434984ee2f821a3c27717bd0d1613b8bdc867709dc5ed4237846e2bda191c23715e90c1e11b8af2860708dc57842ff846e2bba120c24115d10bf61208ae685ef090457242f584822b8a178c24115c109161228aca85cf091456442e3848a2b1a170c24515890b7e1228ac285b7002c55d42d184a629aa161c25314d10a9e1298a66853b094c532429b822a2922126c24d14710a661268a36849f093c5154257849e28a2121ca1b04ae090c506429784ae282214ac9070ec10a4e481861280ef241403b4069920201a201fc905007d0a4619181ca851f243c235828d850e0b92145c6970c1219b213fc5eb0bda248213ec079039509de5eb800117b109d637a86f70df21bec0f882738f361e7c4904251905220ac0ea424b921219b44c7866a8493290452180678ae2019c48840758b0601d44864245957e07ec560424195ba2b7c070c90b0c3e0384486423f959a254c567410795f22bec08389090c7a242a11bcaeb04022bb208dcaad1556252c54140a5814a2a5a005c00b154e2a5c11a800b048e094c553811b14b629ac53d800b04a60454553811b15522a3c5488a8314ee29a41398a58846b251c537411b952e294449e8a52801709d408d825314da091c52f8251149e093451f823f046e09041228249046a002c6ca8d93139d002e00589dc846b08d44f54249849227d2122c245140509061208a12846f08dc511423f849628c208dc253048e0454126824f14fe2a045378a6b14b629745298a4b147228ac13b8243047e282c5068a0713f6046c4fc42779436173450b427584a6091c08a8a93152a2a0c1328a7b14d62974139ca49148224e452142659506250c537425784ae27dc0f989f884af08fc4fd425394c207fc5314247822a0944526411584a6095c1238243047e287450f8a171416283450389fb022a27e212bc24f1459094e1268a3a84a30944127824b145d09461268a3c849f28940018a26849b28cc0fb8a34849708dc1238a20846f090411b8a10848309141208a00848b092412289f2849309241258d931b222732125c00b13b5092611a89e8848f08dc1218a0e846f090411b89fe8483091412089f0848b09141238d911b1e272a123c00b13b1091611a89e6848708dc11f89fc846f090411b89ee848309041218d8f1b1a2722121c00b13ad090611a89e4847f08dc4f6823f0482362c6c489c48483002c4e9423f846a278211bc237047e36346c589c6847f002c4ea423793c608d648289de801724044e840098012263400542338012262c005422b8012262400542298012261c005421f801226040054007801225b40054005800a24c40034201800a24bc00341ff800a24b40034003800a24ac0034001800224a400141fb8002249c00141f78002249400141f38002248c00141f1920e240c48e41e1920a240448d41d59206241c48c41cb9202241448b41c99136002a0e3c8950015069e449800a834b2064005418b8ee2001a0bac76f000d05ce3b6800682e31dac003416f8ed2001a0b6c767000d05ae3b2800682d31d2400141678e8a000a0b2c73f0015058e318800682c318bc003415f8c5a001a0aec62b000d056e314800682b3189c00341578c4a001a0aac623000d054e2fb800282a317d4001414f8be6000a0a6c591000d052e2c780068293163400341478b16001a0a2c589000d050e2c280068283156c001413f8ab2000a09ec557000504ee2a980068273154400341378a9e001a09ac54d000d049e2a58006824b152400341238a8e001a090c545000d047e2a18006823b148c001411b8a36000a08ac5190005044e00385170009044600385150009043e00385130009043600385110009042e003850f000903f6003850d000903ee001850b000103e60018509000103de0018507000103d60018505000103ce0018503000103c60018501000103be27d800881db13cc00440eb899e0022074c4cd0011039e242800881cb120c00440e38902002206fc47f001103761e1800881b30a6c00240d785320012069c29700090346149800481670a2c00240b184a60002057c251000102b61258000813309240004097848e0002048c2410011023e11f8008811b03cc002408b81e20012044c0ef0009021e0768004810b03ac002408381ce0012040c0e5000901fe059800080f302c4000405d815e000202dc09100090166046800480af022c002405581120012029c087000901460428004809f020c002404d80fe0012025c05d0001012602d8000808f0164000403d80ae000201dc053000900e60278004806f0134002403580960012019c049000900a60238004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x2432317c6e91219001e00387428c5b1a44485462b8d26242a314c66f1211189e000874a8c4b20ec48a44f9846613e21cac3951225164e0ff85928c471efc488407780ea01da310c00104a9187e3e089108aab000c2aa4619843e206a1fdc3fb1229184e0fd80b4869f0d3c4884403880624521fcc3f912290ffe1ff891487fb0ff448a440188022452099c133121118460968908825304a44844131826224222fdc1fb0bf507660ec890c83bb077448645fd907a24522fcc83f122917de33589088beb19b448445f38cce24222f8c841122917be11988fc85df0bbc48742e585ca243a2e5c00911fd158641b891489fb07dc2b042e3801213f2153c90d0dee0f0a127c9090d3a221c335423583ca07d4238409585c6025455a8aab0bca2ab204ac5cb054e2a5c11a82a7152e172c04a824f151229c414e855904920a6412b8587052e28144998a06846b2a0c5438235049d025604a8a6e8997326c2658c9c825704ac48442b7855e0adc0e5406980ce01a22f6cb2f0d3e2cc21c7c38f122917ae3fd88011241173e43789b710cd161e2c38a18854f0a9c54f440d881a356a2e6c40d1ab1172e1538aa08493092452245598ab229522e4c2a1121d171e69b84791a7117160d98955036d170e23a8467123d17063ac87c48b67312417d8c4a8b4b2e0437e8b828b43326c3f78c9c8b231a940c081f10b1f00140f0458d977a08c45dd458b971e2e445c08b8316ea25ac5b645898dce2432295c00106261542292c28708550ec6488835912220c441cd834e872f036c486873312150e0e46988cd12410c2e48a826b094e0fea175c913072e0ec41ca42db921a16041c042c38eea14ac3c4429b8c82191c0ea423184621cec48641a3834606840e542658b021742129c12702721e1a123c3830fde2442122c54105d6243a120c1f30a490336328864b03a9032e06580cd121108fe03f80b1039508de43d88230a2904561b7836b123d0296624830b1895002e11f8589046e09041268adb048a0b0c14d800b022a091c1298abb15562af413280a514de2ab42d28a42814b292452e80a514de2ab42e18a52814b29ac52c8a6914fa2a3c0528aa285370a6c53b82db02362a2a161c2db02360b0c5478aa500162af22c4c107160908fe58c8b170b122c1c11f8b088b13093456b82fd06460b9e0838b02849b0b9c2c482a7154a09341618a908b132ae41538a9f152e2adc556894d15550a9e1268a8d15160994127c24314e50936121829b14f1090e15385890b16093412785870485162e1248a468b13156452b45879216285c2a08a148b0b2f240038bca8b07300c0028c048af3243c6088913056a304a2b8cccb078233322afcd2d110a34ba206c40d1aae23646aa440d881a24522aecd77046635e2168cd7f00123602161c29b14fa0b442ac824714b50a6e161855d04920a6a2aec55914b1156e5fb828917e9075e0eb890c8ab3294403a8a528aaf2aac55685f10bde07c2017c537120200ba2a9c8d70d6a230a2a8c281055e0952259c001054a12ca2a7c17503e1153647a888110d112ce12f8254874b0e941cd84b30b75152e43e886c8a9324442b688050a41151e2cb85270a4915163d685670ac1150e2ca859703a914fe43d886c8a73344421b8d128a4704ec0f845219222147c4dd87c28a3f1eec4884155921613440aa868e8a3b242c39c861d09a1076e48684c109be24340ed851b80de078226fc90d01aa137a28cc8bb1376230a148c31f0521077e0ef890c8a2f016c02b81b08a2b21a44d488708a27236448a4511850e1082287c81f10420752286c6691211142e2ea81430a13177c0f84507813a244a282c93b0369140e0f280c3036d140606d81d68863245422c83d107f50f96218843303c10f8e1f283e3039513fe22a845d123d13ee48783c105dd13de3cc87a303e113d648887c1136a1f0a0a1c5d502861742279c7bd1221139641c891489bf07940ee41db83ae076c04084db83ce078226ac7ff100a07c2269c7ff0ffa20140f883ab8d462482062c0c507551346345890a899f245421980c507fd1336143890e881712e4205440d9aaa355c20688dd1221132e3fc87f503e111be39b846e898b1dcc414886889770f1445d44b38ad62442258c7730f1112b659a8b4a890f2e040f58b8287a71f14488413d827a054c0ea414991ca0f4a0a2c149028a16d2242c6050bf512063ca8480845335041148d428907326c1b98c9c8903178c40d447f83e21d4c3e2447b8792245223bcc6d190511ce66b821f19b111b66b0846c88e31bc4486446f8e3e166447c864507ea1c6221fc5a70b5610fc229422b845635aa236c22b1ad10f061e0890e88d310fc2eb445b82e205d43c3443f932a17620adc9090e3e056a136c26d087d114e2d385ab0bad056e322815a887f1d7448a415b921219a40ad8666886b16542b0442d90da270c435441d8d321a7449044159a2210d4689440d9aaa12a46ab440b831a123a115cd650456359a1fac6c90d8e07521e2c7b107890fae47b88fe87af17444cf85d287ab1cdc2cc85d087a723a449043cf8d8a1b0c0ea43c58f5e07521e1c90d0de226bc37443bd8d16269c34643bb8b6e267c2da43b79212199c4d38664875b238c473892087570ffc4b884008753062c0f8438f8eb2235441c435586aa24420b4c16903a90ba648782ed12ea)) (q (ReplayFast.packedGroup 6 0x1e3a0b5c75302d60f4a3f2c5fb03a917fe0ea85ff0bf51bee37d89208fc7324c653413b8276049431f47df824e047c2e940e381c6247a3e5c29b10d11f1607085888f871bac67587bf0f8333e46848d18848f091c0f047bf8de215c4115868105ce11b419147bd824a04e42e947bb8df2164a3d4c2b3055a068a3d2cb5f16e91e8e3c589b10f191e7e37c86308ecf14bc3c587670272265c2de415f89ca057c2f8479b8a621e2c09d850c8def243430d86f70c791e162ed899d0ba91e0643d877f8eb204d63c481350f2111fe488835506a615b423f47718a5e177c2de476f8bba15dc2eb476d92221d6447084f28ed714cc44587888ed315f427e4637901614cc2dbc56f0e4e16da289c71f0c6d12ae25585128ecf04e409a85b8874b17742b485ba87470e8c2ee83a48ecb075432482408ec712d426188ba8c6f18dc38c436d921218444a88132869f2444134836d069d1d8608b811905211d7629482408c93193432481d48e9704040e5474980ea01cc2e8414b8296053400341e7879a0f2c0e541d9921a079c03781d88e8f15ac2ee85ba8e8b24542f885f90eaa18340f841718bf205c427247438e9e189a0efc6450e31077648681dd127e077a254c49b095222f2185c9150192118c135830b13060fe23a0c2850c411cfe13086208e770f841ef81ca8953236425489148e2f235440e88bc85770ae415d81ca8e27209441381d48e23329c6548483191e1c0e6388c7a8dfb130406d84208d0f33cc681434599ce330c1a24679993e32ca338c33b192119be63b8c908cdb31dc645466b989e3192334c2991871199e6118c388b0b308c61f45798b0a15e2332cb871735198e5c38ba08b2b12045b8459196b62dc22c6cb5b16ed0bfe17f8b4a820f041c5934583961a2c9a2afc107164115765868b208ab7156c33c8ca08ab70cec3388c8c86770cec3378c7886770bd43368c6685eb0bd42c68c5085eb0a642c18c3a8533156c14c82f506762fb22adc55b18490a6627882990cd62eca278c4ef0cd22e72277c4c90cce2e22264c4810cca2dca240c4810cc62d72240c2ff0b2a2d3217fc2f105fe2cda178c10705e22c8a083c2df020e2c3a10fc809043e120223ec6a102f6164221ac7b10aca07dc35d857d0869103647d8762830b11f40c2404588fa011203dc4c900f501ae264806a808713c4021430f89de0c3a121c2430d0d095e1218a9b04ae157c55942df84860b7c2ae8a9c845308a4206467f8cfe1032341c2290d051bc633f86828ddf343468f46ed9a1e3472375cd0d1a391ba66768cfe8dcf33b467e46e599760d22370cc9919591b3e64b8cac8d97326465546bd992e32aa357cc6d19091ab66378c828d53311462d46a3988e316a34fcc4718b91a561838c2e84ef2e9c13b4693975209da348cb7f17251a3e5be8b928d1b2dfc5ca468b96a62d9a344cb5516d1002e0058b428d0f2a6c16f42438d0e090c53a468794e22a22168cd6f05a10c8e6b682d085fb35bc6b942e79ada35ca04ac09516550a5e04a8b28801702540058b2c849b0a5c58840958d0e0b9c19182fd012a093456c4687852e2c52342c29716250b466b882d08457358c115440d9aa61032341cd51081917366a785cc8d0335342e642299a5608a233fcd290451161e69385868ae334942c345599a4615621a4ccc906910d1e663834688e73314239857119a111ce2398cdc8cf33224338cc750cdf318c336cc4d0b1b30dc2c1c55b18410c1e5f9830686072fc418142f797de0bda2bccbeb05e9156e19d85790b062fa42ad8bf88b07160c60345798af2305213bcbb904ed0b865db82e0853b2ed414e458597620a6219dc66b067616145d7858d177d16162c28bcc8cd72e64334cb850ccf2dbc332cb590cc72d242cacb3305ff2c7c178c10716150b7e5588256820f157c08382ff05e22b4455782de820f041c57e455f953215765388a848493281c124434b940a0922168c34b05a215746be42d185a236121a5c34b0abe15746bd455f85a2360a114c2291a7e157c69a4229845235222c3c5871a7a157c69945878452351a2acc5591a76157c6984559845235121a4c3490ae233521a4c47319c10d1e1a3857119a50d1e2398cde868b0d142b88cce868b11cc66d4307860e0d142ad8c00868b160c60743078af23072181c303060e156c5ff43078b063032181c57918350bde17b83030ab62ff2181c58318150bde2bc8c1885eb0bd417b855b17f50bde2c18c0885eb15e460b427784ee0bd42c68bc685eb16145ea42e186920b842c68bc485c316145e9429d868e0a742c68bc2853b16145e84299868a0a642c68bc0853316145e74297852e0c1c04a8ad505ed0a5e0838b0084af095c18182f505c22b4a12bc10715fd092614e855904920a6412b82970b0d0eae3f587e707560d4a269c80309a5154610d80c9036908ce11988f511f9149625a85248a8f21bc23c890e8a8b00042a840b583f60f3405f80b48a0b07dc2a2450383ee16542a244cd83ca030c282850283e707cc2a344859122133421543eb83f61212062c9150866031212ac00104be0f2c12a400980120faa32ec1f708690a2e1458908847308c411c4659955a1794555464786c625dc1b2412f8b7226642df412d921204b44a7812e812707fc04946438d1e242a31fc695121518f6377890c8c671bac48646318dda) (q (ReplayFast.packedGroup 6 0x1640d949db8b76263c2de48878d36221a4a1c7350e31237e4a185708bdf237c2f7430998920c2462546278a1e1d44313430598963124182890e86130c2448746798cf20d124ecc0d30a2e078249ac909026624d409849a58c62269431944298866035421449d781fe040c0e542b5856a243a02ac1af00aa06d24eac90d16d616944e9cb7517152506484853312810aee04f82ba8f8325e43e040098e7a002226dc1e509b5274618c89cf8936123a4e6c9150c1613923c5c90b0d2e186c315431d863a1c1e12e829f1129162e5c8858b16d62dd209dc78b02da04ec0f846398dfe20cc0f841f38c7207ca280c90d098214020bfcb810e0e2e0a0bec17d02fe247a4e5c97919f1272642980db0851271e2b581f08ac3032c2b049c58d8223ac463497386c625cc1b049b58e6a16224d8c71f017a24224d5c853000607824d4c00306ee07824d3c7ff03e1268e488875111aa0f4a4d0c87b11fd240e48a81d50e26240a4cdc8eb12ee24320b9c791026a05ca4ccc75910f61e443c0817382e607c20c0c80b10262444188839482f72cbc598817b03020782284c5dd0a1126560d78085036502e605c8993819e184a06cc0d903c117ce484860f10fa17ca494c59b0b75241e0a4890c91bb099c1fc41ab92120324015c02b020604aa0d4c1ab03520fea3fec32d093218223fdc20103e11b9e38987428dcb202440889208c47244446d88e48697244446e8622868f0d2c49487fb18861a7c23b86bd0dca1b9c3fe8cf919d60d1c65b8ca7192631fc635890718b11bee1a589290ff631646358c530df526361a587fc8f7f0d2c3df467f869619fa4c5c9290dc90d163fd8929068915661a5855888e724a423946858b8e1a122bcc7f90af10a662e387f904920a6461f42f78ff20bda277c5c7049213bc5d043038ff20c0a34ac7f90d290a5e2e38296849b171c12641078492171c08340958b8e025219dc2490ff2171c19d8c8a8cd309242e387f90cd116562e382490b2913262e3824909910bd612485c70ff20bd4632455f8492171c2af44f18b8e092427849898492171c2778b9a85ff171c12482fe85e3171c12482f085bf171c12482de8237171c124811a8903171c124848116ed1a2e005868a8d13002c34446718b8e1fe412486708de30d2c3784229869608a2341c34b0d05161e1a585868ae30d2c2b846e98ff61ba24c3c7fb0dcd26064948346869324a465e834892f71fec67449798ff633aa3adc8110bdd09b63ad826d122125de06d861292e3072c148828506b925be38e895c92db04ac01b81308b2f252410a42418b2e19441204969922207544ac874d09e525962cb86510eb9046608b8119039525862438b8e8e13043429d850a8e0f1c2438381f092bb1cdc32787188c3f188c4d8861e92b31eac3d681d48c53242431489a10a190aae5c081f917050a9615282ab0395255e36088eb11751d8e3b184c112a71b0448645e5955a1794555494d8b3629ba4a5c91118e6120c12b49478e2607543a8884292571c4c49581d49287346c6808d0492831c9c2f9493d9a22214c6894065894e019249ccc35121e315c62c89378b6630f4499cc1f184d24c66298c550b66307c33347cb84561a04236892684871cd435f824289a7220c3e541c98392134a497c3b506220d72496c87b10e124ae48a88d50ea21392005c5c716360a5c00547fb99c620b467245c7959a032c567434b8b8e243a124c2490a6e0d2a3fcc7f90ff62442494ccc1102632fa493cd7505a12496082892388d6114248ec5ed1611246e2358420923324442b68917900a147a483cc351879214e429885103e1241648a860d12071d3c27245d3850e0ed41b34123824604dc2e948ff922a07c43a2875502ea1e4247ec8eb0f8523ee47584c306cd23ce2ef852f0ee223c64cb85b88f3f24342ba879e91df17842f1892091db17742ba85da91cb24443ad856f09e523764cc83d291b31e3c3c88537110a04aa466c57b0cb9232e3938533077522b6484888b0c1e0eda455c5e1113b1c8c2df423390fe08ca44dc261112905b63c5816d0f112266484863b051517fe0ea80cd0c2e17fa44bc261122a207430685e8912b0a0c310489390f624522f4c91504c621ec27243d78b020f5a1dec3bd1215179e2f485e71241224648586970c3618fa045c08b03c11bee6348c8119261bea3f7c7ef0f21222618081e08c1312dc247428b92121a5c304828b132618a2443c69703e1220620a8d1880cb019441a48799a0a345237fcb810e022e0a250c4a109f1095e63d8c8f1945090e2bd85888237090c08d8256800f1bfc0034875984e30f2353cb2f0d4e2cc2431cd1110a6344a42ecc9b06fa32722ffc2510bfd10a621289750851210667a8d04907f1c140f8483d80ea162241dcb2f0d4a2cc241cc4c3096a1f0a41bcb5716bd208e411890c906b03240d7481b9052206a419cb810e0a2e0a26acc9b09aa32720abc63102ae1622417c3d3028e13ca412c915103a1d6443d815e9047186c153481b8e9a189a40cc2b3055a072a0cdc1990336072a401c18f0322072a400cb2f0d422cc23fecd01082a1bac6848d190f7d1fee5f2826d17cd1fe65f2875b17cd1fde3ac88428feb245440e887b0c1a0e3a3f9c8eb0b020b6c0ab86308f8723044e188be8df71b8438886e5196e1b9c1a387c28deb1bd437d47ef9326) (ReplayFast.packedGroup 6 0x1cdc29e8a1294fb02fc30940e9819212641fd40e387fe038c1fd80e907fd0bd6533875d129a30d417a47cb8d121a0c3e54a7b890e2daa53cc909018624d404481b494ef28d40ff8852937f026c4894625819618944df856094eb2e345ab859094e728d42114a718c0e0052331c663053929be48480bf08c604aa536c73b091d061643d881d10d1060e0c28182819f038405a40b7819e02dc3094a6b819228da4a9c4c112a51a266ae84c31abd16fe5338b510d11162e5bd858a84a713dc487846b05620a1c1da82ee83f316ec4c885be8273094c09c89b70f1d07d60fc81f503c129a6329890a94cf2d140ca8b4692c324345b68b7912c11e66624879918952556201895507fd299626d85c4897f12fc1714a6389da139c462474b93963422084c1090e9529762668a5c94c3199c29ac6650af100b629a802d12110236041808d03b9297e336867894bb136c0f08063036d24fe1b2893f06cd296e4a685e513b929665c081ed1705274e5ab848716be274a52bc813072929564a68a970bca0bc216fc94d05bd294e5b08b75146529464f38c40949f2444405856f0a3d29363b9877503a9292e0e58a4980e20d72523c91510f617c216fc5e505bd291648989490729290e06580c909c928261cc8a0889f30ddc3ff84f89073130441c83cf121901ce039835e94830a745c58b9e947f064c273894483af01740eb497d88e633d21afc35d12fa0d7a3fdc7fb117528e64a58472845b08b450bc1870b2d2376484821b122a03242a8896d0262015404483e511ba07823dfc9110ade28e2170c0db01690a7650e829c84ef28743468b7b04ee2e3c34a8ba30d520b8423b89e70d7a31044c58c570dd631ac50b87be8af328742bc4a3d943a0b82349ca1d0d25260e50e82768cd3287433442f5943a0bd21fcc915094e03241fc898307f528e648888db09e51fee4d688c48a4b23244774361898201bc1b044f98ff60782249c2870a4a020c21043f184da0fc42f884ab1471012e24984f8807b00f4025835c80a30d9c028835c8f8312d426188c28d5b309c62189e50d3e31ac3568c7f0d7a324c4c58ca70dd626043e087be93cb310c49c49278192086c4018061035d1c662cc871d0e3120de41089e48f6f31ec64a86e113161bac378822b124e11b434085711a3234244e58981194e1c442d08c868f6b2e3c2c585a5106d051e0a387b70f6a05ca51dc499096a0c8451cc193091d28de25381ae946b10ec21e81e08b3f14f42cf46ab965e1aac5984a33890e2e2a4d5c43d1355125624a84f89113312462580a5111128b651685fa86ab0d544884a31800a07c24d5c43b135528be48d846b138f020c21541e583ca06d21aac9c706a9282e48887e9141528b6070891a945703cc07b86350c0a187438943eb904e0faa514c1e903c6247a513c87d144b11ac2a3487790ee22344394a238d721aec0ea4a21989213dc6254a1f88f211044374a07941a22ea4c7ca07131e1d1a50ecbad044a2eaa04ac09516362c923aecc61141a317a2cfc59f0eb91c4e38987e485db243c13d836701a60bb250dc4ab0912230a4b1c18907ba25da0d6c963035928660198029026526ce40e891484f309e431045f9922a18944d985f88127159c27e405383c2136c031805300b225ec0494a1798fe34646498d09194e26044e5439b92260c441da839a942b2c242c18b3b163615721cdc91305420e6a509c90b019a13420efc8f90e6a16640ef4a118b321c62507cca3194a1684643866c8beb242434b860b0be92836192891294171d5c1a54a098742247a1cdc39b07291dae3a7876a8c4f25643134a078ad617742de4a0587b60f7439649af836a24ee49d81b692d72e040fa8b82894b129427c4945928a0852348c8d5130d1a36348868d17022e0c5bc8b6d12d62daa00ac91511ae1392007c00f002a0a4414083b506b9261e45e89af118925e654b894d02351ba662487a1189500de48a83ff026204ac01b83e486930d2437442f78692261a14ec29d05ed0a5e14b8b3c812b025459f46e992f21ba2183c97919f50c0e18187f9060e30c2501c3031859279e1818c2a8e5b027c4f3447988f2243a112c2250e5a24224a3c8d5128d27c628789f093df004c4f7462781f2189a373c0f90dcd07260b081c8925724ac48a496f8b3225ba4fac3b51225226e1568317113527ce40589f48013223c004470982161c224b2c90f050e11e42104893815a025c19783668fe71fcc486416b82d6244240dc3cb1135098e3b9881a84bb0974131826111261e422f4c2610bd11cfe1e582850e7d0abe15789f292031dd44b2431d87be0c720f9c53d03e50f461e8831304c2151230fc61f1221090e121890c89670f2c18f8285096509be136890104dd160e342858294030c441da828706c927fe18885d293fb220c0b649fb8eb221ec3c449f991d623024fbc3db07ba072a4fac56f0eb223843e347338e661b0428949f387b622524c0ccb713010876050873a842f087410b891e93e30754066861d0d6227924f7c73b112927b640e88d5118927ae3d388db13d31ad447e49e78142072a4f2c6070bf5259629e8964848314f412049e3833a18224f0c7590ed5262e4c5898693bf0c14184891e93bb0bfc58d45418a82242a4bdc04d009e06ca424cca308e725ec65a847280b72124689405980ae016c0d9405380a6)))) (q (q (ReplayFast.packedGroup 6 0x1cb216ec311022a0d9a11fc87b12121d64416821b15ba23545218ad91a9608fc1da890e847f243c04d8a83161202742f28a97068a25e450a8a8516c211e4416887b10da027c05081e7071e054446a8759148e2094677880b1a02101c68884170832242c328823f06222a441a5876d0ace062c14981d50c2a1d0c2068294847f2e5c584824d012a16fc5438b650d1a260c2c58ba3147a0c0c658875910f634841ae8367047e23543ac83350696283c56f8172847f0e54150823f05ba307c3c087910b2e30d46248175039e18e45b58abc95bf0b6416b812a95bb0f841ef872c95b3105c20c847915b22b741e583cd0e592b763ac882d11aa0d3442f88f511ee291c3b98775079e23543ac8adb9216243c1da82b501421ce45498a4d03f61874148862b06ce29140e4833506952b661f083df0e592b5e4a4891295ab2404569c829079e2a4c128469184a2133e06685ce881f103c41c84ab07f91046484891501920ffc4b68691099e104406c402b9212118c0154ab3925a2acc4384ad1974628f2567c18f10060a443a0407b9212086c0c9821501de01ea51ac0a105222b3a03dc90f076a01ea49acd11146a344a27cc10301fe25521bec37d09f1088e26b83a104451bee59c8a848a1f20ec31c43af8a1e033443740e39212245423180c907fe104c20883fb0946133c0d584b310061a4410d859712da24d437d80ef01b202441d780e2959f027c3968ab1854a1d02525c0ff05c125561488a4a8df712cc1488803026d1a4620b840f12a90d3640e8690847726a4424407b832612d4143890904360c8427382a10b2e2ac41ae8051039e00f40508077069a01ec05e823b0df5292605e897693df0a1c1488895149511f623e8b3086530ca4524434d869a27bc0e5494f98a62a2215ac2b5122505f664d8c9d15320dec1ba817c8d7f1afc54941b18362253c0d94acd895a2d82565c2810e592b260c38550958f12b42c8451b86220d6428d46e99892312c374879d12412b1653a8b8b095a0aac0bd45cd8ab211b62e6846c94c31cb440c8ab68cd7298433546dd985230f2046c08d01b113e640284f887cf15ac40284f486830f9c2a841bd98a62a2463d41bb837606f41ae40e581960e6c1a083430f0206bc0f886dd0e8d037e06f80e502610c066248301189524c64988a88952323545484ac38eb2291a0b3c90901920db40988935110a21b44058537019a059c3c44ac194ce001431c4abf965e2cc40bd81ff15191bee4a28215126a024411c42779612093404a8a8705be28545428b650b162e8c51e89e7188216fc34689830d2a1aa423b8c87121209dc37d885d06ee30f40bd8c270902290255ecc8716f21ed45d18a3d13ce2dd45c586a318822e7c62b829d1502309c3578c3d0df529d65b08a748357242410d81aa805700ac4844a7596d627545ba8a748a370d9c1b1827b0a35231e46a88c695772e7c14e40d986ce014406c4ab995062a5c2f285948f97260437589cb1a1234642b887ca807f150401f41e9830e12740f48550956f0a04310449580a20be2111c223092913c62788578956b019c2794ab3910a03a2558c21b147d29de4848915019200da507c75911aa20ba34bcd1114ee344a2fbc6970c1617da3fccc7d191e283c3fc8ca28a8b15140e54aaf922a1d6443d88e109c919a633482f50cd62aa62d98c1e81d303a448a4aa78cce19aa552c7ed0c3d287650e89148897094428c4449879e2332223c0c10c2511062238441089611342248923121d2a8e1fa895c83bf1b040ef4aa18d8617ee30e85fa953f242431d887d0be925564aa8914825f14240974a9d8eb2147a163c6bf058d2a56484869b0a5a143241bcb1b152a242a2bfc64b0c3a20da163c57f012504b6163812c952b157c54a4a9b86a615ac27a476d8ade1db2176c54105d92a6642e81e106ef326c1bb8c9c832f065c09b4a95895a24741a24931986a243c6148c3d1261172e40b85ca9353326c64e885d13521352549c56711992a463ac84f2951f282c1aa49178ad6245a546c6a10d4a07c24b1c0bd12c52a2e3a8834a898f131c25b88c494f3089438f8a7894cf2e040fa8b828e131424384853b133b26742ed4137817a184a090c121026e190a52dc1ff03e12876064875c93bb202c4b4414d829a0f0a4edc0010e591aee4ed85bd0a6e04aa35cc6b90d7625a24a6c219044e0852359c6b31199092633c82490ff3120c6384545869a1512340c68108d91ede309872c8ebb12ac46a83fa8d5b188401e81ca8d13299c52d45c78eba1a24356455b8d121eda1a2ca67129a2772124c75d129a299c50e83450ff209242e3855b196509de3ae868904ed1bee3ae86890df50d1e3ae8689068d2636344898c8cd71d74335429994ce253450e829889df253453384ee8d5f1d7435744778eba11da083c94d020d0cee3ae894d14ce287419d4669929a299c3344595929a299c2ca44c9929a299c264455f929a157a278c94d14ce13c24c4c94d14ce262217fc94d14ce0bfa178c94d05e1046e4a6811a895b299c256448194ce2534240468b94ce1a2a005ca6700162d4c5b446718eba299c4a68a1d0ce108ae344822a88db1a242364a898eba31a2543ca6716a12a165338b4e95031d746354a099226282448f83af072907661ff81d9006d29fe25584991179076620981d88edb202c3b64a139216) (q (ReplayFast.packedGroup 6 0x1ff65978a8d16611fe64eb8136832f065c39644498656225207cc0f901e21122009c0f501e2284a006c013001a249a313c0f501f6189a0efc71f03bd06060c089128d2703ec3618a2a86071a4c18147cb93060c0a34ac6930d290bf64c18694845708ac17e42e784560b9a357ca810d5d1db65408c808eb72a0463f4297852e2a1a04ac095150d1d0e5d28a3c8e7f2cec542472991f22a8a35cc9ad0d7117fe51185fe8e13062452446e7952224422fbc5f712111936507891082d70f240b5459f8c9a167a359c37109820c441da806f050e0da2358c0f50dcd088e23282228aff1ac42bf46898aca1aca312c76d122104e63128914824f049c09c467d910a287a332c3cb1135098e3d5826286270c4c39f4337866e29d230ac7f9129515e65298a748807100c2bc45ef819612522e3c90d0b0226d22dfc80f0bdd163e4c4857889f3262c65387ca825b0b1409644ef9716198a19bc33714a512760868708853b13bc14e4495922a21ec3ac84e4885f1e3c4db87868837086c50b44198436064c10a44118aee164a207c509133a142a206c4991069101e256858c88071654243866487ff23d446888c487fb2854542437598aa2a221b6cc2702cd0cde0f68b8a85bb130414383b513de0ab44aa429595a6261a149c8f510fe1ca43ad42778a12150c2de4257850e125211fc53b0bb508f6255861e845b2454201895107f9081e27684e711b622f2102c201111107be47781f883db16945b64123824615e20eecabf0cd107665418b09152e17941a241c984ae11ca0ddca33121905fe5c08b8302fe07bc0f6858e83730c1c6844147813a244a091cac70cc903b65418b090d110376091855480f701ec10880dc80f701ec486818701ba039448a890900f6243417080c908f223e40a385cf105a244c260821b03b2221443580a101d905ae2738a3a828f051c06e4167987a253a0a3c64f121503760a3816700f6242448980ff02060374148809f0e5a1d0440c890e81db130415a890f076a27ba06ec10308f205ac20d8419105a03fc0818291121a061c10d84c1136e0ad4487846708ea0ed42e9880b09f229141e5833501ba081c48a838f0eda2a440ee80cb00ce28a407681ae82d710b443d8915013e079a0b3c90900f6051c489890d030e086c26084790b2e08c40b3890b098220b42e788f711ea027c05081e7122a21ec3ac88d5085a0e3c523890f056a0ed41028a4d03f6053c148862b0ba629140e483350695059e52480a10e5a0a441428741056a0e442168051110a21ec53b414780f624340c3890914d2244c48586510c96059c4e1885f10aa027c050816b121a242410d89130142027c0c385970832079c48a838f0eb223545238825121e032c26083b5028e0c444ff8339066e06ec0dc416b94921cb414887411032243a0b3c07b121a2e5c4848a690436244c1168979142a2a140c38597044e2c6c0778a97047a242410d89150192037c486818705c2105467884c1090e2c2469089490136027c050872d1506079c1488285096617940b581670ffa1d0460f834513be352c1c8881916c232c416e8c3318e2340413b423d80f62434489890b0c96130423c8759103a23544968a4d121e0816405856709e61f1c4bf89fe80f701ec485847911f2081456a85ce840b01ec327890a82d72454064846109460fea0b3c915093a10bc1fe414d94ea121c5c540e591f211e440e85cf0c9e242a03dc90900f6040c07f80e512260a4404f872d0e82206448740e588f2242403d8a69020603fc072891503ce027c48940e590f61d6440e88d5085a173c3b98775056a244c47b88f5121e20e41e78291050e0ed456d86ad013e079c52340e3993632741ba837b123d01ee487823f1226028404f8909043608f456b823f00f6245448480c91226242c0508287076a240407189130ee60ad41e7840f01c9038e0718cf104362e5c102814d110a0ffc2088413026e0a420a6c2051962244c04d809d12162b544808475183e2c241268095150e25e450a8a8516ca2a0c4848a970bca0d145b0858b174628f44f385bf0d1a260c34a880b1476352c06484150436321c23c8d21085a023c07c80010e9a098c396814d0f12059c05b8a4918e214dc53a812b173e3404230829d02fa171a047c3cf1526033203dc90f00f62b5c11f891311aa028404f887b1212086c23c8287076a242c480808f0ee60ad41e7883901c9023e216823d121611d4484821b10f61d6446a881d1486037c405809d040a05345488a0f0f7e019c2b381af0b8a03341f981bf011e1d0c4b68131047205ac0448182847b0a4c2cb4183951a060c11e414d840a0ed423a82871212086c06f839b11361e243968537026e0db4095841f0122118416e40e5952629340fd82910d5901ee4878ad7047e244c46a8825103a1d64523887b071e01ec1a689091486026c2cd880b0142027c04e821b08f20a1c48589010e720394485890111ea23dc3b9885f079e20e456d40e5885a192c0a38293076a23541cd8311026a1e440ba80e503e20e542ba856b11da20643e3867d14920532149c18f10322b3a0a3c80b0eb22a443df85670526075430a8743081a1d6446a834b03160a5203dcad7047e244c46a880b0eb221ec25a819313a228ec190807b15220d2c4128567028e293415a81fb0e821cb211fcad7122608fc48a83cb079a) (ReplayFast.packedGroup 6 0xc4419a839483db13240f6458f96da163a2b9c57309f905ee0bd89090bda242a4a8c909044a032409547a18d8222ea250c0cb071108ce39088cf0465118623084a0895b0c64503429d85be1a1459286fb0aba12b44628b5709920a7453d86628f2f117c492462988b22492298c5310c511bd637a879704e916d640585330b691e763ce87a0925b1cdc28944b98a661432180c3f51179068e18f81a285e70bcc13d82ee814b253c25c8301014a299c29a48ef90c62a6c49e48b790162782097c71f025d22ce38f8a10904f24544458605104e0e3a450c6c113f110de21c8437123d13e661389e518861d6c34f8c930d5e1b8427c48799a02105443c4493896a124a3d0c7a11241016e02d8d1090e31afc0ea486b82b2058c31748678a66220c526878882a320744e2411d823a05444ac483d97161d0a3fcc701146207d23dbcab1039516e629785df0b710fce16f83f28ca316043184595916a22c4433449d9372293a23dcc570d5d104e5418a971572179419dc5350b4a1672124c33b04910fe62ce85950b4a14d21f9c5830df50d563ac8788858f1eac1e742398eb21e4a0d1c2ad156d060e419814d855611f206fc88903fe2882048c09101be24343d583cf1202242a074c1fb0e59037e485809108f203a448a80df105a261420b87ad0f56033448987a7121a173c29f88a703f61874487872d0e7220f400740df81d2245404887ab0f5a11e44858441019a037a074c91301d20f2c1e6872c81d3024448987ab141a1eb4485809f120207540fd8a61121d037e40e8913141a1eb443d853f085a07ec48782b5156e1cb2048c909121a11e422080df030603a4484809101be023c48a89510306244c477890b121a027c0508739121e0b6c22480e10346275c3db40e98d8a1b0c45b88b3149a2aca06fc8ef1226110406f890d12162424074891507960f3439640df91de24344758091110a110423c890b01be1b0432788f9058e22ec435877504a1037e489894910162424048890b11de244c486844101be245423189eb043623ac4428479029a065436286c3149a10b43288653019a228400082630e9a1d7c39c872d0aae04d40f88581026e186c209862f045a1c042538ab50b8905364848091121623bc489890d0882037c48a8463183e2e5c5b58b09049a02544f58b5716c62de458d8b2504722a0c16f855d0e7e1ed456889e716be2dd40a68abb184e2794005868d05fa310c34f86af019233c410d8d4b11d6348465885a10f8612ac11684330826243c61a8c3d06aa243c0c8818f10320284567435580aa22244a7876d0d96262c4c689cb1302329c64a8c7b18e2003433287f90cca1cb211cc09b1225037e48689eb043623ac23c881d069a2354072875909da23f40ca86c50d86293429f8653019a251400086b10ebe202c39c859b0e5a155c09b858101c218bc06f83f308c615443c0870103e102460488183121a23bc04889130882242c48480e9122a0f2c1e6872c8307023c23d40ef90e20d52074c21b105a11e41a688d501ca1d6427688fd032a1b143618a4d0a7e194c06689450d621d7c405809f01421ce42cd855703ce037e412849d03e102464848091011e03a2048c90911de249c1fc88ef1212249c4898441121a23ac47e86c1103a298c484821b0d861b140ca847912162934405887b0eb214fc52185570ca6033406f89450b2e25b409880010d6203bc048872d0ebe08e405c818287f30fe4405890d11fa242c48083cf04c61d343e983d282cf243c61a85b302cd14fe526853e88930ab422448718ea60d2a328c871085a1944128492791aa2872477c44100f5101622c80c9094e10123dfc6390006299a238c80b0f7d0b462ba8470845708ac168487f90ba19e20cfc19f05c11e3e08f878e90ab06344e841ed8cc607b414e482f85121f4c1b3456d8ada2a920b9c82f02e60f4a3f2c10b09391bfe5018c40840b0814510454587c61512324c07506bd156632487e48203040409b40ab96d624345ab8b1b150602ac48545578ad61fb43e3450f8202258a076c21b035d02ae0768591015512e661a890f18520dd461e8c1f0b66253a191c07506c9023e220808e85cf0b9c191432989720ca2279c56709e5023e072808e847f275455d41219216048411f408f9212023c4868913121e25d4050809f0e7620e437f419791e60d4a047c90910fe01ec23c855912261604405875910f6143c2ab87890a52028404f873b116610b453484190462242c0478001032e1cb237fc09f06561cb440c86208aaf0ad448780a1013e1cec224872d03f629342b380f88a1f242403d855912261604050809f0e76242c39c890f0542112439689d71166065a055c5350dfe0aac42a8aad1556155c055800514cd11b608d855c8703315c3ad432b86561cb20a6c14d158a2e2c25680050a1d08a667b8d051a3615c411482e708da0c8a0cbc839032e03841c0455990fe11e4489880b103a24b42e787750ee6242c06685670dce0c6424d8add13c6023c486446d88da156468a8d17082a33bc34348d1983e0dd244dcb1b12162c24484894f06ea1e64180889a918b2d5c5af858d0299199e64a8ca686eb16141ba8c350ccd226e55f84c90a6916765ab84c90a6a29ec2c742c78b3a0b1a43fc4e71225215658489090a6a163c419847d88fa2cba41cc0ff0e1120d668889ab1a25))) (q (ReplayFast.packedGroup 6 0x14a44fd40138406083c10889130142027c12f8301005a099c47c81fb14fa038448783b50026243c47c847910ae185c48680b9050e1b044c382ef0f82283412b40138026256414a82e11219099e259872c84bf118c06484ab11aa236c3ae805504ce097c04581cb03be29f406d890c8603118c0648913013e0284108820f04060c0425588d511b61d7402a826704be022c0e581df14fa036c48643018f4e032447c89130422083c450890d12ee12cc396402d88c6032447c89130422083c2d18203005a244c04f80a10422083c48786c1121a244c18080c105210c063db80c1039500b6487889d03f6242c49681fd025600b412089590e2e1c2446e88331219024e3d388f907ea0c04128857d0125227605082910f6e1cb201dc2110b4624a4216870f08b221a201cca1905d200ec01c483395a629fa408c56f1251030606089768e330f6438c47f9934224523f8c4b514d91fbe260897089f32444639848309f11ede12f8ab686af12d41ab404d809a01a2291c91510161d643d388d502be113c547445b82c21e1c22d85228f37244c3cac09b014618da2dac6370e4e15bc4cf85b48f23242429988ac8f1b1a9c52d817a8ecb1b044a1422d903a08b2123c4cb0006091a38cc45f0e311cae3aa87868e330a8c491422d91ae1492062c0c504591c4e2b4889c8e0b11cc2418ca28d771e9c40e88c6845b24540f083e5045919d64058533111608e2339c4c112a918a63c687908c2f0a1c37e4445888a2712305c90d003e005c0c381da8a3f147c4068a44853b121c419890c852f075429e8764849b0a5c5978095049a2c24583895f166107b60f6829c81df244440580ee8c070a443db45fb8fde2362227c3d90bf50cde158844e85ff0bfc19b45e98e3a29e22e5c2ff0f2916ee3cd8908814b0294487459991de24420fec6b703f909e607d82788ae70ac44bf456d8e3e2542119c81104650bce179890e8ac71664496454b8ada2442238c4711221149646189bd117913fe4d2890c84ab0a7c12a44dd8e0a1fe2149c8d3052511261ef8448848f091c64d43fd87fa242a25fc19d129912be00d801702f50076010801d02f5127e31d854a885b16ec11286ba88030d6449f408b8802022c09843eb855a0acc0cd82ad1032275c1704385910618ec216427d903a26aa013c0b1004e09f201ac2ef006a0b920ebc5630ae5045625f811480ff01fc0eb416582ca243a127c8cf0a49087e305824a82cb095c14382ee81db03b448589130f4e24445068d2112020f140fd890f0e5a098415740ed893e1ebc3d8890b019a24540768909110614cc2fb8913137a027448080a3078a07ec302872d04960e1412781650e5612bc45288c907d619cc33b86750b96087c20744af81da242448a8605103a1e9c4888a0d1a4217a4257421f92421fc440a821e895f0abc487449f8f5e1ec448580cd122a03b448488830a6617dc40e8913115e227c04e890101460f1430283eb02e2092c3398675081d07f647c896e81db244c690890f05621ebc3d8890b019a07f448687a71222283448083c504a207ec2748105030e086c175849f0f5e242c4d689010f4e24440fe890d07ea23e43d880cd0e6e1c644de8251136e166450689131a42243c15884e905d6086c0c38105078a07ec396836310f611ac502881b05060abc227826d08ba115421384af12260ac406580ed036a0cf426e8a28895f1c4c2fe861710a20ed4301840e893f106c4a6822f0e5a0d8c502844f05060abc22e845509fe28a424f84af026617a44528a2c8267032c30381b4807300e40994363922a129c48a826106c5180e2a0899c884f10ac4ad8426894b1174252415b9212220c299815a84f3242414d888304f108b6134822c835b032425381ad14d510161e381e107ca09a420245fb89c612dc42a4247993a217412344dd922613741dc83948be705ec334444f89d22814491408b92da022a222c2b1121d0d6e48487270be509e6301894083fb277c13c823112160f143d882510f5e0f3c06685fb019618743d3891105b6259c0df835b088a129c0fe81b4888b24543498909043626ba1adc3c5121618743d882510f5e0f3c4898d210afe0d6c48a8909121e0fee1e384e9056218a213cc90b13be0f143d882510f5e0f3c06685fb019618740fd89130f4e24444de8a0d13c2027c3968739121e160416d881b0de624544f8869312120fec20d818703d6086c13c43fb9a4211140828119089e24243498915094e0fea4f0c9df078a07ec48982bb1a4109e647c89b70369096612c82788f1b26443c649df9202242a4eac8d70e89273651481b4938f22844e0895684ab0a0c12a49c5921e0ed414749b991f225721d4c9cd075217c2370cc950dc2262c37586f104561a042b88d191a12272c4c08483194d26de255849b118526d60c3821b099926ce07e810b09ed26b604e8912935721ec28a43fd8df617b41fe4421938e1082271c4e312252676487846b05060b923cac33715751bd6652847287f709841fd4431844a1c7c030810912d903b606580ec86c72454064843084eb1bd43ca8274809b015c02683628f6b2d7c4b08b7b0f6926362a0828e86d313041b44989876a0a1c0284983958624524bfc2b5030925e606c83e513661f0219bc2df0d0a2c9437d8b6109020cdc14e497590fa21a22abc80b0aad258e48989ff076a) (q (ReplayFast.packedGroup 6 0x1cb44648785015e24843728245102a02043ce87c90c3102c647c890b105a024c36386c90133293413e409396ae2c6c1268b6305be1a1459283fd0f6a179454b8837118a1d0c47c89c7121a121c5b685910cc6280c345868d0606242c3278d4b0e6e257428988bb0e2e149438d87211612239c4888c7301322a5c2f28c2909e2173c598888d0cf6024a04cc8e711c634843f28cb11a0230d4620869f127211dc3ad8c3d0dd2173c4a7888d18f60eb437088150ede24f2049c24f0f09022e60f80df06d902062f188150bad01fe35b8013122623e404f80a1122a1cec116401380260f2c1e6872d122501ae064896c80c701fc396404f818e0792026c3b50a3500ee2618a1a806f19144594025816200940e5403190160e1a017c88b0c1e2502009c8f912260694489809b00260e441c9809f004a0ad4108820f0412168c1018063122204bc386871f0e3a2424064816b010200ec442887b12da04ac29b802f006201ac01b8829017500de28c84c3009a17140d78a7f0f5a1eac01b81fb030900de1c8809f004a0844101872d12e2026402780368077026c107871f12120324390871b0e1a1c3c40580130722027c01282b50412168c04585290b5a16c401d882b04a2256428288cd0125022e101820f0422004c04f809b010205ac4058391004a0ad410485a30f121e8c3a6816d0e9a0ad42b387b30f7222f4415808a82db16f42f180bb0a3221a443982bb038e0304483412f9226026c03189111016083c04f8013056a08442d18203010204bc48985a30026027c48783eb121a242c3278764825f24240ad88830a6605b409741a58352027c0098211041e069440c890e8353032c0648388834b266c22380c10349061614b890a817702ec07887ad0a0a2b4c04940bb90560ad4045409380ea243428087ee81170a5c4854081854a0afc0608a6f03be2432031c91300c6242c04d880b041e004c1c88393056a08442d1820303fa240412f84a700ce0ce4040809b0422083c38686c10776243429480ba8103191c2b1895d00ea242428180c90aa20944045803b0b9214542d6835508860202031c20f122608442d1890b0c9e07f448080630eca1ca448680c113b5018e101820f1226026c12f806300260e341c984a7069e05ec5ab82130126352c6438a8305be02742f28a970d0a041c1fe8cb104221c3c38f825b12122c240ec8c1f019223140c282b90576110c218806503c1061616f8685020e0ff404a8b650f6a1d0c4f3800b0d1a1a5420a8d01056a34840c28cf109f207b458d40bb8182276c1fa4093892e0d5a034c4571245019605d89928027243c0098911041e168c10180690352024c387864512120194535806703f1024e4898013122206a4253806911f2084410785a30406026c12f806703f21c2c386871f12121544064808b04ce09a44098333085a16f422c8529098a206c39681fb14fa0754070809305b6090c26185d284d3099c10983b50729099e00983111221097e2538a6b094206ba12dc91104d6129c38f85e91212118c064896d076106a60fe890a8117018c2538885110621ec0458269035103161938a06815b1994396408194d6129c064806312da0312034c013122208441078069122602b4396825b04be242c2618211041e004c48880ad0e5a29f405f81fd094e1544040801312220c441da82110406024c2e9890d06b2077c01c425f8422083c034891300262444056872d14fa038405f83b50bbe080c485873703fa129c2a88093121a077c360803909ba18f20d2c0e10349096e05f8a7d1336038406d81a5921a1b042e340ad84c2068a04bc3b50301024e108820f0cca030439640699212077c486871f11f2168c1c48533019601a436486c71226242c5268211041e168c14b800112ee1cb2034c95d1215015e2ee87ed0821004e009816b1225004e48980131212077c486890b0422083c060872d000224042374013921623e413386c10026202c06482130422083c2d182030c9e07f448089b90e361c8418080570f561dcc414874d0bf621dc28c8a7f0ec605240d7890f034a019c4b1852080af2404133805703f625644384057937e244c04e82670026240460f8a8305be1a1404a8a970bca041c1fe8b6503be07645b0858b03fa23143a189e700161a3434a88f90d82027c0508cb10426084410785a304061cb402b845905221d041f4806912b226ec3d6882b0d221f04242406991f21afc56986910ec6121202bc6c1137223e40ef8c1f019215b44b6802f006201ac14a80c903be25b409881fd16ae02b404b825b04c2299c12f84db0b8a154403484ab00ae024c1b0425f96d616443318c27062607f40648d4b10ba015425583f7012633c4643825f1246243a189c1e100d202242e24295924e0a545068740860323e43d38ad312ad099e0098c1f137e032447c8a8305be1a14489809d152e179408383fd014232c4108820f0412080c4868b6d1216193c0fe890116ae274c24382e10e5a0a44000846f07ea07642c8866304ce2564415890d050a1d0412d81db12da0fa433e842684cf0b7c342810707fa02545b2896116da24344e9874313ce309c4f2800b0d1a1a54621869f0d5e2c242438b57019223e46a5871719e2340420a83130c161d04638825b0eb6076c0bd896d08b2348458d855b09e20dd212fcd21068e31c4332890e805b) (ReplayFast.packedGroup 6 0x7844888a4506662652002c8f9006e243c14380930782004c48a820f0412168c48684c100c601d448587370c9e15cc172803509be15040ed804d0bb60014488850911aa20920a1c90b12262814009891501ca193c04e873711f2177404983c1002624542d1890f050e15cc172854111da176c48680750982018a044c089122904ce065893b026504e61d9836b127d03c6355878c818f0c44200409996ae121c27840939216024c04e89128127168c1098013122a00dc049813912261cdc47c864f105a243c14383b50ae602644dc80c7006e168c104820f0026245404989130142027c4878479082e03c2063c2e50a820f542ea85cf012e01d42d5888f111a031c373824f141a03141ae409991f21b2436380988273024c502891280c700dc10480628263120c48840ed8562025a06bc91511aa260a031c00f00c5024e485864f006e004c48a820f0412168c48782870126244c050809f076a207447c857301da244446a80c501e2020e242896508f2020c177803501ae036404281da81e3193c47c8573103a0ed414380f1010a0d7403a83d5131a173a078c3b50e6e24340788749131a173a078c50112e103b6485864f00262454109803711f215cc40e83b501261cdc14385a30622031c1cd8395102621ec48085cf10e626343b981430baa055439482530a1616b439540c791f2207439b8479111e223417285410ba2175403a824f06be03164a987c0816312d44e74093813a244a044c0cb0ac227042fe408586220c84192891111f20d3203fc7550a11014e0428089026100de48585a31226027439b864f006e2434058807f00262454108820f11f2056c4878013122a242c2d18913013a1cdc3f28111127a00140298913013a242c107821300fe00dc48685a30026245405880c511f21cdc3f2881d013608443d388d5098e2154292870d0d921b1c487809302221d5c07680c7027225da076c9150eae21ec526812f1305024e0f885090ad607e2029cc731636093404d8a8305be1a1454b85e5020e0ff45b2803712c22db441b85790e862434107821300fe02c406281fd090e2d5c2c88663140623e4050881d00161a341818cb10c9e33bc10882030ae61e64351847702da1cb418d80c700020a0c60f887b184e289461a89e5187a1d6c4a7809303fa23e439b80f10f6215f4364872908de1da4254890908a613341e0803500a5024e4808c7b02a20fd42378909012603b44de89b70c120612049c913013a242c107821300fe00dc48685a30026245405880c503fa080c266864f11f215cc175881d01362a0c67782110952182402988bb006a024c261838b07720cdc2528455145a28a4099415b881e243c2a083b50ae6056c4bb80db026e032c1c4415b921e004c48a872d050626740ad41859a963404370416d92ee036c09b80cb071105463968001149a167c0ea4139939204e2063c0a1018e1cb2097c1750c51031639b87e512221e9c46a835301dd00de0098915006e031448888d502a1043629e835315160752062c0370f4e244201bc90f006e0274489403791f21b04062820f00fe23ac2e380e1021a08442d18913095a00dc383872d0c2626c44ae890a806f1b0403f88eb11f2244c06285a30e6a00dc48485c701c202c40b68013122a21ec360820f042601fc475810d1226027c39a8037018a171c07085810c6208441018755030a24543aa800502ea17c42fe84ab01961b5c30981b5076a206409741858c521dd40c28913096a27420c2c9c7078a1874485416d881e0ed42a0809f00262454108820f026e1cb440c8283133a056e07282e4825f00e40fa410d8026207448a40c5821a083c109807f11d61b040588013122a168c101890f1226028404f809d11f220740ad873503be08b4097840f076a24242b98541099a20e40e58283133a0614062410d921e01fc00989150426083c489815b11f2271c3d787b1041e084c009891500fe244c0ad86c111d6027c0508111000a043410188f9103a077c116812f0a4a242425584cd1072014c0e582830eaa21ec0c2846b121605b42138901038a214c0ea81330bf905b604f80a11072072c141820f0406246c48580e1038224040b68558830b23e42b980e5076a00d20b6c0cb0369056e25b89d082a323e40a841578b5e16a427a40b1816224342c0873502b61b040ab415b816223ac48640c5903a1aec062891104b226dc029412f91f21c5432a8657097502c60588912818f0c6c38340b18026245440e8013122a02c4072815b10f6026c541809d013e0284487810f021601fc10985a310721cb440c8283084e214c4ea810b021e2454072890f0506109c429800102b620e443d8cef121624041fa84c1018e26f4049832d07e21122063c00107ea23e467789150d760314488889510aa09b404985fd0c020f1205dc565149902c6009807f0426084410782031226028404f890b122a2074480815b121e0ac448a846b08a2117422a887b0402043c08581fd11f220e40e5800105060fd421388530162149425588d512220c6c12c82af05d6014c13680350bfa0ee406589cc8163148c227891080af15ac02b40af836606dc25585ee80ff242c03f882d002633bc48a85a30e6e244c050809f01360274502873b1506193c47c80b10f5e1ec4480827d0b9e0394119809907ea1ca415a888f111a07ec292871b049e))))) (q (q (q (ReplayFast.packedGroup 6 0x243a1abc347051d0d562198354810b09840428b0886ab03542114073850e13041df807281c72c6c071434f852e0d1e61a8c3c80d7242410d806a868b14a415c433d92221eb4279433b84b62a9a19bc03103a90c7e143846b078e0bfc18f83e5066e244c1da8034866f0ac4489431f830e244c19b846b050e0f1c17f861707f624243968913076a01bc14381a3063e1e541f683ef0a2e0da219ccacd123a099219bc9110d66244a191c5db0f0a0c8a130c2610e7e2c6c0d2432f880e290413782c5890e0b1213dc473048e328a063ca970bca157a00dc3b5003609ec0634327856a2912189c39f1026232a180c3db0506246a17fc46b084d0bb644587f685cb09ac4b042e3803a037a16fc7270f210b6e0d28ac6858b2dac56342bf921a2db424382bb96ea20f215cc9dd1221038e0718b250e7e0214584846c853f0a7c48842a592122c1c2f683f2853f1d64470849d0c49020e345808281e7002c135868d12c203ca083c0e3020d0a5e62c875a852b31643b6428f98b21aba146cc570ed906a650181a8850b280c621427993ce06a2138cb8d0e8509be5c68aba849b09345b24095812a2d8a135c09516c9002e04a800a84d30d142c64267868a1642132c34516c1098616f8582849f0b7c34240af8b8a02ba0cdc9d7033507b617f81ec845b093c48841518c6a0542061c2b1018506260c9822c8267181c09940c1831203020ecc29f0f6d05f63d681d8815308c403a80a90bb5012e1d3804a81ef03dc13c417992b2081a0bbc4ed1225020e346808282371b4436683b681e72b443e5408381061f2a071c11b0d0902ce4868b6b0b4a01da021c17d02ee05e40714023804603cc13081fb12261e9c506890f076a26b4158809f01421cb4522854505020cfc48782b1076a041427384b5088a1c6423583fb016609bc01a8271008600fa079c90b04c2244c45c88b10f4e26ec3d687ab141a033425a8267096a242c0fd80f312260ad43488479013e0284396890f0e760a141da898904ca1212133c595121e2624133890f050e0ed423c84b503f60f2424283e5006a0ab4396426784fa2452132c421006a25e2130c90b12022562011c023121d096e264825a80472424011826109ce244a011ca0d1226139c0c9802309320d5a011c91309ce245450687ab0f5a1e9c45888b51212244c1da82a1053621f4132886f08f212d4011849302c90996489890f076a2834484826105420e54050809f04ca243c08b81190a8a0a04160844d05dd0996487890904c2283448983b505420e5404f80a107c6110422882c5050e0bba130ca0d0f561eb445888b5121e244c1da826105620e5440987ad04ca1264506819306ad099648a88270eb2219a130c4d3149a064c413849906ad097e3d388d50eb2155a084c4590212114212dc33b0b1d005648a887b0029096625e82e2849f238454e4243896a14420b4c32106ad04fe09f816884672cbc59884af0d2e1a94485422d832a061c47e890c82e7057c0b9406380c6210a109c3510aad084626184b5117d082623a82e2840709b413081b283eb06cc52641e5921a1ce430e82da83b31b1454941c781aa10cc212419b83360b840e541c5832602c20e0c8eb079e22ea0ddc8f10b7906de2f08723102106d617384eb045505b623c85410171054630e837e826f1c040f5890c81630c5405840c5986a243c0d486a91552279a061c2b5135502e648783b50519024e4758650810b242c58d85ed02d9020e3da8ad080a721ec3a784b0806724240618053036900a601480330c2100ee41b85908027245440587590e8e16e40af81f0800b23e4062890b000a004c48a89130c9e15ca002c005006e0a1c009891501260f04108820f0406082410985a31216244c396881d0c9e1cdc0fe80b9037624340a88733010a1d9448489b1026e038401c8083098600ec20f858905de01d44ec86468107193c1438083131206dc17681e083771c2430b8a27121106de070839709a1031601b8013122a024c10782030412084c002890b122620740d183c1055a0c7c1ca828703fa193c0db80c512a600ec46a891104b20cf4197899506ca21ec4bd8a25037506de327881d050e0f04041887b0b9e289401a8a2f036d06ee01a81e0836f036421541b394e22452025c22109b2119402541a98d3e30d462041a585be15720c2c565077503460dd8aba816702cc068836682db2c9437d4065879a01920adc227045e247a0a8c1950d8208520a1c6430dc618b2072c8f90f41021e29989fc80d30a8c034407d8d36155203bcb79171d018e423884d124100f644184b88047243c14384b5007a008a02cc73904c90016002809d1225001600289850026039448a4005800a244a011c3e10e76009401182e4808b243c1ee89f7056e008c14740059216004c48a8037000a0214050809f0e761b0447c890f050e20b404983c1041e080c32781fd0ae60bbc1728035008a2624261803b0a3201644bd8a011221011600989150142027c39d88f90c9e15cc01b81fd010a1b04143882d01260f04107820300c61504050809f006e07f4009891511f2193c2b986c10b4626e40ef8909010a1cd4143814301260f04107820300ea176c2ef85ab008a13040e181d3127e108c06c8087040226d40da81f1122212ac3ff87570a3d011603b807d008a00fa031c35d0c8e130c01d80d30a32) (ReplayFast.packedGroup 6 0x93c5ab8095010a2e5c04187b515a2031461a8b1b0dfe158c2b6890f1506093c5ab8095010a15745cb80830f6a2b440628c350dfe158c69085e50022061c2608915122605ac20a82871636032410d809d152e157c2ad827f135e070c497427f92161ce448983b5196230d46438d2119e224544888c7102fa0e9c221890104a212c423c83551a02124c13f87e3183e2a6415080348ab7242c2f68915122605ac5cb8b570246156a2b6cb070ab6096c04e8a968963242c31d8385149a2a8430e865b0c550ee66908c8f089a26041dc433b8142066a008c487122a244c0b58415050e093c5ab8095010a2e5c04187b515a203141da8cb1186a321c6788b5f1636242c4848b090192086c04e81a500222a5c60f838d14a2309c2b18c3d068e107c4c583f7052a2604229843105ce109c2b88d19089e33d42b6891118e231ec64784b11092326c64e885d06ee20140bd8205067515b6484821b019213041da84a70cca26d4006804d07d6275c01c456b865e157c04e8a968ac711ec1ab85b31265158623b847b18e2007c00b8a5c8abb0014487444b82fa112a2adccf1190e30d437f8c2912620a5422183f705ee32c44c08d210771072e48484630395156604e89128aa3044c4b589a880232424259802b0336004433945459202098c0ea4537813e028428b4531953607c2291ca970bca00ea162c83d058a09c216dc909160e17b416d4389901619341c4451f990e0fdc2218492829b26046438a5f045101ae035814c8397063c0c884b30356072a114ccf708ae0d1c1a482288a37045c0604501922a10546588cf118f612742d084ba89631054337844d130205ac25885a10a0112c664383470cda262c37a84b081df0d4c077451999ea115c288843105ce237c21345178966066a289c49b03261fc218cc49b096e0c6453644f1879e23f224eccb11226245420a8cf102d6135a0a6cb1b029a242a237c91519e21054278445984a20702202c5e505e90dfe486848716da2d5c541837f0a690536209814d0a690f565ab8233127a2b1c035c29d0a6901564248055037233bc20a847280ab33d422b851104f611ba019c1050436129c22c8033020a086c064806b00aa1012183c30709390e360c1838d07aa247413444ed9a3213b2288cd010ddd08a668082288a1717740fc44ed885a3454276438d871a060a282ccb1092514063658849131612c227ec4830975060e5b58b75121a29040c1832e810b093c042424d849a2582036c66506e2072c0368a0088db34141158d1b08d913e637a8cf51a0a346c216822b084e161c68a846510fe24d227ac4e1045513ce21a890104a112a6643848309510ee668083b889c3109c67a84818ae2341468d43b9922a33c420a848084b30ee4270825889731b2c63d84b889e333d468c8879085a13b62c38427036913ae484872700790026473800889b3220c526851489af309c1a383f7092512a635e84a889a7210468d427f94a2321c1c98c27068e30f44c584730e9626043f1827f07ed08a6377822889a32a9c33741259a4215c206ec7bd0fbe049409380dc898f00741b0427b9a02346468d8d111a26218c682843d04f512a64c584a8897b120c250c6cb0cce0bdc250449d8862127225dc6cb0973199c24944738dde11ca258ccf5060e113c440846f886211ba256cc7b094912a63f184a0894b110c647898b08821286375898108621d2c24ec22b1a3211b224bc7e30927262c4c084818dd61d2c239c4311a3211be173846d8ae2109a232c6871a2d0c1e18386ec88af0c1c685445393961bb2227c9cb1a15113664a8ca88887324c3674441992632a2005c00b0d1d10ce005868c8863352c378442d9a961a0a213cd4b0d01109603384fc883f226c48743dd87ba245220bc4c314e50db604e891285a30b44486402186da244200dc021003501a61e3806888230994240426984ca09a2060c3cd01810e9e1d3890e84cb0984132403d807a2422083c1070df510064688c7a857724345b585a505750f8e3598834876324f41e088f284ff21741d8405b80b60da413f83e287db1a9c35583ec87fb0a1c33943f7990e0fda1fcc9130742135c1ca43f78e220a546494347990e1b3c35e8c93090631c41cf4295868e0a521facb6b121a24c42f283f887e7016c1b4892080df01bc1b88972864b0c841928716877f139c1df43f186420c944c343ef929625f2089cb83026e2e0200fc021003e0d82085c0fd0216288200cc1110226288200bc01700320d821f6ca3102f50496092878e87d3307c468858505290d961b28472823f049408f878687c73444689805b127a213c2f342d18df20b421eec8530e890f262b2853e877f0f241df43db91b61e9c3e3414b829617aa1eac407071903b6076891287232db41c8890c87970f2c2d2883c87972b3415f43c19a22344c02d884f0dc90efe18c849713c50ede4a78294876708fc653839319250ec61b0894e874f1bfc1c9439f984e0d3a1c8cacd07210d3e142834e867300145cb40e39636242c071855f06710e5e071836b9636242c54b8a830bca157c1b54123921a2db4243812284f709ec67a4393870224dc14b439196ea0e362438a408717059c46843899212222c2fa88870a6207c21c3c0b316ae1ed21bfc5e504cd0db640586e686d72a5c32c833886d334444278d1286cb321c30a43619112)) (q (ReplayFast.packedGroup 6 0x31c4541824f16ae025404287b5086617b458d891507f62c1c0d28b5f080e0b141818145183e09e423b8415122233c40ef8507172e2a5c680831f065e16745b58c27068e2344142898b18f60fdc3758c8f13021d2c237884906ca15442024145921e24540088069878e051403441ad921a0044487831f1229051608b876103b21cb2045ca830115039661380dd986a30f41a1405f8022243c48a890907f6244a015cb5711a2253c00f80190615004648a891302d62a0c1278b57012a02143da843316be00ac5b58b7500be0d7c1388303121606b406280dd18e611dc4888cb1186a2a5c48a84151a4233c458d80110bda077c5cb826f074e340427e8c7b068624c461e8413184e051458340119506093c5ab8095010a1ed42198b5f00562dac5ba805f06be09c4181890b002206b406280dd18e611dc4898915121e2444332809112020f146588c35152e10544758d2119e2242410d827f183e29440728913031e1cb2072ca6b00ce03e412880e5172e09bc0558057126231ec68084fc828b09fc60f40dd921600440d6802b00be02444898915121e05140b5890f1506093c5ab8095010a1ed42198b5f00562dac5ba805f06be09c4181890b002206b4062890101220f1456988eb01ca2e5c1378c350dfe158c0be8d010a8a07543af874d149a202c2d08cb10b021ce42f28a97122a10546908cf11636242458480ab185224c414a84bb18f631f4638827f0fc2307c06e8aa70c72007c0ee4145920205f40ea874d0a8a0a24526880b12261ce44418533070a219c3c9847905420bec27d824507ad024636181e481172d5c553801f002e299c19d405f813a244a01ec63b0e4a1a6401e405787020e4c00f801714ce2902027c09105dd00ae0c38915122600ac24c8168805732c44898487121606b46908cf1122a243c541824f16ae025404287b516361054015891118e61994027809d1225013e54b85e5186a013c253800d0142066a027c909160e17b40ef8269099207b45cb883d0a6a1bfc1c98083018a24c42b18c7b1a0213f2015c915082a32c4489890b035a061c00888eb1a4233c44878b57150602145af824f012a1ed458d85a10f4e202c015809d122500ae54b80c70bca240461a8ad301ca2e5c0418ad1018a00ac2f68533065e1bfc2b1804f121618ec3d3890115a630d40be87390b42245420a8cb11226061c6908cf104360ee42588c7108f234041d384bb18f60a1c260835500ae0ed414384790436061c15082f302da00d453284db07ae019c56487cf0479015e60f8c27187a253c00f801701be0d8453282f900be0faa027cb0704b630a449882951a0212ec63d8c7d18e2129c1cd86b3183e2a9c1b08205009e015c11281448057093c5ab8095010a020c3da8ad1018a30d448585a1122a10546588cf116be2c6c4848b090192086c1dc838d18e20e9c23b8d01097631ec498825b00560074400808a835b2a0c5ab8b6d121a121c0428b5f16ea06b45208339121d0b6e58d82db12150d7e5418522835b244c48681ad031a245424c8168835b243c5ab8a83010a2d7c12780950f6a0afc2198303035206b44858c350dfe158c1af8b970bda348467889151636244c658844f024630a4498829508a6242c2f68b57186a24342438b6d122a243c58d8a83092e31ec63e8c7107722c1c2838a970bca19a224bc915082a33c465880110b42348468084ba88a724446398c7b082a340427e440595062a5c202444f813a031a1afc005121d0d0e5ab8a83014a179401d433b8bca0bd20d6c909121a244c487891506762a0c584890906be2e5c4868913013a2a5c1bf8c2916ae02145af824f012a1ed415f8285122a032410d890f08660c0c0d4856300560fa44688c1f02d634842278913076a086c253800d062206b41a183eb0729113e6388d010a010cee48884a7001a199419d43b99226129c0068665067500ae48989090056027c28b435f800a243a185cabf0245031e54180c685f322440b6878a8387129c2608ac903860d7a13fc915094e0c2a008cb57150602145af85e50aba2e5c0088b6b16ea09fc137803b0ab22a5a13fc90b002224345b58a83049e2d5c04a80850aba2e5c04187b515a203142f28913186a34844878b1b0dfe158c13f85ed089e34842f2855d0022243413f890f1506093c5ab8095010a2e5c04187b515a2031461a86ff0ac62dac14383b905f200ec2ac8a9685f3242c48089310e72244c1da8c35014a14d461e82ab12d6309c60f839b05420be448882ef02fa11e412884b087731bfc48a891302d632c46438d2107720e6c60f8d010939113e583844f12620274209444f8dfe2454489816b1962321c69083b90736307c680849c889b0e0424b43b999e231c41d38c7b0886262c1dc427f972e2454489816b082a33c413f8507152d09fe5848909121e2a0c1278b57012a021404187b515a2031461a86ff0ac62dac6588c871636242c01d80ab126230a414a83f7088626044c5845308620b9c21385711a32113c67a836504fe0e6c60f8aa7003e005c00c8a6703b909fe4888c71190e31ec647844d1302114c21882e7084e15c468c844f19ea0d94424885d06ee15442f940ab961224245b5890d015601aa008c55d172e17944898d21121e2d5c541808516be2c6c48580110bda15ac4858a83121e34842f2855d002217b448a891302d6) (q (ReplayFast.packedGroup 6 0xa4c46b8cef144220d40f786a91a021c9c23b8b090d7a2c6c1b58a5504b610442e5858b0fc60f2c1cf4025922a0b7c489882d068a0a1c260892f00e201d418885d306e621ec46b8221012e166c012802700ba023409785690bba164c36a81f884432454416834506e6235c1b187f90ad217742c986d5125108565cb8c1f049e041c135843305fa09942c58ad104f232c45b68391184e0a141ab84d711a2100c58d408d929a0a1c260892f00ea0c442e9836f02720ed404e80030bbe14ec2ed80a90e72023410a82210b86108a1b1c59b11e50356487890d001e3484037890b0e722e5c60f890d0b4a2a0c1278b6b00160bf4042826b01662b4413c882d050e244c1da89150afe0d142418311190e235c67780d914420d8c416834506220ed4486828701b22e5c60f85a51506093c5b5800b05fa021413580b315a209e448a8483190e21ec46b8cef10160db419c8c7306d604bc23b823f00061af41cf80d50fc6340412d4363986a294423d86bd06aa1fe449e8a4d1a0226b40be825b06d631cc1d943558a5e23cc1a9c0530a85050648a88d70b361d9c09740d9921a1ad42b485dd0aea1be43cf859306e623ea06acd111a26102421e80d880df003c416834512260c44690891510f632c446b8b97121609f416f82b50eea1dcc19c890f14460ed44d682eb1186166c1ca8a97073a23cc09f81410986243c4ff836f00de28942e18a69129901be48782870622130c03783b5006a013406a841682831dcc48a887b0bf21d145238607022215a43bd8276827f179448a88d70eea1dcc51188c3098622f44878345052633bc60f8a83049e24345b585a50afe27c414388e900160d4409f814106ce340417e8c7311960dcc584826104ca09ac2c582bb047e09e41cf84770952016c3dd893c86a3202c4c3817d005b00b44ac4345922a235c48886250ade202c55787ad0c0e29341a289fa83df245443d85b911fe07c43a2885902e221144258607079207ba043c90911061c9c2dd808683bf152c48884710ade202c3a981de852f15a4285412f922a1d140f88755025d021e2998727010e0d52058c91510f623840584213873a0884230417596d6243414b83e918e6104c2da8b088163202c3ac89fb0efe2abc4c186290a5205d4109400f922605ac48a800f06a2139c05883e107be1cb21a8c9110ade047a14dc09d0659084e3ac88e10c0e183410981f082bf30d461e4127929e006454183f5129e007c55f40618eb22384405856f10f6049c03084e502be181c1a98a4d0f8e27ec2948350824f14bc09381ba805f242414d802e85bf0b7c484435583e215a41dd402f805e24221a1c0df09a10a6e29988cb00a6159414d433b95060e2c2f2840286571054677400f801e139c48943198cde1c12179c4830ccd06be24186ca82e7202c3ac887b0f02153c314414f922e2442007c90f000a003a09bc137107d047e488802300410186405881f10420754016ca4d0059003e008887b05e6086c40e800f14d2047c1798913001e03fc195890b020629a4008881d10f6053c24d8105043600043a784c513ae228c030833a829f053c04f8318829f240424d881d0436243428981f700c207540d780cb1541047e48887591016008c46a80210c9a0cf41e98067081a035c1c7817302be062c15a8a4d03e2053c297811f085e116c4d9862d08f209c2007c011103a244c43d82f3043628fc007891315ba02c2007c9110eb2202c01188d50042193419e83d31486019c20681af01ae20940b98489121e062c52681f10a1207ec08f84190b361cb411880a90f0a003a19dca43035d0ce615a8097121d0cb654b839685e70bcc273891285e70bcc0088909065a244441382f0866f2a0c04e8a54865f2c1c4848c1f0cd22a9c00e86a701bd075e1e783c503ad076654b8b0712122d5c541826703b10cb648980b107be0f84396430b916e209c0be8a4c85e7244c2738913093205a2178c911116e1d6440588d5067a29320a2c17d02890b160778910856f1af415b424596ae253c1c5801f0032091215bccf1122a1054510844c844b2a0c112409381262432155c7e304b50a76332872c844b179411240078e5e001a144c3d10e5909fe1f78d0484e3243c14389f505dd0956050872d065a095212dc1770a0909160788122844b2d5c583826116be242413482f1044908f63d880f8844b29041558b57065e290414e83ec83db2a9c1b241df8ee207c20eec94f0716007c00c80f10b39076660f8c35121e022c257801d0d4e1aac56080df0cd5022e54b8c350826022a018c7730061029661a826f10ea029202fcc3514a2243c1378563184e017c26b41c18b3a2a9a0d6c3b509660ff2008c0111292244a09dc0950865010e02187e282331e9c0be8458801b129c332800d13ad01a628a87750381017e61e80a4806712a438184a480230044487805f122a244c33280330a361cb2019c90b121e004402f80330c7624541e389130562220c33281090a66243439c8069012e0ed417c859b0142027c396898d1006046422388ed01c204ec42d83bc821302744894033922a0f1c23584a7121200cc00683630212063c15b41459202293419b405f80be24540b5891280bf244c0d6805f12222454008890b02fa1ce448782b1076a263428383d7063e1f84048854480bf0044485890f190e32c40d6805f0bca) (ReplayFast.packedGroup 6 0x9f4480890f121a0a1c2bf82df12261ce46908b97183e2dac541824f0b4a002c17e86b5076a30d46438015082a32c4046810301fe2c6c04282910036340413589f101661dac5688b0904f229440d28061122231cc24180d900da11dc102847d0d7a0e0456687e3047e26046138349187a11cc4a7806e811b23dc486890105be1ce443d8293121e005402d89f105be243448987390d6a243c00a80010e9e18a413a872d016a038431e83c30986229c03a892f0c4901c647b890105be21ec149890d0d6a244c1da80b500b603844f8874f0c5209d41e1863d00ea130c1ae406f947206e2030c90111ae15bc4ac854513e60ae41088373105d016e48686b50af61a2400d88a70f8a02d200dc91302fa0a744884019983e309c61a8c3d190e2dac541824f121a169400582fd04f20a141ab86bd152e135c249894f024e1f8c00f8019161203c40ba401581aa243c48a890b05be244c02d801b086a0a7c00a88d700c2041443d881d120201bc050831b0e5a000403882ae80c3242c680806080e3080c0ea4061801e245400d891300b6027421a8c35183e2c6c5418085120202345cb8b6d06d62dd40688c27187a093c079824d15a209e440e80b10526348414f8a97196233bc2cd806118e60e7c23b80710bba15dc14b84690e4e1c8c40b881516120fcc27e8c7b129e0b8c19d4071922a0a7c6778a21129e31ec27e893d0fca23cc39e8731078101be0fd89770196240a00dc90f122a20741a289130622016c00a83b500360ac4076839505d600bc1ce8105129a041415883b5098211ac49189ff08aa0dbc0ad811480372e5c541824f00de2454489805b013a2a5c2f2800f103a0d1400d86b302f6041c0798c1f05ca2b4413c8287098224bc03a89ff06e62db469084831962340458d80c70722309c14283570b3601c441a85690bba0a5c36a859280e3321c35e8c1f184e0a1467784d7092623443f18403073e2c243cd8c7280df245440e83451226016c00a890b050e245416f83b5062221ec260892f00e2074c4b280a100de194c07f89d710da20643568893064d01be260892f039e106a02dc915103a003c02d890d0d6a23ac48a88d7117e1ec43d7890b004b0094486405b922625244878913013a243448a881d12160a1c48983b50e720d14188887b0d6a005446b8901027e016c69080ed0b3623cc23580d911fe0f74430814080b7003c485891505be24344898739120204fc40e8287076a0d141888cb111ae2e5c02d810501da166c05b88f300de03643fc405b972e307c48685a51506093c5b5800b05fa0214135891512160dac2c582bb04f208fc613828506ae003c4898739120204fc40e8287076a0d141888293196233bc08588f701b2288461a8c3d129e0a3402d8d010a3d05063e0842a80b724f441a805b0a760dc42cd8322816f245448582df121a244c39c83b5103a0d141438311120204fc06c848310f6321c00a88d7016e28845cb8c1f121a1694541824f16d6002c17e808504d602cc5688279122a15fc43d8cef001e30d4528847b0d7a0504526859b135a05f4479836b1a0231cc49e823f07260aaa09fc915103a21ec48688d7120a17fc2bd8822816f0ce404b859b013e04bc40c80030bbe14ec05b83590645042e48a881d1962244c13e833900dd03564a48912802b244c4a4801480df2454486857f11ae261c50686b50a4a2a5c1aa813e802b20b400a806f086a242c058c91511ae21ec48089050bfd01be00a800f122601bc04e890b121e24542608b97183e2a0c127882d11ae18342fc81611662179454b810704d610cc17e816302b234044318cb1122633bc14380271a421fd443d8345120231cc482892f0bfe288c03a85650cba1b7c3938b1b01c62c24063858b042a172c5688739184e0e7c13c86f3050a0d5c45384a880df243c00a800f122a235c48686b5105a18342fc816302b201bc47589e90fba18ca037c015122a235c48686b5105a18342fc815912260ed4143834512161ce437b82a709861922013ca05122500564898a050029009648089f0802b003c48a80151226009c04e8435121624040468b6d105a34841a2887b196233bc5cb8c1f1506093c037880b004a31cc11b88f71a022c6c042836b049a03cc5ba80d115a2309c1cf8279050a0d5c2cd80b101fa042c3f28731076213f463d815f129d02c64058c7313222a5c48a88d719de04bc26581ff0bba1c4c14b83c10e4e12ec5848c3518f630f406a406f922a005421a882d10f6235c0378a4d0c0e06cc0b8877b0a12166c0dd406f983e24544898027013a20b40078015086a2c6c4858a83010a24040468b9716da0dac5ba80d1184e093c079824d15a209e454b8d2110f60a4c65888d719de08dc05888f718e60e7c23b8d010b3601bc3b387270e461fe42658b0903fe17742bb8469102a30d41f98c3d097631ec06ac33b098e253a046c8d713d21ebc4f8406f922a21ec1d285b90ff207c4526860702e101760f785b910be1fe2013c015001e245446b890d13d21ebc3d8890b120227c2012c91510f61de40fa4015921e20b41a2891301aa006c1da806f121602742418311190e130435982870ba624bc0bd837300ea009442f8339064e166c61a833518e6009c2b485dd074a164c0dd86d30ef60052013cb97183e2a0c1278a970bca041c135843305fa003c47b8d21122a)))) (q (q (ReplayFast.packedGroup 6 0x309c2b88c3d1a36253c13f40b584de307c61382851506093c5ab813b05fa09e41ab8cef0bca2a5c008881d1a42321c6808cb111aa035c18588251612022c61a80a500be0d941fb8d11130210f4428843b045201b606f87bf0491013600a8011001e20741438913076a086c5cb80b5090e1304485806d04fa030c48884cd062204e44ff804d064e0dbc1998331006a0e740d881e30b8502d66778b97183e2a0c127801516ae04ec17e8095065a162c56882791a42321c6808cb10022003c4868b6b16ea242c05a891118e630d4241847714a21af402b898b09521f8c6888d1310c6260421e885108761d2c06f87bf0dde02da036ccef19622a0c1278b57012a0cb42c58ad1152e17944858b1b018e0e3460f8011186a294409d82fd04f2309c1ab8347131630f443d881d1a42340446a80d7071e209405d88d5121609f461a8c3d1226207406185e5152e21ec6908287076a2a0c1a68351023a151c01a806c81772db4015835f07ee14d44c0874b0dde10c411584270ae2346468d8d111a0a10f467a80df03d902de5208431184e08ac61e8427129e15c451c84d2816b307c541824f012a0cb42c58ad104fa30d452889010ee60f3c489881d01862dd4677813b05fa09e42f28a9710f6348414383b5190e340465888d5069a0e3c185844b064a1f0408e8b0911f60144193854714aa099c19a8035071a02946388935184e158c14a84ac81671e9c46a875909e21dcc058c81d11aa155c06b882502e502361b284e0810f23543d387d707a501be40e83cf11d61ce42c081190c3a2a84379891103d604ca036cd011962244c60f8aa10d26107c1fb89810e961bbc218822b084e15c468c8d13126a20c41f889888073078424282350681005600a890e8037307c541824f010a09ac3da8ad114a230f414a894f00ca296406f40158036242c279800f0036207467889c3121620b46588913002a2e5c60f8a83049e0a1c036831f0982071c58d80851a4209ac21982fd00de242458387270bda069444c8acd186a037c2c586a915a2294423d8795007101b600d890b00da242439385330c76220c043850c8073244463983810071021e4868913076a240439c85b5010e094448886770aca0c441898327148a0ac41c24087921a1ad448082510d1215ec454858880db244c00d8015121a1ad448589010e7209440fb817d0d1215ec48888a90b12199407089d7016a1cb200dc9131292006a019c901086a15bc40588db0f4e14943fd8379144615143a687d107b5002e6588c1f172e2dac541824f121a169400582fd04f2309c1428563068e262c20a8a970e72244c27482870d6a0ed469081771a021bac218822b084e15c468c874b13020fdc0368311007203641cf8c7311b600cc3e0898908f901b660f8c27172e24442da8c35161230f4093401b921e01b448487270036242c07b863b1132023421a8a4d01da021a046c06d1216003c00d89090c7613ac34e87271132220c29980f7007a0a4c21a8901149a13641e2808711ee20241d68383023622fa036c0151216006c036808d1496016a046c901086a24442b7880b11b61e9c4b480fb0bfe166c0ef406d921a242c00d8739001e243435a89010122024c1e286db13d1006e485801500da006c046890901ee0c7c48985330e4e130402d83cd01b625941c28a4d06720612046c90912261e54488401b972e307c541824f121601b4152826b08660bf40598ad104f2321c00d800f011a244c1888909121a054439383b50c76226405b82b101da0e540588312816f2424393889912260c4414383b51962307c61a8a511a42120c48685b50e7231cc06c8d0108ee0ada058c0bb010d023603689090b6a2442038c1cf03a20d72036c015121601b4037c913076a0a1c4808a4b00b624442b7880b11b61ae42cd80a1013e1cb4479829103ce1fbc00081a3127e01d413685030a4224642ff89a680db340400780151216006c00c40659506234429a85e50075006648983fb1a4210545cb8a83049e021413580b315a22c6c6788cb1013a0dac032823f095e007454c801880cb348460f8a83049e09ac21982fd01662b4413c8b6b121a031c566823f184e0a141ab84d711a2104c58485b50262006201ccd01082a12a2019c90d16d6244c2748d2102ee321c6588b97183e16d45848d01082610541ba83e90065006e487801b002a242c16f829f007203fc02d4039801e006c485801500720b7c14f82e100b7244c332872c8073235c486857f13d224041e2401b9226252400d402f92222564312401b802a243c00d831f1226006c4878015005e025c04f890b07d60b7a017c9130036243c00a802f1216240401c87730b36028404f88f300b6019201cc9130036242c017890f002a028404f805b0071019643d83b511ae2444312856f0eb228344ac87ad045a07ec30385ff0e5a210c140818b127e15240f8405b8cca066a01cc27d11ee240443d8293122218942b781b70f561eb411685ff019a2664436888d0bd5006e4878913002a006c48583fb05bd006e487890d12160a1c16f89130e72005400d880b0672025c488827d055a0c4404f872d13ae01c200dc90f121a003c48582870afe0b7c4898739076a005403682b5149a15940be86890036232c4888a0d01fe02fc032821305d6016c2a988fb06de0d6401a80390432170a036c00f1216) (q (ReplayFast.packedGroup 6 0x199400685970462242c3f2804114961cb2020c9010436165c11880c9146e019c4d7890d0122160411e83c5149a0754358875f026e1cb406783c2800f006c6398b97183e2a0c127801516ae04ec17e8095065a162c568827908ee179454b89111a42007c2cd8d011962086c008800f19de023424384cd12162c6c063838d184e0e7c0d7898b0082240400a8011172e003c003817704fa018c3b9806e800f307c6138c35187a31cc541824f16ae04ec17e827908ee24441cf85810e7202043f28c35196206bc4c585e5152e348468089130022307c54186b309060d844a78c7b05e613f44c08369046624f402a876f0bba19bc40b87db154e018c2ce88f516120fcc20e8725000d01065b6806506be31ec29a82f313021d2c3778431008205dc25e822b10c6109c61a80df0ae22a9c337827a80830bcc4c08535035e262c6908c1f0082091c06f80550cde30d4553408d99de006c6398b97183e2a0c127801516ae04ec17e8095065a162c568827908ee2444690801f0b3634046588011001e24345b58b75121624040488739078a30d43f28a5100ae06bc4c5806302ee2c6c1af80c704de005c613806880df1ec41e280cd00dd01a602084ca80c721ec40e827d0ee601a2020c11310c614d420084fc802f30d40528c7b0cce12ec4c0869707aa015400b84d08037244c04e80150022003c00f859b0036242c0458a4b12021d6446a87a7101621ec40e805b00420f4c50587e70fae1f643e987cf07fe22fc131800908d204f42f080630a11006e5cb8c1f1506093c00a8b5702760bf404a832d0b162b4413c8a970022003c46a881d10f61d64521801f0f4e155c405821b19de20940588a210eea30d40598a51121a2db42b0848716ea29041af8c2701ca006c29a8aa718fa168446a87a7103a34846808cb1122601040bb8a6309420f8c043408b920223543ac87a70aae21ec486809111d616040be873909e215143f2875f03e2186c435862f02ba251a020ccb10cce2604365898b1a02244c25d8055106a19bc3598c70803f166c6808cb11226005410d8b97183e2a0c1278b5702760bf404a8011001e321c1da8287003e041423582b109d20fec2cb829b128a33bc050809f140a08c42c5892315a2115413c808d121a2dac5ba8041103a086c082891309d225142cb823111aa035c412898d011501064888c730622120c17584770d7a262c1af898d04de23b41cf87e313021d2c377803e803f244c04e801e807f2a5c6808cb11226004460f8445006a0bbc072803f1472010467a830f1a0a346c21681b5084e161c68a8d111a26218c21d82530619023614383b50a1e13044aa87ef039a0c02045c17d11da05cc432885b0a3a2932026c177016d00e64c0802b8692017a00fc04d0072292c0468913007201341da8cb1186a2e5c541824f002a2d5c04a832d0b162b4454b85e512162c6c063838d183e309c142813b05fa09e41ab834703d2121c20a8d211a02003c61e801f187a00443ac88d510162c6c4858487082a17946908287190e34045ab8c1f1506070c0be8c7100a22c2420f83f718f62604647834900be0d944248c9b10ba0ddc0a7817b0115007e5b6802b06be0fdc29a89810692017c1b28aa7060a0c2400f801703b6136c0ad84a31591023602d8910811708140e04039802a013420a8b97183e2a0c1278b5702760bf404a832d0b162b4413c8a971a42321c6808cb1001e2dac5ba808b001e0054008890d10161d640be890b00a22c24489804d007205dc5ab832d16d62dd420a8b97183e2a0c127813b05fa02542c58ad104f22a5c6908d01196230d45288b1b06be09bc0528c270ac60fdc1a38981069211cc0dc836501560072045c91118e6120c23b86bd06be09bc613839f0fc626041a4805f01ba28e202fc1b908e605dc183401d81162a9c00e880101bd0146349886680731ce4480817d11aa21ec40e8287076a0d341f8835101861eac163864b0c3a133c22587c10a8e00d417788fb06ba01441f280d300ea00e2026cb97183e2a0c127801516ae04ec17e8095065a162c56882790bca2a5c6908c870b36340465889130436003c6778949009a121c4858b1b018e0e34613828506ae0d1c4c5805f19de32c4541824f16ae0254196858b15a22a5c2f2890b1636031c1c68c1f184e0a1409d82fd04f20d5c1a3898b002221ec40e8d211a02235406b838f011a004446a8825103a035c6778cb1183e309c1428a83049e2d5c09d82fd04f20d5c1a3898b1636179454b8d211a020c2c5848c35187a107c26b83f71a2208cc4c0843d0b3a1d2c06f8aa70dde02ea046cb6d00ca135c1fb8d1104662604428874b00261bbc32f843116120b9c17a808c80bf244463984cd0d66120c1cf83610fc626043a586ef08620b9c21385711a36341467a8a39129e30d461e404d801e0134489894919de2e5c60f8a83049e00545ab813b05fa0254196858b15a209e46438cb1002224345b58b75017e2434489801516ae0cb45b58b75129233bc5cb8c1f1506093c09d82fd012a162c56882790bca2a5c008800f1a423404658830b1612099c02f8233016a2c6a05fc91118e6120c23b86bd186a02da05dc365086233d41738481084d02de4c58911090631cc6908c871a02307c52880570fc6260412d874b1a22344c43186ef087a214421d843101be1efc1738a41084e) (ReplayFast.packedGroup 6 0x2a0c1278b570276307c5cb82fd012a02143da8ad104f211dc6438c35030e2dac5af8b7514a2015c2218913076a0a1c0c8881908d600d4008887b012e242c486819319622a5c1af826f014a309c1fb8c7b1302323c1a4800d0eb205f40288909161202ac1fd801d19de0d94336874b19ea1bbc27c800f10c204d2006cc1f186a2e5c541824f16ae025404287b515a229440008007030e2dac5af8b7506be09bc61380a507ee063c487802b02760bf413c8477190e015c2218cb113020d24486890b0e7234041438913032220641da846b05de11142a08193122228e4188800d05d60a740dc859b19de082c05086ef11da1144073803e807b0274489400f9a0a346c21681b5084e161c68a846510c619e424184d51221003648983b500920112000c007041e243c0078011000e064c40e818f1226064440c890b030e24344758b6b1506093c5ab813b183e2e5c17e8095032a2a5c2f28901012230d41e28189117623540bb891118e62c6c042803b01c6031c3da8b7515a209bc13c8a510ac60e7c0008d210b360032007c09d12250036680890d0e7232c44898b6b0fca00340568cee800305dc480890d01221ce43f9891310c2166c1da846b01421cb418d80010506003c52b806705de13dc12e4007800e243a00fc98100720d2420a8cef003d001e0028006803f33d422b851108623404236401592221e9c46a80ee801f0c5c1574007921e0134489803d09060ed460f8015003e24342438b9716ae2a0c0038b0704c22d7c5b68b751482309c12780950f6a2b441428337121230d461e8245052a242c2f68b1b0212101463e82f302760bf413c8357035e32c44c083490bca2a5c02d82b10022222c299800f0c7617dc029884900a9013602d8015000e0134008405b802a007c5cb8c1f121a121c5ab8a83000e2c1c1308b5f16da2dd45208c27122600f419b8909186a30f4122890f0562093c04a87b515a20a1409d82fd04f20d5c65880110a66003c1a383f7135a0ed44c08a9706921794133853512162c6c197836500ab243c680831f08d6263414381b919de00d417786ef19ea0104682869709d900f64898949002a007c4868487172e2d5c5418007160e09845af8b6d16ea307c0078011007a013416d80a51212242c31d8533111617dc2f68b1b1a4232c44898d01013a2a0c1308b5f16ea290412780950f6a2b4460f8c27050a04ec17e827906ae0a540d78c35152e10142f28c7d05e626041a4805309060152029cc1f150619bc3388c7304be2882026c81d1212222c299891105e2202c3d388d50eb2155c302864105da116c125403d921e007c4868913000e0054008803d00e6005400880071226007c486890f007a120c6438c1f090e2e5c5ab8a83160e09845af8b6d16ea29046138c35187a348412780950f6a2b44142813b05fa09e41ab8cb11212222c2998a9714aa179413382450a6a0fdc4c0890b163617b431d85f7065e0d94114814d049231cc510880b0b36263a01ec3b5103a2424445853312220bc440588d50eb207ec302864105da092c22d864d029e2834565893e803f244c04e801e8063244446a85c08057244c1da82b109d231c46398311140a1cb41ca833f0a55007e00a80071226007c27480111212242c349890f08d60ac41da828701da2634015401f921e007c2c085e5152e005400880071212222c2998b07172e003c541890b16361a4c2f68739120200f431d859d078a17dc031817711ee23d40328b0715062a5c1128c1f049e2d5c04a82610f6a2b440088909006231cc1cf804d0bca309c61a8c3d03ba31ec179828502760bf413c8357035e32c44c0834909063484680805300be0c640ec8aa716d6037c260805b085201e40604031911614cc40587a711aa1d6401882c309e100ae01582ee80cf075c0ea406587e60f041a9808080a7004402681af1a0234842f28c1f150633bc185898b18e631ec17984bb13023444689823310c6015421e859d0685013648882f10f4e235436188fc803f244c04e890f003e244c27480ed0562005400383b5121200442358445050e0bbc2a0890b0d2600aa020c5df136601f2015c7391212222c29980530c7624042a185f703aa23b42bd84f70bb601fc3c3401f802a001c5cb8cb1001e348460f8a97160e2a0c1128c27186a30f41278b57012a09843da8ad1050a04ec17e827906ae0d1c2f28269190e0044484888b0a663404015841512162c6c34981dd028a0fdc00f402b983e309c61e834719de0c2c0268d011a42307c1a38c8719de0c2c4c5891118e6120c1cf87e3095226046888d1310c61d2c21e80df0dde253c2188a3909e9007658d890b183e30d400e401f930228e4015401b86e627fa00bc1d1076a06fc0e78071125e2834488802100ce02ba003c90f1226005410d8011001e166c00f8007020a0ac427483fb0b2e21ec4a280a1140a08c4491845d08aa242c3f280170a1e2534117872d05060bfc00d891106360bac1578a29086e09b404489ae803720743d388d50eb2155c42980d6802f1f94502890108d60ac4486808b0122160448883c500362434475821b00021dcc358872d0ebe040405e80e1002e26ba00dc3cf03aa13c41da8093084a12ac0d884dd050e00d200bc1370c5d003660f826f184e06bc4c58069002d001e489809d0036244400f859b1226005410d8011000e))) (q (ReplayFast.packedGroup 6 0x434207401f8ea2189c3e9834a8037000400c8910801f244c487801b001e0044002801f00320002012c81d11aa1e9c000880b04fa209424a875912021df43b98153027a1f1c3f48276803f1e9c4f6880b0eb2021a00ec2a109d2117c5028924802f242439388db0f4e202c145847f002e2a5200dc00f003616d4484401b80362454000800f000a27ac29b890c80370014007881d0066242a007c001121e006448840059226003c4848005002216d4016400f801e000400289150a6e243200bc0010f0611c2007c0050022242c01688db0ade05f40078001121e05dc48a84b30736240407482b8801f00b40be890b121e005c007890104a1003e48783b500020a8414380050022245401688db07e20064522801b08c6072c0d5800e8037000400d82c9009d005e1da8001054200b40be800500221ad448588db0ade18ec00b8829105609442a185270a7a07cc2db88ab10ae204c403880f148a283446081430d3a052200bc17d11b6261c1f881510f5629140ea85431026149c2db400f949606b2002c0051225001e31d887d12ea151c00e4005813a001c002890e800f2524487800f121a2db45cb85e5152e00e4690890b190e34040008a83049e16cc61a801f186a003c5b6890d172e179454b80391a4200b46438d0100022a0c12780070002003c486802d1216006429b88d5002d001e5ab8487012a0cb401d80770a6a02145ba82bf04de30a449880f3018a1bfc1ab83f7052a110c29b8cef19620064003851f18e23444689886318f610f4013401f92122c1c15285ed14aa099417280f300562b4435486ff0ac60b7c5ab8487024630a449883f7052a110c658800706ca19a458d40178eb2202c19e856f103a23543ac887b120206cc15c400f921e00fc61a8001005a00e400c8c71076a0a841438025001e061c2608a83049e2d5c04a8cb1172e179454b881d11aa34844858c871a02086c196858b1636021456880c7010603141c68477074e110c29b8cef002e1a4c0be8a4d003d005e3ac880b10f6005c521841b0412040c07f8291127e0e544c4814f07420b6416b88350252010c249403f9212242c143802d007205f401f400f921e00b401c817d12160a1c0208001005a00e41da82a1050e05f4485821b001e12cc23180c9007a00fc09582cd05aa013a007c02516ae0cb4000801918e216cc5b58b9712162a0c677800f00020a84016803902fa242c3498a4d003d003e5848a550306003a020c909007f1a4c52683b500020a8440e849f08f20bbc17d8674804f323c11d401f90fa1a4c31d83b5050e05f439c881d11aa127c0f9854d08f22234447816d12b2075449582ef0ea2196c32f866100820d2c0a583a8801f2a0c1278095065a162c568813b060606a423b802d007232c42f28a971a42321c6808b1b001e30a4142834f004e110c6888d130466218c21e843b10a2007a012c90f0d6a242c01683b5004900f604f89d68073244c4878a0500020aa42358287076a0bbc01c81170ec200d201cc00105520ed4235828705de13a41658922806b28d41608a44805f0a8c3cb402d921e244c488800b000100ae5b68b75121a0e44520802b095e20ec0bf402b96ae179454b8a83071a089200fc9a90f7e007a013c38b0a3d007e14c87e3129e0724003401d856a09c200dc9111016000416982bd0c46283452240199226002e4a4839a800f26041a48519065600e2000c90f000e007400089090b3618da003c00b041e001a005c007030e00044868007001600740c989ea8017244c0058007096a0a1c00e880b0002236c011848d076a0c843d481a1003e239405086ac8017244c6808007032a000400e890d00360fec1da88db050e242c5cb8a83049e24042da873902fa0944584826104d60e1c568802519e22c6c0d2801902ee081c0bc87c107e21eac0fd861d06ba262426782d1008e11f423c8819159a02e411f80a700150066003819500020074485890d076a009400c801a804b05f448082510afe0184188802e8037245443d875911c227ac40e891303660d1401287c313e6130c00d402590161eb4016401d803a0834003401d803a083c003401d800e064c00e401f891a122c18a81a112261ea41da872d148a224c0d1401d9226244400e8007031e0a7200ec59b1226001c00e82b3055a200a00ec91312162e5c003809d1202061c4898097000223cc48a83b512220c4446b801d103a21ec1498d21000e0654486810b0afe1ce414388f701b204fc02e812f03e2265c52681710af603e436988a709fd0076489801d1222001c48a818f051100764858911000e061c48684e905621ce40c7800105be235c0ca83fb003a0b7c43d83fb121a1ce446b843503ca024c36c890301ea009200ec02706220ed414381810e5a0e5431080d906c6207444b88930ff221843e0400f80d600365418a970bca099a000c001041e001a000c007041a000404e89128003340460f8c35172e2a0c1278b57012a02143da8ad114a204ec17e8279000e061c5b58b5f16ea2c6c0068d2112260004487818f0322206404b890b121a064c6588c8700222a5c1af85e504de0294613856307ee0d1c4c0800f0eb205f40288b09015600741b2822900723444689823310c610ec21e885100d9003e6808d211962244c643891114720a7400f8cef016d003601e8d01000e063c000890f0056) (q (ReplayFast.packedGroup 6 0x67431d89090ca6002425b80010642139c56e82230836102c4a68839121e08bc248809f01420a841da89711412073423382428007001400184e71225000e0028913001e0014004890f050e00644868913076a0ca425b83210ba60004150890b000607f446b8007001a24442b78023148a0fe41cc88130c3e0284472837b0e760b7400e80ff0015003e0b58914801b0a1c1da8329096e0c842e9831d009604e4396836f13ae0f8437e800b897e170a003c00311ae243c48983b500020a8400283210b36242c484835b0e4e002c522852d153e0e8c488881303e215bc011816e80070014004890f050e00644868913076a0ca400082a100060c8452280a10e7620e4169860280070014004891302d633bc1908011103a2a0c12781470bca2a5c042826b003225842198b6d16ae1e944868487107a0c0c583800d09de06a448589090bda067464384b71a0200044878c350b660ed42e986ff1636026436e83b70072003c4888c71004623540de8047191e110417b801304ae001c47c8b97196200b44c0866d0e961bbc002890f076a166c00082a10642242443e890b1a0232c452286f51026006c4c78679000600a2009c0050032243425b8009076a0c84143835d0b36242c0ce820109be1424054853b009a07c2001c0031531003e4e8831d07c21cb2004c005001e2454489890b00322434000890f001218ec3298909033e0952004c00500322434489800f122a0004487800900420952004c019121600244898005121a003c48a83bf002e2442007c90f00120a7c489800b00010026002891309ce00dc00c890d122600140c68009093205a2004cc35003224342438b6d1506051c2f28a97010a2d5c3d28b97148200ec29a86dd0002243c2d9824f04d6258441e86ff076e10cc18181a9000a244c00f89110b4200cc63881bd0cce32c44c08349002223540118a0b1636242c004881d1a0233bc3a586ef002623d40128223001e1d642ab87fd005a2c240518014804b2444485800900222074484859b0029004e00c890d00020014489801f1222004446a80231416242c004881d023e21ec480827d1016209406b82c50ee614bc01887770026169c2b385bf075e14240d380268027244446a80050046282c40e890b028e047c012887b101620941628013006216ac35d853b0f9a1f542ec400f8002001400c890d0542007c48885a118e232c402280111a0219bc42488410086014468a8d111a2614e419083b5087229145048813044e182c00740278a760eac2aa401f896e215400f821c80330064489401b8082010c01e82e7007e345419584648033001400c83e107be1cb200cc0050032139c0e2401992260064002816b122900664898911000a006427183d90002006c485890f005e242431d802680532424443821f03e1009e3498147121e23540be80050046166c013401b80020064154800507b212d4190890f08d60a1c1da801c8033244c002801907be0f8439640199226051c002890b121e244446a817d004600642cd801b0d2618ec013401b8b3624240a387390fca244446a80050046282c2738001121e0a840be828706420ed4027801b148a15040f8881300b2186c3e783d3134609b40668449011e18fc01582ef0d4204b200cc0050326139c000890f0542051c48587391222235401184b5050e166c19083b50ba6123c1ae80eb00ea011c52283991026012400e847908ce11d410b80290c7600640294029800a12d4487828706420ed41ae80750ba6139c2cd80010542051c4858739122223540118a45003a013c23c807b0a8209b416785db0696177c1be87ff00521424329815480a704840f84047808e2442028c03d007e0b9a026c0010542263c1da804c809f0a841da80b9072a0ba4160808e803724440878111076a006c026c80d072901261f38910808f1d5c3ff834a808b11d411782588087346c092404199ee341201fcd210b9900f6690867e807311ec2214033851e1b2a016c669121d00ae01e8912804306645254009902e002200ec42102c9006e29889108033242c31d87390f15003e41a80fd0b31001600780370009003e487801b121a000400789151226007400c800f0b6a004200ec5371211006600080191221003e2cd8507000a00b43d388d51216003c484863b003a282c405803100420e243ec87cf087d007600c8000801f006c489890d000214dc5cb801b1506093c54b85e5010a0b9456880f300662c24132890b14aa00ac0d4802d001e32c448988f711ea05dc000803906fe30a400e828506ae00fc00c8000807f31c41a78c711a4233bc46a80050f4e16846808001101620940188a8f0fce1f94398816707e612e201cc02d000a1e9c3fa880b032e27ca019c01b122624340008537005a001400789c311ee23d400a8019000100563d388d5141621f44058759104e14cc4128031002a004c19e8a4d04721fac3928272805b000400c8910803f027c489401b800a006c00f89eb0021007e2cd8913013a001400d8001005a242c484800f11aa23ac3d387c312261b0c3628033003a1ce44e182a1007223543d3885f003e033201cc03902da14fa01cca0b07ae1e1420787cf02aa0d2c0ab88590ea209040ea403380320002016c59b1226027448580050c76006c46a88eb0f4e1f0c36286c3004f1ce43f2800112260a8400582f91416) (ReplayFast.packedGroup 1 0x404d89128003244c001800500322434000890f08d60aa41ec8321050e0ed430b803505dd000e4898019121a001448580030c9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400600000000000a000000000000080008000000820400008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400600000000000a000000000000080008000000820400008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400600000000000a000000000000080008000000820400008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 46, 53, 59, 87, 103, 157, 159, 205, 206, 218, 230, 235, 243] 0x808400400600000000000a000000000000080008000000820400008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
