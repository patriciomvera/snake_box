import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xbe57523a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x114e22442)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xec5d1254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x15369f28e)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x124898)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1005f925e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x18c711620)) (leaf 0xe21b42884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x121812)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12363f272)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf5de43c6)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14f8ee)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdfdb836e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b66f280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x10ae0e264)) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744c895) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0xc4581300)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11be3026e)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xf15db256)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14b866)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xdb5af35c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x133e6027c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x106605262)) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a224447889) (leaf 0x2023fc608bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd259d338)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12964b276)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfadee3da)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x17def42a6)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x144858)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10f617268)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x13225c4a889) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 12 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 21 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11e88c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11862926c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xeedd63aa)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x157ea8290)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd95ab248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x130e5a27a)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x103e00260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x2bb)) (leaf 0x15229444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126645274)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xf85e925a)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x14621c41803) (leaf 0x176ee62a2)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xe25bd24e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x141e7c284)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ce12422)) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b893) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 65 [67, 81, 1] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x120810)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11f637270)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xf3de03be)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x14d86a)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xdd5b3364)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x136e6627e)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd4da2246)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12be50278)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfcdf23e2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15224444885) (leaf 0x184f022aa)) (leaf 0xe21a418829)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe8dca252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14ce9228a)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x112e1e26a)) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 31 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc057923a)) (leaf 0x11519b)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11662526c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xeddd4254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1546a1540)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xd85a9248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x101dfc260)) (leaf 0x3a03c0688ce19832048050)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2b3)) (leaf 0x1f23643c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xcdd94242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x124e42274)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf75e725a)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1508f0)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe0dba372)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13ee764ea)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x10be10266)) (leaf 0x1c236464859)) (.fork (leaf 0x13a25442815) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 3 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 1 (by decide))⟩,(cycle h [44, 60, 108, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 40 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xc6d8630a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11de34270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x14c868)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x134e6227c)) (leaf 0x2023e474879))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x107607262)) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625449883) (leaf 0x2023f47c8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x123896)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12a64d276)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfbdf03de)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x1816fb2a8)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe75c7250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x149e8c288)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x11161b268)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225444819) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc357f2fc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x119e2c26e)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf05d9256)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14a864)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12581a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e84c)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x105603262)) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1622b4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd159b244)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x128649276)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf95eb3d4)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x17a6ed2a4)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe45c124e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x1438d6)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10de14426)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ae2644b817) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 20 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xca58d240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf4de23c2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14e86c)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdedb624c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x140850)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x109e0c264)) (leaf 0x1b235c64899)) (.fork (leaf 0x13a2644a893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd5da4246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12ce524a2)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xfe5f525e)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x15226448889) (leaf 0x188f0a2ac)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xeadce252)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x15069928c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x113e2043e)) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x1b62744d88b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 35 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 28 4 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xbf57723a)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x115623444)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x153ea053e)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd7da8248)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1308b0)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x111189) (leaf 0x158900)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xccd92242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13a8c4)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12d8aa)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1706d929e)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xe05b9370)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13be704de)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x133836)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744a885) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(bitC h 3 1 2 (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xc5d84306)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1388c0)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x161ebc296)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xdbdb035e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13466127c)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a625c4a893) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd2d9e33a)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x129e4c276)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfb5ef3dc)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x154878)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x148e8a288)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x110619268)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x13225c44819) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xc257d23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13783e)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12b8a6)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x15aeae55a)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd9dac248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13165b27a)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1318b2)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x2bf)) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xd0599244)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13b846)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xf8dea25a)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x152874)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xe35bf24e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10d613424)) (leaf 0x1b23244c859)) (.fork (leaf 0x16e2644b887) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc958b240)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xb215429815) (leaf 0x139842)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xf45e13c0)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x168eca29a)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x12689c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x10960b264)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd55a3246)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x10915d) (leaf 0x12c6514a0)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12f8ae)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x15687c)) (leaf 0x16e2cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xe9dcc252)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1468dc)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11361f43c)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13a26c4981b) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 27, 89, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xc157b2f4)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x11762726c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xee5d5254)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x10c177) (leaf 0x156ea6290)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd8daa248)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13065927a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x102dfe260)) (leaf 0x1121d1)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x2b7)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xced96242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125643274)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xf7de825a)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x173ee02a0)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12789e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x142854)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x10c611420)) (leaf 0x1f23846c859)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc7d8830e)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e635270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf35df258)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1656c3298)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xdcdb2362)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13f84e)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1328b4)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4b893) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd45a1246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13c848)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15226444887) (leaf 0x15587a)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x129822)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1458da)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13583a)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xbb56f2dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 19 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0xc3d802fe)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11ae2e26e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x15e6b5294)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdadae24a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13365f27c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x105e04262)) (leaf 0x1b235469895)) (.fork (leaf 0x13e2444780f) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd1d9c336)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x128e4a276)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xfa5ed25c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x153876)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1288a0)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x145e84286)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e25c49817) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 12 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 21 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12263d272)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf55e33c4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x16ced229c)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdf5b724c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x10a60d264)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd65a5246)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xff5f725e)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1578fe)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12a824)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x114621440)) (leaf 0x116a2b)) (.fork (leaf 0x1762744d81b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 28 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbed7623a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11562326a)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x153ea028e)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd75a7248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13d84a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x130830)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x158880)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x121892)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a844)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12d82a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x16fed829e)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe05b924c)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13be70280)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x10ae0e41a)) (leaf 0x1b235464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc4d82302)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11c63126e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xf15db3b4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14b8e6)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdbdb024a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x133e604be)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x106605408)) (leaf 0x1ea35469895)) (.fork (leaf 0x1a22c44888f) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd2d9e244)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12964b494)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfb5ef25c)) (leaf 0x19231c44849)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe5dc4386)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1448d8)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10fe18268)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c4a819) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 24 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 34 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc1d7c23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x118e2a26c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x12b826)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x157ea854e)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xd95ab354)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x130e5a4b2)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x131832)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x2bd)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x122894)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf216424819) (leaf 0x126e46274)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf85e93d0)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x1776e72a2)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x14267d284)) (leaf 0x2023f47d8ed))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d613266)) (leaf 0x1f236464859)) (.fork (leaf 0x16e27c4c897) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 11 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x120890)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11fe38270)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xf45e1258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14d8ea)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12681c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13766727e)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x108e0a412)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd4da2342)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12c651278)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1857032aa)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe95cb252)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14d69328a)) (leaf 0x1fe37c5f87f))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11361f26a)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1762744d893) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc0d7a2f2)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x116e2626c)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xeddd43a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x108177) (leaf 0x148860)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd85a9350)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12fe584ae)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1025fd260)) (leaf 0x1101d1)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x2b5)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xce595242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124e42482)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xf75e73cc)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1736df2a0)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12781e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13f6774ec)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x10c611266)) (leaf 0x1f23846c899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 20 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 40 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xc758730c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11de34466)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12c828)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xdcdb224a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x134e624c2)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10760740c)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd3da0246)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a64d498)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfc5f125c)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x15222443885) (leaf 0x181efc2a8)) (leaf 0x820f41081d)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x14585a)) (leaf 0x1fe3dc6f87f))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x111e1c268)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644a819) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0xc3d8023c)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11a62d26e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf05d93b0)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14a8e4)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12589a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105603404)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd1d9c244)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x128649490)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x12e82c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x17aeee2a4)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x128820)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x145683286)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e615266)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e25c49887) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xcad8e240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x121e3c272)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf55e3258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x16c6d129c)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdedb636a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1408d0)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x109e0c416)) (leaf 0x1f23646b899)) (.fork (leaf 0x13a25449885) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd5da4346)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xfedf625e)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x15787e)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xeb5cf252)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11462126a)) (leaf 0x1151df)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 53 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xbfd7823a)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1368bc)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1546a128e)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd7da834e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1015fb260)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x113189) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xcd593242)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x124641274)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf6de625a)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1706d95b0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xe0dba24c)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13e6754e8)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x1338b6)) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744a885) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 20 2 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 13 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc6585308)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x11d633270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1626bd296)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1346614c0)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x106e0640a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0x2023fc708df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x123816)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x129e4c496)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfbdf025c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1548f8)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14968b288)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x110e1a268)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b22644a889) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1378be)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xefdd8256)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x15b6af55c)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd9dac356)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b4b4)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x104e02262)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x63e)) (leaf 0x1d232454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xd0d9a244)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13b8c6)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf8dea3d2)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1528f4)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe3dc024e)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x143856)) (leaf 0x2023f47a8ed))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10de14266)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 11 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 36 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(finish h)⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 20 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc9d8c240)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120e3a272)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xf4de2258)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1696cb29a)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xde5b524c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10960b414)) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd55a3344)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12ce52278)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfddf425e)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x1887092ac)) (leaf 0x820fc1e83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xea5cd252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10a175) (leaf 0x14fe9828c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x113e2026a)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 35 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11e80c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xba14426845) (leaf 0x117e2826c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xee5d53a8)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1576a7290)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd8daa352)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1306594b0)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1035ff260)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x2b9)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xcf597242)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xb215424819) (leaf 0x125e44274)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xf7de83ce)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x14621441803) (leaf 0x151872)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe1dbc24e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1428d4)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10ce12266)) (leaf 0x1c23644c859)) (.fork (leaf 0x10e195) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xc8589310)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11ee36270)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf3de0258)) (leaf 0x1121bf)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x165ec4298)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xdd5b324a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x13f8ce)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x108609264)) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd45a1340)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13c8c8)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1558fa)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1298a2)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14c69128a)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1358ba)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc458123c)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b62f26e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xf0dda3b2)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x15eeb6294)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xdb5af24a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13365f4bc)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x105e04406)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1622444788d) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd259d244)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x128e4a492)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xfadee25c)) (leaf 0x1a232463849)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1538f6)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe55c3250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x146685286)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x134838)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 9 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xcbd90240)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x122e3e272)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf5de4258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x14f86e)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdfdb824c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x10a60d418)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2644a885) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd65a5348)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xffdf825e)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12a8a4)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x114e2226a)) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x348603c871b079201fc38c4d1f90ee22344478d0710e134266848ba5109134266848cd9107134266828d091051341668e8d05102d347640788111a37346c1cd871a9a37017c1cb87189a27346468988fa9a3323b467188ee9a27344c46e88ea9a27345468988d89a2b232c66d88cc9a27344c6868d11118e232445988b51a2a216c43d8ba31156345e44c876911352e8e5d188909a2b22d445988510ec6214a688cd0d1a222182686cd0d174a212a686cd0d19b220ea686cd091a1a20aa689cd051a2534266828d09103134166828d03100934166828d0f1a021fbc3f887e50fce1f5c3e187bd0e8a1efa689cd131a1234346888ba519b222c45d18891115e226c44c8819105620ec425886110f6216c42e885110a6212441c8829102e203c40880d708161c6a5d1cd111a0a340c6848d0d19b22e946838ba31a16217c3f78879100a224c40c88751056216c41d884a9a2334445d2884c9a23344466c883c9a233434688882c9a1b3424686881c9a13342468188069a13341468487f49a0b343c68287d89a1f1f4466a87d29a17342c4404d139a262e9466c8d111a1a340c6848895112e220468388791746217c426883d105a207440387f31a171f943a787e697472204428876110a5341e44088670eca21a2689cd131a1a34445d28cd91a06341443e887f10ce21a46838807103a20b441e884d10be2184428884b107620ac40c880517461f643f780a30fc92e8e3e88ba30fa5341e6848d050fe61fd43f387d918561f4a689cd13174a33646888d0d1a0634246828d0110c62194428884d107a20b440d881d101e201c3f987f50fca1f6c00f87bd0f8534366818d0d1011340e3fe8cd70ffd344e5d28d13109d2e964208ce11085344e66c8d13107d33664188cd91065344e6888d13105d34466888d0d103e208440788090ffa2e943ff4d139a2634444114d139a26340c4064d139a26341c3fd4d139a26342c3f14d139a26343c3e74d13972a2e4c3dd4d119a0634344054d039a0e340c3fc4d079a16341c3f04d0b9a1e342c3e64d0f97262e443dc4d0d9a0634243fb4d039a0e340c3ef4d079a16341c3e54d0b97222e3c3db4d099a0634143ee4d039a0e340c3e44d07971e2e343da4d059a0634043e34d03971a2e2c3d94d0197162e243d84cfd99fa2d4a67fcb5119fb1cb45a74cf199e2290267dccf1147d33e66788a3c99ef33c451d4cf599e228e2679ca3719e31c8c51a4cef80121e3c0054ced80121e340054ceb80121e2c0054ce9800a1e1c0034ce7800a1e140034ce5800a1e0c0034ce380121db40054ce1800a1d7c0034cdf80021d6c0014cdd80021d640014cdb80021d5c0014cd980021d540014cd780021d440014cd580021d2c0014cd38e5e1c9439f4cd18e5a1c8c39e4ccf8e4a1cbc39d4ccd8e461cb439c4ccb8c96002a664c6490015331e323800a998b19140054cc38c5e002a660c62d001532fe315800a997b18a40054cbb8c4e002a65cc625001532de311800a996b18840054cb38c3e002a658c61d001532be30d800a995b18640054cab8016185c0044ca9801618540044ca78016184c0044ca5801618440044ca38016183c0044ca1801618340044c9f8bb6001a64ec5d9000d326e2eb8006993316bc0034c978b5a001a64ac5ab000d324e2d480069923169c0034c8f8b46001a646c5a1000d322e2cf8006991316740034c878b36001a642c0070b320012641c0070b2e0012640c0070b2a001263fc0070b26001263ec0070b22001263dc0070b1e001263cc57d000531de2bd800298eb15e40014c738aee000a638c575000531be252800298db128c0014c6b8942000a634c49f0005319e218800a98cb10bc0054c63885a002a630c42b0015317e214800a98bb109c0054c5b884a002a62cc4210005315e20f800298ab10740014c538836000a628c3b7000d313e1da8006989b0ecc0034c4b8762001a624c3af000d311e1d68006988b0eac0034c438752001a620c3a7000d30fe1d28006987b0e8c0014c3b8742000a61cc39f000530de001839d000130d61c7800298670e340014c318716000a617c389000530b61b3800298570d940014c2986c6000a613c2bb0011309615c800898470adc0044c21856a002260fc2b30011307614c800898370a5c0044c19852a002260bc29300113056148800898270a340044c1185160022607c2890011303600482870015302e00482850015302600482830015301e0048281001530161368004980709ac0024c0184d200125ffc26700092ff6132800497f7098c0024bf984c200125fbc25f00092fd612e800497e7096c0024bf1848a00125f7c24300092fb6120800497d708fc0024be9847a00125f3c23b00092f9611b800497c708d40024be1846600125efc23100092f76002822f000d2f6e002822d000d2f66002822b000d2f5e0028229000d2f5610d800097a708640004bd1826200025e7c12f00012f3607d8008979703e40044bc981ee00225e3c0f500112f160798008978703c40044bc181de00225dfc0ed00112ef607280009777038c0004bb980de00125dbc06d00092ed60358004976701a40024bb180ce00125d7c06500092eb60318004975701840024ba980a600025d3c05100012e960278000974700dc0004ba1806a00025cfc03300012e760188000973700bc0004b99805a) (q (ReplayFast.packedGroup 6 0xa7c1724eed9bf6365a775c4ab1d393ba6521853f14893b9e52a8a570ab6154439b4ee58022003439a4ee38122025439a4ee18872119a76fc4e50e393b766748cce9db72d7417f8b5e9db32df45bf4ed785fa0c9276acb5d1b4a2d7a769c1a10e3d3b4666a87369d8b3b143994c1585ce30541714ecf810e08e2766c91308a62452765c44f0e6d3b2615582af0e6219043934ec786ae1c62762c67f1d7d3b0e3998e6f1d7d3b066818d1c9d7f1bf43994ebd948615145224ebb8e3e051406181a29d731c6c72880db010a3a6a75bc3d107ae333a75ac6ff0e653ace39986f90f3a1bfa758c6f90e653abe04187189d1b10046674e919d223a32756c43b06ea119a755c2e705c6308460a8cd09d530bc436c4ea78b061802752c72904261d1c10b4ea38a1e144c38f813b0e3939de73b809901713a86395857f0bde181274fc07302cd3a761be863f08cd368e1538da30e4d3a6e06180c919993a6639885cb1b4a1aca74bc1150222334273bce65016e1d7473b4e9585fa0c82749c13b02d13a460dc85110e3d3a3e0db81bb0e423a3628a871c9d17023403880be9d1316e42e18cce9d0f17542e883209d0b033c6f88ccc99231cac3028c910c013a0e38c835f0f260d62737ce6f0d1a1c72740c12102460a3a73fc2110e5139f608d8cd09cf7106438d4e7984a2333273bc07d199939d635f832d0e6539ce73782fd1ce31ad43984e6f9b4a0c143984e6d81be1c6a72ecbdf1cb939ae38c8bab176a01146a24e6997563332733c6ad0e61399605c87430179398e0c1871c9cc30c843984e5f833e1c7a72ec72903ce084272dc7330e1219fc28986fc9cb3077c1084e578e6606c417e8d929cab16f42d98cce9ca71c6c20b87950829394606c871a994332a465082d51c8a1cca727cdc3016d39360d881a903661ccc38f86bd0df9392e39986bd0a1e1c1437e4e498e4204cc0eb4e4783e61c9a722c65d0cc2334a721c71f0e360fdc20a8c310a0139061f783f70e6d38fe0d681d69c7b1c6c6fb8ccf07e6105a6d9c4451b6538ee62a85e70e6d38e61c883930e6d38de2c1858705c538d639586010f4e1822719c1ad03a938c611082e29b6f04d46db4e2f9bf60ba2716c0ff020e37ea715c5d31c53095c3934e2785ce37ac09c84669c4b060438e4e23889612a42374e218c7218d42318cd31992127270fcdfb05d5387638c8747004e1c62708ce1115b5383e7078b249c37384456e4e199c222b7a70bce0f164d385638d8e1387f61052708cad719ce2b62707cb2119da2c8a706c71d036206026e4c4811b91381638e81b11c09375e6eb8aee9c17375c5784e099bae2bca703cb3f05aa2d02702c2fd0301380e398870f0d5a3806336866f02c537fe38d8411082a323c6208cce9bfb33ac1474dfb85960b146684df98a0a1c7a6fbc3bd0796333a6fac1870e3937ce24e8cc91b91374639983411ba20b2c6684df187fa034c38f4def882a1c6a6f3c63f0c86379c3934ded8a661c826f5c2eb0ee20b9a6f4c7210e2e14ca6f3c2211bcb07dc3934de3893a332432a8cd29bc31c9c0fa877b03f1377e1278249199937763998be717d60d126edc45302321c726ecc13b02d5375e5758ce915d937561b98dd3886e11c26e8c34118420d126e7c6b30e6137362f68cce9b971bec3994dc988f2334a6e3c7330dee326c37e4dc5983a33426e1c04506ee1c626d8c5b50e661c042df8db09b8319641618728983f307c61282e89b7f0ba43c082e49b7b03a40e84dbb993230fc6674db99932333a6dbc139087211ba6dac5e1199d36ce2288cd29b63333c2f086bb0df536be31a863919a5351e0d481b91a8d36b623d848519a536ae0e9877703a136a639585e10c0d369e2c3872a9b4b1a24340871d060e1cca6d1c2a905560df42334da180f602da6cfc6030e55367621e843519a5366e38f86c3080614126ccc5cd0b96171405b804b0e4d365e1a387329b2b33b46684d93868a1cca6c8c5330e41363e29987209b1b1c8409a81d69b172e1c5cb4cdf99be2ada6c4ccdf1569361e66f8ab29b0b337c5584d279a4e26026c1cd2712fd3606693897c9aff349c4bd4d7d9a4e25e26bdcd2712ed344e68989109a33346447c4d799a3223da6bbcd1911e935d668c88f29ae734644784d159a2a235a6b8cd1511a935be68a88d29adb34544684d6b9a2a233a688cd11118935a668888c29a1b34344544d679a1a229a684cd0910e5359668488709a47348c42b4d639a4621525d2cba5108d35865d2884499b3336441b4d5f99b220d2682cd05104d347668e88149abb34744094d039a06200a6adcd031001343e68787d69ab3343c3ea4d019a021f126abcd010f8535565c487ae9aa71cbc3644d518e5e1a426a7c72f0ced353639285489a971cbc2634d498e5a0c226a3c5390e41351601587189a87061438e4d418352061269fc443089a334a69ec72d0e6219bc17a4d3b8e42069c0ea4d39813201dc12580bc9a6f1c7c1fd86c30a0134d639287190e5207b42a34d338892115c6694d318bda16c2697c1df03e534b6336866f02cd34ae16482cf19a134a603b816699bf2ab466f8aae9a4f25cc66e89749747264c0a389949a2334344568d111745349604d809d0e3a33341ef8d1f99ca333a686cd091a1a347a688cd0d1a2221ea684cd231a122162686cd091a1a2172691c85110a6) (ReplayFast.packedGroup 6 0x35f26afcd5f1e05385e4b08d5f9abe251a77dc94b1abf357c4964f4d9262357e6af89169df3246c6afcd5f120135d66af89049af3239c6bc4d7791ca35da7a5cf4b1ae935ce4708d749abf357c6b94f4b9abe238a6b8c8c11ae135b645f8d709adf22f46b74ef39de635b26b5c8b91ad9357e6af8d6a9de722ec6afcd5f1139342e6af88a09a1334246854d659aca342a6afcd5f11053d0e4438d5f9abe21aa760cd5f10dd343e6878ec09f073e0c7604d8b9706362a76acb851b1535663d58d589e831eb46ac4cfd99fa3d0267fccff1da933f667e8f4299ff33fc7794f4f9e9e3d2a77ecefd1df13d3e7a78f4c9dfb3bf477d4f4f9e9e385a77ecefd1c1d3d3e58b8f4e9dfb2c5477e4f559eaa3d427abcf571ea53bfe77f8f6c9eab3d547044f579eae382a77fceff1bad3d567aa8ae89eaf3d5c5734eff9dfe2b927aacf551c313d5e7ab8e1a9dff3bfc7084f5595963d527abcac91ead3bfe5638efe99e7289c6794f5d9eba3d1a7afcf5f1eb13d867b08f5a9eeb3dd47b84f779eee3c027b7cf6f13e23dca7bcc9c91ef1349e6938f489b07360c7b44d819b023daa6bfcd7f1efd35f66be8f809e073c0c4ae8d7a9ae7237c6b94d6b916e35aa682cd051a45357e6af8d629a0b34145d24d5f9abe3582682cd0519b1357e6af88251aba1fa46ad4d599ab235543e04e759cea3bda80ccf290e4d3a065c08b831b153c7e78f871a9ba7012c6e94e2188c238827c9c37d1f253b3e6728ece99d733ac7404d459a420f32698cce71a61387670e8d44a02f335401c501599ae0152809ccef057940460d1871ea01f067438f500d86821cca805c5090e3d402629b872099bb337425350078a761c82802c5350e41336e66d8422a007140438f50018a061c7a7ffc2150e513ff618f87309ff71bd43994ff9882e1c6a7fbc0250e313fd6270871c9fe71abc3984ff18a0e1c7a7f7c4df0e393fb6274871c9fd7139c38e4fe989c61c727f3c4130e353f96304872a9fc718143954fe18c161caa7efc6070e5535266d28d489fbb33a42ee4fdb99c610ca692c08f1a493f6667686309faf339c2d84fd58ae21c9a7e9ccd506d13f461a187329f9f066c38f4fcd86921cca7e5c5730e4d35466d28d509f93074c3904fc783ae1c827e2c3250e613f0e35887309f8307443904fbf83aa1c827dec4150e353eee208871a9f730d7c38c4fb786ba1c627dac0dd0e353ece10987289f63339411c4faf8c021caa7d6c0290e313eae01187189f5315bc3934f858ada1c9a665cccb1f093e9e20b871a9f4b050425f871c9f471c7c62e8c5f0a0d3e862388dd506ee02da7cfc6010e55303e6078cd09f3b08843934f9b80e602f27ccc07b1f2f010c05b4f958c7618dc6694f939b860dd474587189f23023404c8ccc9f1f33942d24f8d8e4e094c697c221008634ba7c5c1a903622fee38f86bd0e652fce5f98bfb1d493e26398873305fa365c16c83249f0f1cc417e8f2a9f0b32f478c4edb9b6611ba6d2cda51db5343e68787ec9f07343c3f54f039e06261a7c0cf0313113dfe781898a9efb277c4f14f7b93be27927bcc9df13c13dde5038a0a9eeb281c5064f73940e2822780cf0114353dc67808a1c9edf3c0450c4eff9dfe2b427b6caf515ed3bf677e8b1c9df73bec5964ef99df22cd2779cef316b13b5676a8b609deb3bd45b84f6b9e0626327b4cf03131d3d9e4ef89e69ecb277c4f44f6393be27aa7b0ca07141d3d7e5038a109ebb281c5094f5b9e02287a7accf0114413d5e77f8ad29eab3bfc56a4f5395ea2be27a8caf515f53d3e77e8b1e9e9b3bec5974f4b9df22cda7a4cf0313213d1e7808a229e8b3bd45b94d199a3224327a1cef316b53d0676a8b629e7f34644874d139a2624a279ec4b3096a0b8a79dc48708fa334a79cc0fd020a334279bcbf117d602f26d2c2ff1b4a1cc26e9c043009a374c38c4f3597e609e46664f339d36067a798cf290f4a3b247464f2f8e561e8c72a8f138e561c0c7894f2d810a059a795c3230e613ca62e4872a9a5334a403b81710179316e2348c5b08cd3a3618f87309b3737e46cd8e8c9e4f0de41b687369e4b19fc3994f23997a334a790c081199935066a0871c9e3f1cac3028411082a32746fb4f1d8c7a190c1714f1b88ce11c431a8f1998ba334a78bcdb308e13c561fd8df89e2717843024f11988a37e2787c0e900ee02da786c51d0a0d39be19987331cde344437d4f0b97623332784c3f307f6333a783c4b709a53c1628e871c9ad30d6c38c4d11836614ac38e4d578e3a334c6d984c109cd340621f843902c53476394826f1d4a340e0fd82010e692f4e5e987349a2b04ec0a3871d0cfe36cc2734d0b9a162222689cd131a33346468a88dd11d1342e6858d071aca222a685cd0b1a1e1fac6818d1d1a0a33645d28d231a0e21b2687cd0f1a0235543d687ab1aae1ef43a087be9a2b34546888d67113622646b488b30ed222d2781c9850962260a780cf010e3e3c0c3908a17035e2852780cf010e66285c2928a149e07285c7488a149e03285c7478a149dff2b346728ace9dfb2c646758b1a9df72cac7648b289df32cc46778b329deb2db45b78ef51def1b1438f4ef596de39d45b64ef396aa3bcc39882f116ad3bce5aa866f16ad3b565ae8b5f1daa3b6e73787329dab3b5476d87309de304ec0b34ead8c7e3ab2777ccd11bf6))) (q (ReplayFast.packedGroup 6 0x370c6d050d39f1642cc85c8d2ca1a31ccc6888f8b035242cc38f866b21963f9c85c8d211a59432e39983f321963c22867d0cb199d36e664e8db8a19b1cac1de83cb217a37da865cdb50cfa372a864cdc30fcd431e6668f91218b04fc73150c38d7a1b62860c5b50b7e3c2285fc72b07ea0ffc7428ce5199e42f62da906ca177050409d9002a173050409d8df8a16f02540488d031f2142d638d8ccf1e120eec73d50b39f161b62858c733215f06b438f50ad8e56171475350ab859a0b1c66850a9817a1d3405f50a78132092405e50a58e561cc42da8ff3192e3f7a851c6db1fbd428667c8a4ea13f06a438f509d9e121c7c667813b07ea397a84dc3ff07ea333a662ccc51d894266237879108d1425e6be899ca12b3fd46258feaa1270fc41fc8736a1230dac39b508f94860784522508d8e3a1b6466386bb1b66334c667908b8e3a13047f48c3f188e3fe2844c6351aad421e36c86c3199e30fc1ee8c471ff203a403b80bca10b3c2438f8147189e397c1ff8ccea0ff311483f508380f61c62840cc9d199d3b2e2258ecaa0ff30fc76f507d9d92341478e507b9ee62c3c55f8d7aa0f3333c25e8feca0ef143c751871f0372350a72dcdfb1a56396a5ddc1dd1bf935066a08e63173e2eec39a5075891e123466950738e6237cc31c9071995e399a7d8c1db1f6141be38d8395077e3eea836c72b1b6a3f7a5f4cde517d2391a684cd6d1a1222ca835c9451e76250a834c7270442391a833c0b102c541965a08d2b167d34266b68d09116a40ec06a8898a0c7245408b89129b6b17a46da4e7d9bb639f2722cce31c8941860558e62a0bf1cc431a8ff3198211ba82ec89b0196226282dca5703e2295282ccc8f199e310c6228fda9cb339643944db9988e36e282bc67f1dbd41566d28feaa0a73adc3438edea09337cc38f5051a0a21cc270bc29b054233427b6cb411c8a2cfa6b0ccd3097211e47f84f4b9cce32cc6e74d0f9aea343c6b78d77120e3d2c6b989331ee235f46b08d791212248449c8d191ae2249c49d8d2712aa3d446aa8f6d12a2383c4d389a31c2e26f44dc89b51eb63d947b38f7b19e23d647a38f771dee33ec67c8cf714a2293c5268a6514c2297453d8a7714e63da45498a8f2091414633d86331fe5413e5ce8734a09b155c2a78736a097299c531901d14f629dc5488a8d20933d24823cf731582411655f901f1af62c3c7bf504398363342820c0470e3140fe1818f2aa07b09542e687309a0b38dc810c2270e4d3bce5388a8a9df329c45434efb94922962679ca4914bd38467088cf29edf3dbc6794f7b93623dea7bcc9b11ef13c0e78189989c2f385c4cf4f4d9e9a2522704c92f12913dc6497894e9abf240c48c4d739206247a6b5cd6b1ae533d667a8d5f1ee238467088e0b9c1638247b6cf6d1c2f385c77d8f4d9e9a35d66ba8ef89e3f324478f4d759aea3d2e7a58d0b1de5343e68790209f073e0c6824d659f063592684cf831a1135b67c18d6ca0773e0c8104cf59f0633d26afcf831abd3dc67c18f709c233e0c7084e0b9f06382a704cf831c113db67c18f6c9c2f3e0c70b4efb9f063bea7a6cf831e993be67c18ef89aeb3e0c6ba4f4b9f063d2a779cf831de53b067c18ec09e873e0c7a14d0b9f06342a81cc5fd0bf540de2fe854ca06b17f420450338cc60e1a818c6950d2540be34a854aa05b1a541c2502b8d9e1b32814c6cf080d409e0de830ca04b09fc13a502385ae047a686c6cb099134266848d0c9adb34246b650219a12228a6b2cd6520413b06760889e9e873d0c44f4d059a0a227a810cd051149342e6828d0a9e8b3d145bc4cfd968e33f2691cb4519f93d3e7a78b3c9eff3dfc59e4f559eaa348a7b5cf6b1a45407e7aa8b0699bf2a5c66f4f69952e3da280eca951ed1406e5358a7e9def29a453f4f5d94d62a02678ccf114a53d8e7b18f5c9eb73d8c7ad4e1b9c363d6a6aac9ab1381356e4d489c09abb26ac4e14cd99352270a693c9591a4d3d4e4ac8f529a27344c4a04d719a2624fa686cd0d1ae1359e6b38d709adb34346b64d619ace35b2760cec11109341668288849e8734147a14ba596f62dfa6acc7bd1ab1358e3df8d589e831ef47a04f818f7e3d0277ecefd16753d5e7ab8f809a473d5c5844d7b9eae2c0a77fceff16013e0677f8b049a0b34144364d099a0a3422760cd051d813d165b58f449deb2da477a4cfd969a33f267fcb4b19fd3d3e5898f4e9eff2c447a74f55958a3d527b5cac31ea9337e5558cde9ed32aa466f4d89954e36227a4caa51b11361e5518d869ee72a846c34d85953e3612780ca9d1b0933d667a8a5a9abf357c5254cf59abe291a678ca3319e133ee5188cfa99f328bc67c4cf7945a33da7b8cf7119e933ce5148cf49abf357c6794f719abe28aa7aeca051eb93d6e5018f5c9ebf28047af4f5993fe3d7a7b0c9fd1ec13d1e4fd8f609eeb27e47ba4f7793ee3dd2708ce111eed3dbe4f98f769abf357c7b74e119abe27d27b1c9dd1ec5386e4ed8f629ecb27647b24e1993ae3d927b3c9d51ecd375e4e98f669ef727447bd4f7d939e3dea705ce0b1ef93de64e58f7c9abf357c7bc4e0b939a357e6af89ae9c1326cc6afcd5f132d3db66af899a9a4f25bc6934f5392e2349a6c1c96d1b053d464b58d829b0325a46c04e0f92ce36026bfc9651afd35f64b18d7e9c2f385c6be4f0392be) (q (ReplayFast.packedGroup 6 0x338c25d8dd3093a0bac8058d1b072a37ec206871921fa078c0848faa9b7b1c8438d8dbd02721c6c03b80e90e62195c394826f0ea639b4329864f1b6643cc31f86350e4e43b48548dd3175e441a850cf472141409681282f6a1a71c642f490d51d060d348848db49b371c6c32b872904de1d4c1388e6d031a2edc38f8ccd1f4a339c6cd4d5799ee2932873d0e70e421ccc68887311aae19a433586d521a61c7433f8cc51b66372c7fa8feb189636d439550d38e42434c3954e9f827e3a7a869c1a90e3e1ccc68890cb21a5355e39087331a221cc4859871d0cfe373c73886390c6a33146ab8db10e55331639986b9198934a635e86b91a2a1c7a857c401080642ba873c72b0e3601dc39087331a221cc4327865321ce34b468a8d290e3e3e9466550e78e66344439890e70e3a19fc6e78db1211239c2628cd3319de39f2864d0c90fc9411e6798a7915263d2477d8a75151e411a886d10d2232314288dc721026a3f1a88cc721026a3f1a85ec72b21aa0f1c85e510d8ca2443288bce8507ea42be6738ccea2270eec836510d8e624434335872118a2444c074871b21fa380407e8103020a1c641ca8e531f760eec8578733035a37ec38f8f091922445632b865b0e5208946f550af8e5619ac688906d0d3643048578db0a2271c8462881351f8144461ef8ccea21f1a14738510d8ca21c8462886570cb61ca47cfc72b026a1cc488587270b8a3e7c71b8ec91ccd442e1568e30a21315047c751079bbe02da882c05900b61cd283cc7210e5642cc38e87311b663f0407490e30e663a3c0d690790e3d440e57e85f515fd31463288c50a0e710ec8418d00a1ff3cec38f813b1da541466ce846e98a31cc4628866f20a2423487e8e011a5a340487f90731f8e12c432b87291f631c745e1866b0cd2193c32d8db308de3b2435186990c6a3ebc7ef90ed044a130c1758fe91bf636e40848e530e3141ce398871d0e6619fc39590fd0cd619a4327865720e636cc394851d0e3e051c0a28fe91f623fcc845d06d0c6a422c8764fb18cde38ac35185b50b8a11bc23587270932370c7d88dff017633a404e8ccca1ff1cc46289051211a43f46968e01178619bc680813b028244047e384b10e36195c394873102761c7c0a0872b0cd619a432d86d517d23c248608c911fbe417c11290fea2031c7c38d872b218a1af48608be997d23ef287fc7290e6604ec38f8dc91be642ec68d83951e1239fc38c85ed03d237ec7e850fd8e36348403d8fbb21f70e5438c50c58e361cac7ef866b1b5241b42f48dff213a3fe46908c451a5a04ec38f86bd17d3125c80150518e4231448288be9218a3a3c0d690f78e3e1c74398866b0cd219b4337864f0daa36cc87b868521da43e66e484bb1fe143de38f871d0e623fac7fa84bb097e43b40b48635087e3fcc2378c93092643d67849000a18b1cc43998d1120e71c74399867f0cd619a432786d51b66372c7f58ff5189636d43954be98e421cc40d881a90e3e06cc7c5866b21a6432c39550d3836606a47c590d32002348403b84971fcd414639087310e3603a403b8fb51ca234b468d818d0e3e34a438e8fc10962388432b871900ba1ca2665c71d0e3e1ccc35e867f1d8a3fc46658fea9a531cc433680771a5a1c7c7d280e90cd219bc7c581b3036234a40b88ff10e6638ac8548dc920a21c9a878cdb51b9531463988c51211a1c6c39586570e52193c32d865321e21c746d990e30e663f1c25890f31d9218fc31a872721da36741108ce31ba60bac6fd81dd1cfe2fa48348d1b1c56093c7de9073093a1c7c79d8e85201d43ce3988e711f3b11bc3428d9ca1c71cc438e867f21c543c6846872b0db2194c32d864f0cae1ca439890f10e663f1c2588f9d1f5e08946e78f4b1cce36948768d9d1d9218fc6cb8ce30e4e37ec87981dd0e3e39fc09d8d1b1da63cec24e50b79d0a397a7d9c7291a360e5473f8fb30e32079c85b90c4a1df1c6c7dd8fbd1a4213f4784849d19ca10fc666813f02d53e7639485c51f3a1c9c64f90eea1e31cac39886bb1f3a3f7c36d8dce9f3b1ca438d85b50b7e171484e872721df394c7de82210e32346c72c508d8e4203a469d4c5198a21cc4390908d0e6606c474781ad0e3a1c7c87781c30cae1ca4327865b0ca636cc83cd0790c7e3e7478e50798db21b0c395871d0e62399c8528e2b0b7e421c83c50ef8e621c747e084b121de3b2431f86350c721c9c878869f21e7195c394864f0cb643b41108d9d19c60bac8398dfb1a36077473f50f18e62373c71590eaa1df1cc47338e711c561a146d0844521db193c3298cd2a11b1cc43908d1121661c7433f8dcf1ce238ac3d286350c721c9c87580e9211a1caa875c71d1f321c6421d83951f8212c424e864f19a636cc6318feaa1d337248004c518e421cc438d80e900ee394468d8fc1096231440d881ad0e3a1c7c710871900ba195c3944e2188761274327865308f23c6c71090da98a3346c03b80e90e621ccc68890e70e3a19fc7388dcf0c7e38ac39380bd016e3e643958dc30e3236c421d907f07ba3ee46288edea1cf3e2c36c50e58c7e1c9a866c6bb2199438e7388dcf0c6a42362da85bf211943866888732a1bf0f7c86ecedd1999436e6d99098a1b32a141018a82a1af150c7c250d587760f1c6675091886e31742458489212211b2862d0c51999368684c84690e32) (ReplayFast.packedGroup 6 0x11b47ca863708f237cc8058d1b081a39b45dbce51176e3e82614c7331b860dd405f8e1d0e322ecc5e6805d1f4233346fd80e117fe3f32813c71f1b6601dc21f902708da3e5431b8479097637cc8058d1b081a39b472880c51f41409e39980771b860dd405f8719020201746fd82eb1f9a08947f08277199a2ebc5d880e1041e3eb27e7c07701d21aec35e871f03563a6c7da8fcf028a3e840708d1b00ba1c6421d8e4721a711b47ca90d31fbd3f3e7da871f02d63f3c21f8bc1204e11b47ca847d093a346c20780e11f5e3f7c7d085650bd233847c78ccea04f3ed46e18375017e1c6402e80e11f4233845d8808b1f5a083c0f682eb21561cd4095849d081e3e3c8364b998c9e194c7c5871d1b6604e403b80e9016e370c5cc8e8d20e63b242364b9981d201dc05e80b71732370c5de8f8b0e3a194c32781371b822f3c09c82ef204e1ccc74781ad0e3e30a421f8495087605ac38c8bb31f4a0174805902501c23e8417d8bef1cc20b647e650258e6603340638ccd0e6a0bec5f782d11f9930a638f8e8f1b6611b47648e6106760bac110821d0e4e1cd48828f950c6e11e425d8df3201610340638e6ca04f0bb417780e900ee02f405b8b991b862ef47c5871d1b66344435d86bd0e3e06b48138bb3028e06340a18c2908da3b247308f371f420384882821d17f342ac1754c298e3a367421d868b0e323fbc02e809d1f420382813c71f016e370c38e8db302d610fc2368ec91cc23cdc74d8fcf1f6a409c0108f8d01c23e547d0847d19c2127472a840f1f5e41b42b28f8ea04f2f0421f8719021a0e54087849d204e3cec6768d489f6b39b43a98fb4a05b1c840748fc0a05705140b3511984a61c9a849d10d21264462723c3751b861c9c12980b6a12701dc3908d2d0cd21a9433780e921263efc09c807701d2193c8398c2b08ce36cc6e1871d02e202fa849c72101d23f0288cc72101d2443488c8fbe9f4309bc1388ccca2331c840748fc10cae1ca409c807701d2194c32791190e3a36cc6158ec90c7e18d46d787271f1a36747d04c2b9b4211bc18e9072a233193c7c581a903664464764863f0c6a36bc3938f8d1b3a3e8c7d0c2531f421c6288cc1b10e6606cc0d48f8b0c9e194c88c867b21da36747d1846ea23306cc0d48f8b0d6e39343c48f231b41439e7c581b321713c8e7d18f22a21b44348739118a1173e4405f4fb1950a081c5414d098dc63f7a886c731221a19bc39090e70ca2195c8398729211a43f47008d2d1a12440438f813b1f623ace0a3813b0cd2193c6d986d50cd61ccc662867f0a4e3fa4759846f0d46422a759c7330e561c6c24c84ad1f763ef461f8db920da3acc7f186a30b6a31d42358dff1856424a880c6690c9e36cc32b87290ca21c847d2910118261ccc7d8cfc702723ec2609c51d0cfe3faa880cfa50e561c6c36a866b027605e45f4910121823c247ef85ed1b2534264958731221a19bc390907311fe346487386511f7e23748648d091af22424493893b211a43f46968e0117862c2c3958d7111661c6c32d8b390cae2a6c3948b490daa19b44d6866b0cd22d9476a8a2511022dd438e89c7027605044ad871f13da2fa44ca91011a4e0ff48608f091ab61ccc76c889915c63ebc7ef8c99192a179c2f68e1b1c0e3d1481d8225192e21a452b8afd1f8e364c7e88d231ade2ae47c1813902ee0b546fd8d771ad6244c0848c13120e35cc6af89210e32290c49989391ee20e54678895312ae35f424e8df31b06383c4d1899d090611d431a8fd908aa26944df89b9136a250c7208e191bae3df470485851eb23d1c7bb8f0314de33ec67c8cf71ef23bdc5288a4f149a3dbc5328a6114f63da48234de1888e11546695091992a325c38d83f707de3f646698437212211b41b58e3b19ba13b47ed835306aa3eea871c86707ba21a2886c72121ce443439890e30ca6194432b864f0cb61b643948fbf211a039c075871b1f8e04e46f08db321e63b2431f86350e4e43b46ce822119c6374c23882eb1bf607747238e2b1b9e3ebc7ef867f18e630ec64d85890b161634815902d1aa6372425d8df31fb60e5461483829bc304cc39590fd0e521b64398871d1bc21c7c09d8ed31cbe2fe45d490251b7a3b248778dcf1b4a1b7c6cb82d11a8143be71585c50e4e088417582d10e6a025401f80ba9b7b1c746db8e731b79378609981390e5643f438d87290db21cc486186c31bc2373c7ef8da5192e365c6c982d921de10e46fb841709f2134a877c27904ee1c6c81290ef027a04fc1ca8dfb1e6a1c6408481e917ca37f26f0c71b0e5238ac2e290cd21821c9c38c8fbd0442077c0218d1b1f5a3ffc6f080bb173a2e9c5e950cd8e36430472950e3a1ce443439887330ca61b6484686bd0e361c7c87e872b21c604ec72f8bf9204a10e486684d31ff242fc67390850b7e428c6e7502582d6059c6088be5204933163998cc51a29445e1ff9116a04b09cc8128d3c9b7b34cc6a150e7a1ce44343988dbd21ee1c8409a8fc101d21cac32886570cb643f43948e01221603f408287271bf6171488a8faea1ef1cc439090e7036244346de866b035a3a3c36a90f70e3603a403b8d9b1a5936f63908dbd0ca2195c32d8f9f0e5136f639081ad0e3e06c438e8e8f0e6236f436c8cc70ca6194432b865b1b661ca483c813921e63b2431f86350e4e43b46e48d9d0442)))) (q (q (ReplayFast.packedGroup 6 0x194c73689251276349c88687210cae2a6c39490d10e3634448899027177a1c744e28df11ade35dc4858921126e255c7a88e211f6d44467589015007602fa710c6511a06193c3298e6d0cb62ce45a4872b22060964571825314da2c2c128824b1256289421c843f092a41cc21d89ad11fa2514178831d0e323554483895121862d9c88e807b123a383c38f89ef02d624cc4d381451c3626f46668cf11c32436471050a1944a1c8438f89ef035a2e8c7ac8ba5134233ec7a289b914a2348c6eb901b2142407a710ced5144a1c845ba82f105da430c38f89ef035a2e8c7ac8ba5134233ec7a289b914a2375c80d8f4719f2293c80f8d2318072d047228b3ea03f299c53d8a911e923da4560901f20963dfc5268b0f19ee35ec7bb8abf1efa3dcc4da8a8d133a29dc6be8a61129a295c52a855920d5405686c8eb101163332841c65321da36b42398736977b194c32781a91f161c7c75490731e462ef476486370c7e3f146b08df302e60e548418166977b3e2c754907308dd3c8e7c581a91e4542fe21c8fb69ccb3b2431f8e8ca1a3444c88687210cae40b486887191cca409c7e0864f0ca604cc09b865b1a22332c03d80b7217e1c746d98bbd08e12f4e3958b0b17a5340e55d8da715712ef638e803b00f62ef43948439087e3674839816b19da1a2c17882ed1d52430c35d871f0286051c0c5818d19a23fbc1ee8d251a06404c16d90ab0e6a015c80a801d1ffd42fe85990bf0cda300a868c64f204e1c6c21d8395093a0dd43908d110e36119c7648f950c7e434462e8c6318ca3ff4730871d1d52369435d8fef1c420d847dc8fe70a82399462391109c4334841dd83c7222202f2889d10d205a1c6c88987330e423efc0d6871f1b621c743938253204e195c328865b0e520a9c1108f8d05d61c6419d83951c423982868cf8b21663aa43528e8c9f1b1c9c1538f8ca2271cac8818b0b221a1c9c1298ae114de1c84813902d0e36256c49588b3219235b446d8d791e7e35c476a8a2516ea195c328864f0cb6194c3948a9b16923efc7e08e6d1672423c1538221179e344409b89251f1a2ae4175893b0e320cfc693843b072a2e9447f8909124224dc4ab8f512226434438e89c51be235bc6bb8907123a24cc4a98e0f134e44845b38e611ffa3d146d282f105de0bb4861871f13de06ac5d189a11c8a2d0469190eb19a632d452b8b9d1aba386c4df8cf11c323bdc7ac901d19f629445328a7b15223d24560901f1efe2c3c6bd8abf1ee62a3453b8a61149e33e47a38dd7137226b40b08c02973b3ac45ce808b1f3543ae65490ea9c8b391469551218e3a19fc31a90eaa1a31c6c7c590d11d523ff2889c33f1a221c9c129911321b61c72889c71b03523e2c8688ea922253cd679a872aa23f295c3bc8a54a23b290c0f68a44a1133c247f34ccb9b860dd484180b69b631c840d88fbe989706a47df507993263e944ca507b94ba407c5398f7f151e41ea6abcf771aad37c681d889b11320ffc6f84f9f91360ff444c50979eee253484b8f7c9b3724546288912a1ef264c0a08994a12f425c4da4d3d8bde3ad2889d1131e55393657e8aff1f4709e413b8ccc9733058c7fe843f17313c8e7918fa31c9a330466950bf9f1605c4754816697a7440c8254ba790ce026c4344df1910235946f88866973b43647588ccd007e025c05c4be5950a1dfc5414f358be63f8a6f8c8811aca40ec43488991be23562877cd3f19b940b639080e9205a36f639081351f8140960818162a047290c2a18a449a93352408e902306153ac65428a83041207f439a4cb999723ac26b0cd610e3d32e665c8dca9c3f3e445dbc3031cc539b648a8d331225444e0be8ec301723c8c6e1846c9d07295c0f78a54a04f1c8409c8fc0a1a736cc38e50939f321c9a816d02d00ee424c39080e9221a195c39484390c9e194c7df8fc10272300c12582530e4e3edc38e8f8b035206cc869871f0996409c6fc8ff11f9e11e47d08f951f26119a7dbcedb1b66439e3cb84709807194c3278439017a02dc6e18c031d9239840be8f170e39300e21c8466a1a73e2c36c502d8e4203a48168fbe97333b242334d5987ba34927a0cf41069e3562816d0930e4244348168b9900ee0bc409c90d304a61c9c12882590496300c03b82f102c610fc0b380e90daa32bc32790e70e3e06b474d81450e663ed47d080e11a36017424e87191c8e119c7ca8c651f6e3a0c6459112a1cf01dc0b1843f02ce03a40c88fa5204e439c38e851f1b6637e47368fcf1b863e845d980bea1cf01dc0b380e91d3e439c7d08fcea04f03a468d805d1be61c6431b8e4708cd3f360a08ff09807195c39450d382c610fc07480b71d1a370c764846697331c848169093221a195c394865117313f3e728876901c12e6636c872b0c9e194c7c5871d1b6604dc6e08bcf027201dc0748b990496094c12c82510e4e3f3c0b1816720e62f0c86987331d1e06b438f8fa51cda370c1ba80bf0e322ecc084805d1f4233346fd8e5101c21da45ff8c0320163f3424182f920263342869c0770d761af438f8e9b028a3ed47d080e11a36017438c8e4721a53f3e129872704a20964125864f0ca63e2c38e8db31b8201dc07482ed06320c447e787331d1e06b438f902702d63e946148e6d092a10ec805871900ba2edc0708fa11f5e05241128e1e976f1da45db4e6d8e3e) (q (ReplayFast.packedGroup 6 0x326c2f28ea91fa20b6474650478c9e194c6d9849b092e16f438d9047082e31548428db9189a3fbc7ed8c78a08f193c3298db30936125c61f8c43188a3fbc7ed8c5918f33e54876846706de15847ec8c7918de38e2797cd9705b23982789c7330e3a3e2472b82fd05de431a79ad02d0e361c84813872b21fa44347d7825915c23f8c648911121a216f47108fc70272194c3278b0b11ba43244408ea11e6a3c4c7978bbd208e42fc6fb871d213a105a823c49b11fe1c6c1c98391092e195c3948719223a17145b385bd0e423f1c09c865112b6340c32d8b3916922a6c329864f1256411c6d990ef2122105c8428db9189a3b42848c64f0ca636cc61f8c43188a3b467ed8f9521da119c34585611fde1bb47ec50ef8936125c327871b213a105c6888c43188a1b6c37086e31fb633747ca90ed1c72155c7ec5047916635b46bc8f3f1cda249449d894512aa3d444848921126e254470789a7135a26f46b88d271aba440c3908fc702721c6c76a8a2516ea1c744e390f7213a38644d0889b082e3d8c4dc903b187e310c6788dd71ade21a47c08f5f1aee382c7088cfb120e294448e8933129a35f44ce89b51efa3d847ba8cf919ee293c5268a6714c63d7453e8f691a221b8437186e516822e947a28d23208e43bc7734d119d5242ec0b34e218e42070c3288d030cb62ce4329864f1cda2d2432b8a9b0e521c6c3958b0b01d6039c76a8a2516ea38843d18da70afe161471b8ae31fbe0b9c76482a1054e2f445368d110e663b640d68e8f1c0e06c46fd82d5067a0b4438f89ed0e3a338c57e8f9f1b6643b47689091217e335a848ce532122444266bc9ad1d9243f446e90c9125622cc4408719223a040447e816b02c62f2c5e6831b128638746b18b671b86029c01d8f4508da219c39a8d230936125466b895b1f7a33746878c551dcd3b4638d84a909323eec7de8bbd1c2a39041b785571faa3f64646868f199d3446328865b0e4238dc1538a6d1b4e0b9c5e882a11d921e8c57185850afe194c327892b220634442f085f30bd239145a08ed1214210e485f871d1e4611ba850d1110e32194c3908d111d9243f432790a120e6059c84f871f03521c746d9846ea13f1af486181911f4a37fc24b8ff0a14326b432b8729223a194c39086510cb6369c17382a11c8a34441538a6d17a23b2449588b3219235b446e8d791e7e193c736892512761c6c6b88ed5144a0bc4754831b2166430c36d8b670e3a271438f89ef1be236cc5d18d6f1aee242c490893712ae3d4c6ad8e1b19e2256c7a889a5137a3864850849709363374233836f1c7142864ad864f0ca636cc5a086511a06196c59c8e6d1692195c54d872912562dd47de9121087e125447e894519ba241c4a88c35123a383c49990a0a243193c3298db308ce12741b7855d1fb2420a768c6570e521c6c8888719223a2b8c45990c91ada23746bc8f3f0ca6193c736892512761944681865b16722d2454d8d711daa28943908b75092612a43cc849912b6251447f8fbb1f7a37fc6938955121237dc36c90b321863d4449089ad0db61c744e2871f13de24dc6aa8df11746254470d8d6f134a383c6788d77137a241c70c891d126630d485086b716cd30d65428eb1186a3b42710c71b0e563ebc7f18c910b7a388439981ad1d1e1c7c7848fbd1ff2125c800900b1936311472a4e218e561c6c7d785bd0b8a09646488fe321fa194c3278ea11a223cd47898f2f177a125c24d84991c42448485f8e3d213e1c72890cf2b1b4a059c0b9871d1b662e642628dc31fde0f7405d4e219a220bc475490b30db61b8438e8db319ba38e41b783db08da3fbc2608f94977b3eec6208fbca2231c6c1ca8e531f76327486a50879f763ef46208c9d1ca943468168721204e43448864bcf8e360e541e28fbaa1a31c6c39382530cae1944327865b0ca61ca41538f8d04421c6417182eb08760e547298139038612747dd8d21078a0f1c8688733179e058c7fe832702ce0bf45e1871d1bf636cc86d81dd1b5e374c8344bcf85de0bb47548dfb09fa1c7c88b8129201d43461e383bb20da43447fe90bd0d4e327c36c50d1878e0eec17882ef05da3aa48618c9f0e3e42f488b8e61201e3064094812d19a1431e38e827904ee431a83dc2f91cc1416e5338a7b1ed21cac8818b0b14c62f4c53b8a8515062a4c1038f4919a22b0482d907aa2271a747f54e31854e38c2813c721221a409c8898fbf21a21ccc3288e071a063f0409b865b16722d2432b8a9b0e52194c327895b125640b445990c91ada236c6bc8f3f1b621c74766892512761c6c6f88d6f1aee242c490893712ae3d446b88d27035a27b438f89c5036a3b5476c8bcf144a2dd483c89a51aba386c843824b04a609641288b0b14da2b8c7db8439087e367424a9073087626b447e8637128a0c6418e8719137a241c4a88b67223a01ec70c891d1c1e3d14678911102d63d6449989a11a4633ec4dc8a511bae406c7a38cf9149e407c57e8aff1c9a0cf413d8bb317720bac05f82251b8600ec7c2873503da015c7fb5087a21a1c8481391131f7e43443998db10e3a194432786531b66196c32b87291996421c6ce86371b41421e38e8db3035a1c7c74784671d923e5431f8e651cc212ec1788da506763fbc17582251922421c39585bd1f5d43464ad892b205a22cc8648d6d11b635e479f8d710c9e) (ReplayFast.packedGroup 6 0xbf409e8eec9a3f1ccc38e8e5705fa17b468f90c6a19340b438d8721204e1cac87e90d11e6a1e8c7ef8ae30b0a15fc49588b3219235b446e8d791e7e194c3278e6d124a24ec6b8910d0ca238844ad8d271f8e04e47248d030cb62ce45a4865715361ca458580eb01ce3b545128b75220617842f985e922221c6488e8e1f1be236cc85f8d6f135a35dc4858921126e255c7a88d5521ee271466284970722126c4a288ff12a2241c707891d134e24cc4de894d1c3235f47b189a319e226e46eb8f5f19f6294466a91010de6147437686e30a4e2e9438f89ef16821b647548e39186a3b9c5d18f4702ce0dbc5328cf91d6611b47ae8a4f1a2944068868721205a409c07380eb21a2388479a871b0e561e8c7ef90fd0cae1ca42f491110e32447470f86511c923f1c09c857f0b0a17842f990f711ba22cc8648df11ade35dc662895b092e251449586530c9e39b424d88ff120e2474499894d1afa289485f89ad1ada35e479f89251276242c490893712ae3d444a88e0f134e26f46b88d271aaa271470c8f6319e2268c4dc8dd71ebe33ec5288cd5072236cc8818ae31a06196c59c8b4915362c2c76a8b7522021b8435e86e51682337438f89ef174a38e461a8ee717463d1c1b78a6519f211b47ae8a4f0c7e34562b48b6714da3d1480f8d22a203195c394902d0e42409c38d872b21a23cd43d18fdf0bd2444438c911d144a443407380eb1c4219447248fc7027215fc2c290fd0bc217cc70f90f7138a193c32990bf135a256c49588b3219235b446e8d791e7e39b4492893b1be235bc6bb890b124224dc4ab8f51198a125c4a289511c1e269c4de8e19093623fc483891d126625346be89a31372375c7af8cfb14a235c46938d551ec633c46d9910315c6369c681865b16722d2454d8b0b1daa2dd4754816302ce0424080906522021c7c4f78ba31a2a3d1c4ce8b6719f226d45278f7d14ce3ddc7ae8cf7149a298c53e8f691c8a0dbc2b5855d1c7229b452b8cdd14ee29743778a9314e62e947a48a8f1e8a2b047b990451a4544068168721204e1c6c39590d11e6a1e8c7ef85e922221c648868e211f8e04e4327865301ce03ac70f90bf21fa3aa40b181010212059c36c86570e5244743288e490afe16142f085f321ee237445990c91be235bc6bb8cc512b6125c4a2892b1cda126c47f8907123a24cc4a68d7d144a26b46b68d791e7e249449d890b124224dc4ab8f5112a2383c4d389bd1ae2349c6aa89c51c323d8c67889a31372375c7af8cfb14a233546d98da70cb63c247d2910119ca3fc40ca8145202639162368ec905d63f147228dfb1d85404e1f98dc306de390466e86e71c8a3fbc175829b19a2404c0ff8ccd1a4a42ae12580ba99ab126c24b89c50e423f1c09c864f0ca642fc4d68db30e5617a42f985e10afe392438d8a25082e335438f89ef17463d1c4ce8cf9136a293c7be8a671eee3d7467b8a4d21561b8c29386d91c7241641b78f9508d942ae24d84970c9e194c85f8db30e5617cc2bf86511a06196c59c8b490cae2a6c3948ed516ea42ac37086e5168233745e98ba51c72348c1b78f4508da18fc5b350ab8bd2178436c8ea9191e41640b38db521da131461f868b1fdd335635e851d1d524004285814702cd3316390871b0e5619447248fc7027215fc2c287a31fbe43f42f085f30bd2387c87b89c50c9e194c85f89ad125622cc8648d6d11ba35e479f8e6d124a24ec6b8895b1a4e242c490893712ae3d446aa86570e52444438c911d22062b8c6d3865b161628947de8bbd1bfe41b436c90c319ca1b6c37086e30dca1c7c4f78ba31c36269467889bd1c323d6467d8a51198a12548908ec91f2a18dc31f82eb19c611f4841900f19aa03447428735049642ac1768e8c998b2e8c76a8ba5168226b432786531b66256c3288d030cb62ce47368b490cae2a6c3948b75128a127466e8951087e367461a8e0f11fa05ac31b8fd91342241c662855f137224745b38a6d1bae24cc7a2901b1e8e348c67c8a4f203d43de3278653217e36cc38d91110e3219446d3865b21ee125c24d90471d52059c3ba813b1e1a1c7a87bc64f0ca642fc6ff86d921861b6c370871f02763764769843f093a448423e8f949c3f1c6c39587a31fbe17a42f985e121fa15fc3908fc7027219444ad8e490ca6193c736865715361ca432d90c9144a1c744e38e1f092e126c78990f71bee105c84e86751f1e15942b3846ca1ef1c6c39587a31fbe17a48888719223a43dc49588b31ada23746bc8f3f124a24ec4a289551ea2269447f8909124224dc4a88e0f134226fc6b88d271aba38647b18cf1072217cc8818ae30b0a15fc6d38d0316722d245858ed516ea26b44dc8dd71ebe33ec52890470db23aa468890c502c6059c5b381090202050409d90650e3e27b47f88f9f0a423d1c379903b1c723b9c61a8cf9174a35bc1b78a65149e3d146bb846d1eba348c4838569123a29b4499901ea08f1b8435e86e30e3e337409d8dd91c723b4c72f8109020233541b78ba90e6a11b48558ec905d53c4e329864f1a7e38e4223845521d92f4e39587a315c615fc66e8e3919aa0dbc758846d17a615a45364e1f8e3a1c6c7de8dff213a430c672871f0276397c0698e1f1d093cd68168721204e1cac8688faf1fc6421c2e2910d04b232447108fc702723cd43998f131e5e369417e90471caa))) (q (q (ReplayFast.packedGroup 6 0x1dc65490af1d923ff412982510e4e439c2228c5f0892317424e8d1b1f9e09bc7d08f911c5704fc6fa4fcf9f9e038474d9002a15f119c6e18e47016e02fc38c825904a2025404890af2115393e72481a71d860b0c65586570ca6193c09a907300ee04e409981371c9e39d436a9027038a38ac7e6871d1b66439c23887271b8642a41108f1b016e3aec5f68baf1f4138ae32790ed1b5e119c2378dc3198202dc71586b69f9b01dc7e6863f0e4e42a411090a71e3602347d08eba9f9b119c6e180b7017e38ac04a80911cce391c128871921163f3468e4e4f9c92069c09a8cab20e63b0c1618077027204cc32786530cae393c38e8db308de439c2388ec91b5e1c9c6e18ce32152088405b82eb17da3b140ee8de717422f5436c871d00ee34b434c8bb309863e847f48e7f01264412727ce49026a04e432b86530c9e069c83982c300ee04cc09b8e4f1ac236bc2338dc31c8e02dc05f87191c5609447c88095012242be68e8fcd844a3eba6b0c1a720e63ed436c4e4f8ca641cc03b8e4f1f6a1b62654cca921c206a438f8d6108f23f340b34fb580ee19b43358d2d1d3e3ed2727c64f21da36bc82f84671c56393a7dac13b0e3e32a423c8df32176346c2068fcf1f6a42bc7d04cab9d8601dc7248135027232ac61587310c9e194c8768ea9205a18dc65b8f8d0e32391c21d8470a05b069c73a902d038a0bb41778077026a04e45e98153194a1c746d98da108d2094c188824b0a7a1c9c2898c2897a704d409c8c5b08de11445e94c5b887e10e40b54bd388ce11bc6e18457016e0c446a14ca585da055c0a98e751bb205ac38f86bd1e7d34a60468e62985732ac724864f0ca643b46d7866f00ee04d40d386d91cea40b40e28c2b08ae36cc660871d1ce20c4c1768d431e7e3a8c6944cab99563b0a762cd2b1bf6396c76290e11a7532ae7248135086a32ac6548ca500ee04e40d38bd30e620bc41778ea91cea40b40e28c5b1d923cdc6e98e1f04de3e845ed871d1b66439c2388f8d1c8e1c625edc2ef1f2204fc85480bd0e4e0c4487384451cc5387e68d8e5101c2103c74d853d0e3e13bc28684d31c3e1c7262dc73105de10d46558ca500ee316c237908b1b8611142248c5d17b609bc05b871d093a0c4470f81571a85387e68d8e750e62394407083951d361c6438f86bd1c3d374e6f9849d0e3e3cec74d900e97a7392432b8cab194a0b0c03b81350272069c33786d91cea40b40e28bd30c7e1c9c85482211e363aec13782711f221c746d98dd3016e377c5d7cbb3175e397c883c50d0a793aee68d8e511cb243ea78dc435195632a465280771be6127438f8f3b1e363aec8078dc30192441a5e9c66f18b6370c05b8e2b1a4b0c747334ec38cae1ca2809c7311d9218dc88cd1191ff9411605b80bf17da2ecc6664c4998ba1272776ceed0e653ee67dc8ec71892322c6da4e4586fa1c9c1b98719010634526abcd5714b934561bf83731d671c6461ac1df1f554406699846e99ab338c8764cc58b961caa87bc2e70ef60ba2682cd0505c540e62e785c71ffa0a9c3935035a002313c7f84bbb82122eea84ac733212a43c2841cce31bf5413e7d284b702d53b5676a871e9e6f1cc479b824b1cc13b566e48ff0a24330646a1508b88de119c6d98dc321161c72724c1a703b2438472484ab0a79354e110872721ce18dc6ce4c658ca6193c68f90d29f67050426581669a3f43843278f22985712ac2378c2b1b4210fc7158e02a1c33a3c8705071995a41c2864cdb309763faa724c1a71f8138867648f1d1a0b1cac6828fae9e6b04046a4c13d02c92fc639886851fe52e7e395857f0bde3f825e8c4931b9211fc23a846d08aa1cda886cc4517d1409e813902d0e42443409a86570ca2196c3948fc70e56442c154872705d2434471b8bd11f5e324412c85c5210e44447fe8e6105e20cec60c90b30e663a842f987190082195c394871b21fa040c05d8e1d1e26049c5cf8bf117923522868c72b1fc61e8c7ef50278e42409c816871b0e56434479a87a31fbe16142bf86511b4e44347108fc70272392432b87290ca6196c32780eb01ce43f486487331a3e346c1ca849709363ecc6d990bf18ca1c7c6a991210816390428c8cdd05aa3f441758ed50bda3b240b38f0908ce3e942b38ff10daa3e3a632c7190e661ca45ef8c6502c6059c08481451bf6365c7e882eb05f20bec13b827b1d920c546688ccd08ce079c6e18fff1f5a02ec102904e98cb1ccc1768dfb1da92f7e0a18bde9aa70e5438c8d1b0e661c7c6a991211c72146c2fb900b1fa23e940b3816b05da04046fd51218e320dbc2368ec91f2a0bac67184bb1fb637ec1a881e902123fda6a9c71f0e66146466e900b05aa3e9476a81669c3f1ccc17e8d971f120bb479f8dfb17bf04040b550e7a1ce11ba7d9c7330e3a395c17e827904ee365c8638fb305b22f7c17783269a3f4324399902d0e42409c39590fd21a23cd43d18fdf0b0a15fc3288da70ca6193c8868e211f8e04e432b87290cb63ef45de8c9d18aa347c6d98e1f092a354c64c85ed192a325c7e882d522423e543cb863718ca3f4c8414d539f7a30cc62a8c9d177a1ccc38d8ccf1bfe339436c84fd0e3e354c3689035207210142fc82791d09387e85f8db30e66127421f8d9d20e610ec0b5863705da3b546fd8bcd1c3a370c2344ed59b2e0c3c1754f3f8e66) (ReplayFast.packedGroup 6 0x33d638e813d02d62efc6a1505b85ca0b8c1608dfa9b8b37041714bc5978a37127e6ce150e3643547dd50818e563ef45de90809be3010c73b5023a04637c25ddcbbb1f9a416a825cfcd1776412a80fcbbb1f9a407a7abcbbb1ead3abe757902319e9382e75790231c1535d675790231ae935c66b88d269ea735c47a94f83a0463e0a6b2d0231ac93b068118ec09e87408c7a14d0ba046342a6b9ceaf1ae535b66b68d78a077408c81d4f6b97763daa7aacbbb1ea93d3e7e68f4e9abf3abc6af4f7f9f9a3dfa77ecfcd1df935ee5dd8d7a9dff2eec77f4f4da0463abc7a64e11a0463abc70850af9d5e241a7fbceaf1211346668c89269beb34644924f23a1c236cc791871c9ca3095480c4eb78cfe3adc76f4d1f8cde0bc43984d0981d243f2840cfaf19223f8c2df9080a1a73e940c78ed4a0870a9c7464ba99b6a333c3638dca9c8b370c02084689d731c6c7848ff89e5b11fc23a87369d373b243338d04a1af1c9c1ba90d69b8b30946e250ff8e3e40043cd9002998b0b2c14f82e898af326462b8ccf0bbe1cda6eacf011b0a3be65f28ef89acf0aa41714d17834a3a4a689cff91b723f7a7d2c1471f4a1c7a6b8cd191ae224ac68989130ede24526b6d0231ada22d44598d171acd2f9654c8be515352eee5708bbb0e4e2b8c81e872a97772b847948ae29f9b370459c4d199a323abe47e843f11fd408e3f390230e4e0e043f250238fce01343f24d13924a344a6b3d03b1acd423e84790230e4d34561298e609893193c8768d9d1891350612882ef1f0d3b1e1ba8ec69953143c29e4e498ca23922879cdb321e53b0e3be8fc49a5304fc6944e499c92069c09a81391d8632a46e0864f0ca6350432b86d51a2a1c746d98eaf0e523f3476490e708e22eec39383730e62088438c8daf05d601746ea4d158e52069c73a813502723abc7c58fbf1a2a3b2466287311f123f145dd83030d7a32dc38f8cd321fe04ec62f8d1b1cbe030c74d8fa11e5a3ae420784d2998b3b243948e751d3a331431a8daf0e4e43fc67182211a360bac6ea8db31a6639146d28dcf06062ea403b8eba9c8b1ca41108e751a86389409d813f0e3e1af43998d931bf62fbc0ee8fa11cfd375667187270e5211c46ea837f1c8a1c6408481df20853456394846f08ce0dcc1be87190e4e020c02e8d1502121cac29e90d30e623e2481c8d08a1a7331473386b71b4a446436e8f3e9a83069c7248ca91b82194c3278ec3026a04e46a087311d5e434c38e8db30cae2eea869d0d31a8232a43988e490272069c09a8eaf1d86368c7fe8fc517d63704329864f0cae1ca45dd845d196e36cc6998d1f19a6317424e8e5120721caa728cd1b17523944206840f07da42ec3b28df49ca3069c03b8e50975309c47d08ba91c552eee3948da317f2439c238872706e62eec38c50d3834e392409a8ca91d5e194c327813908de434c6548dc11c9204e46a08731034e04d47578ec31b46119c1be872706e61c647fb8fc50602195c394805d03be08847228fff05d604048574d419b823502821cfff1bca308c8214d418db232bc6a0871d034e392409a8ca91d5e04e476286a508de193c6d94ec58db232bc6a0871d1c9204e409a8ec3034e32a47578e9d0e4e195c3948cc50442417c32790ed1b66338c6ea8fcd0e323b245dd8ec49a83392409c81351d86069c6548eaf1d3a1c9c6a08da30cae1ca436c86a508ce094c7ce4d419c9204e409a8ec3034e32a47578d41198a41c482f864f19a63ed436c4eaf88763abc6804e4f948607945224d418cae1ca27fbc1e31e6704246fe4ca99d86392409a8139034e32a439882f105da1b6432d864f0ca6195c3948f330e3a36cc7e68bf91d9210fc21d84351b3a1c647ca8ced010601743938c5b0442077c1758ff71ffe2f34857cc2319a13cce17681350272069c7c58f33194a34e45fc843b215d2fe63948da321ce11c4393837f06e6088438c82eb00ba077c7ff8e451bca308c08090429a7336cc69c4f9d8e4e0dfc1b9906903be1c627e6c46f08d2426421f8fcc9e6739d417781a71f160c0c17e8ca50e661af4799871e9f9b1c6402e8e44995332a46638ec31c9204d433781390cb6194c32b8729198a3f3438e8db31f3a3b2431a863f1b5e36743938ce31baa11c4110871906fe0bac02e81df1bca3ffc7228c1b184630446684f9d9f3a1ada7e6c729198a39d409a866f027204cc09b81a71f163f3476486350c7e36bc6ce872719c608841758bf905da07741798c111b9e369487f8d1b1c8a11c426e8d331c4a39fc5d4c26f1f2143fe6f990ff09392fe67c58e750cde069c5fc8dfb0e661af438f813b1da6397c6128ba9018203246688735183230746a081890cfe393c1778dce9f9b19bc09a8139034e399c35b831305da329488c846f213242be7578c5aa233137469ccc511a8532960aa8ca4995319bc36c4e4f813e02846664ec59d8a0baa655c2271f5d2fe610f8bf89d87392409a8139026604dc0d38ec3058632ac839864f0ca6195c7278731195239d481381c51a721c746d991189a7301dc73a87311a723e2485786bd1d921c7c7fe813b04a23cca654c7311c92069c329864f026a41cc09c8ca90e3a36cc88cc46f21ce3b2488c4fcf84a63ff2654c7311c92069c16186570ca6193c09a907300ee04e40998137195243b480990ae99531cc469c81a720e6)) (q (ReplayFast.packedGroup 6 0x3b645b38f45205a1c5451286d3223a2a6c4ad8d7f1c1e35f438e89c51342267487f8e1b137e26ec1fd83f307ee33c470c8dd71eb23d1c67d8cf914a2293c5338f5d1caa411c5d08e431ed217fc5308a7715263d2489484a90932390471d8fbb18ee3c246468fcaa2531c6c1f983fb1caa29b46aa90e7217e126c6ce89ad1f7626d47be8f7719ee293452e8a73151e3dcc55f8ed115fa17b42f88f091c82323428c8fcb1976337269dcca104420a9c71885631a2a0bac09c8da505aa439c7ec8d9c99431c9c7c68e310e3204e484c4ba18e3e43fc1f983fb06de0dec72a8fe5044a15fc72084a91c46146421f8d9d174233748278ca103920b9a6bfc71f01d21c6c17e8d1514da1c9c1b7837b1a8235fc21c846f095212645de8e151f763ef472a8df707ee390471d8d578afe3f926bfc92b1cda03a445988dd0e361c7c7cf8881174e3e0c6b58d5f1dce382483c8f03207635bc6bb90af123a24cc7b88d7f133a340c88e8df51ada3fdc490893d126e255c4a98d831ea626946ae8d81134226fc7ad8cf105fa2c2c4d689b91eca3d6467d8a51203626d47b38f4719f2293c5338a7b1ed2355c7bd89c71eee3de467b8f6f149a33cc5318a7914e62a4c5478f491ee62afc7688afd218e2bfa6abc71f01d21c6c6aa90ff07e60fec88e89ad20f224ac73688dd11663e7c81d8d6f1aee42bc48e893311022e9c7c18d6b1abe3dc46be899d136a3b9c7048f031ef63ddc67b8a4d1bea35b47fb8921127a24dc4ab89531b0626946c089a1137e26e47b28f5919f629447a98d5d1eb633c47b38f4719f2293c5338f5d1a122c2c6e18d0306de0dec6ab90471ed22a4c7a48e551c8629745398a8f1ee62afc7688afd15fe17b42f882771e12390467284a91c4614647c88e4d087e367466e80bb027e05940b58ca1063207241744d15854e34526aac495092611ba773c9450906250a721c37b0e3e295c84f855d19a636746e48fe50976388c87f8c551c863b9a823ca7b14fa29b4530856314ad355e38d892b223a355c2378e23027212647188fbd14da0fbc1fb8a771dce29826abc4951b3a251484f8e0914c23c0c53c8f7b1aad391632786531cda37d439588dd1ada3fdc490893d125624dc4ab8f531a22370c32887030e662dd47cd8d8b1db21c345b38f45205a1c5451288810cae196c3698729223a2a6c722825304a2092c3938a6d1616340c1b7837b06ea1c6403d80bf208e04e46db90e712b626b421f84951b3a3d446aa8e1d128a2ec44a88e4d199a383c86c89a7137a427c719871f13da41e44d089b91eb63d946788f591dee33ec80e8a5114ca29ec5488f491da22afc7b98a8d14ee29845278cf91e8e375c7b389c5136a2e9c0d8899d1aca34ec6be88b3129a35bc4998d77215e2472719c1a51c653b465608f551af63b4284fd09f14ad411e05f8df511ba35b47fb8921127a24ac49b89571ea6289488e8fc91f8243840d881ad034e1c744e2871f13da1c6c459895b20f2408c7a88d6f134a35dc6ae90af1c362474678893312a6383c4d089bf1c323d6467d8a512036449c21f84391c3a26b45d889b91c9a33346eb90d91e8e411a893c9ed0e3e11bc7118493128a3fc4800894d096e0fbc1fb8e411afa26b4773899d137229944da8dd714f63df47a38f691eee33e467b8a4f149a298452e8a7714e62a4c5478f491ee62b0455f8f551efe2c3c6bd8afd0be22bfa722cccb1b421c9c09c8e309a23195c7cd8729224a3444395512586e60df4830cf8d0e31344638187330e2a1c3432886570c9e194c32d8f9b0e52344421d8bb320c2449483780e9034e36f2688cd111766391423590619b6634cc38e8e05036202ac7e44e459c621c647c685c70552010471b82e91f0a38b40f6812719d71c64716804100f638745e48ceb1bf5344638c8f8d0b8e10fc3cc8d9d19da01ec688871d1b6639142348e1d026a0aa471882e9024e38dc1628bc91f0a33440f68ceb85da33aa688c2fd036234446d98469026a0aa47e480b51cc134460d882fd1a2211a46998e051a8602ac0568fbf029e3e1a688c1b105fa04d41548d111f923f140a79060a24b11bc235813906fa38c439351238786333a7cdc7310e1a1caa5cecbb11c3943ae234879908d543e687c8cd2a13f156452a50a18b6a16fc66750a3a1461b62687c5c50e55422638e82c51bf63a5c09e8d42a1ab1c6c86a9088a11f03a4724511da23a423c38c4cd780ea3332768cb0f1efd42460d2871ea1e31ccc35e90f0a1df1a1435b4c799b723c2464b8ff4989b1cac17e8faf210b3ca42e28e60a18b195c394872b04421c9c2e282250e1a3eba688c1b122353c364a28943090604b438f504799f2293c80f4bdb8e3e1a1c3428f091b9243fa6b3c1351acd30866108ed29c3f1c747f6879d1fd1374e6d990e69bc31ccc0d88f889a7f1c7c2368d3f17a212748018c2f1bc21cda79bc29b06023f12614c1b10e061cca5e9c2a91ff933f65878cfd161a3bf2816cb491c0e348a615ca570aaa29526b0cfc70ed63f22882c47108d604e47648e36976704e409a8466974312547f84d1d87e60fec74450a79f4a05925d7cd21087e13340b14f1b8a1a143c3998f870e39376e38e8c0d027a350c6ed8e9708d13ed6286850f0e3a0bf4399507185820a841714ec59a4210fc266816a9af3416c14d82a119a237ec693c2bf05cd) (ReplayFast.packedGroup 6 0x1c7439981b10cae1ca46a9908905fa3e6c329864f1d920a9c14d872706fa43ac6998d391c1a04fc09e8d1102763cfc6e88dfb19a21c7c5f78c27199a339439585c71a6208947d74d3197de195c394865b0c9e19447138ea5093636747d08def1982330c38d8f0907b234c27a7c221054e0baa7aad01d15223d245608a8d1ee62afc7aa8a891e022af47ab8f4f16162c3a844c71d05fa04d4154908905d13656668829b05f23f12835d06b1e1a365267fccff161a3bf45a151058e32358c00b8f80a15f219c04788689aef35dc857507b853641ea6a9c2a105da3cca702c0e91f7943e687c871e9beb370c05b4f9b9f361ccc381872a9ad3077c0f087190f2a35a27cdcf9b1bea1aa432886570c9e194c32d87291c0a34cc6a9910505da37ec67190ed1f2a1c9c8098d1505fa32cc38e50138ca2196c32b87291f36193c6fa86531c0a34cc6a9910505da37ec6718f9508763e3438c51058c9e3e6c6fa86a9220a404c6ce51059f3637d476486510cae193c329865b0d523f1417e871d0e5238146998d530676369488287191e6637ec6718bc721da3e5465a8c78a20b1c743949105026a1194718872b0e4e1c5431b8d8d1ac2069438d871f072a37ca702cf9b1bea1aa476486510cae193c329865b0e5238146d98d53198a2fe46fd82ed1f8a3ff419d8dfd1e661c648828135020a049c395871501663f22882d105211a1c5439551059d921aa47fe8e511f8a36946d9871b072a404c1298cd30e4e1cac3cb90e70e2a441409c8fc7034a394c7dd8fe50e3e0f1c6dc84bb1fd13cce0f48f329bfb10fc21d8dfd03d21c625fcccc50ca2193c32d86570e523e6c6fa86531c0a36cc6a98ce321da3e54659843b1f1a1c62659c7290e4e38c409c82211ace32d46598c0b0d523b242388c791f4a2f0c5e681431fd21c7c5fc82531f1a370c68487191e1e0f7c38d83951f992fe623887290e4e08847ce8bf906e60dfc12682470e32324c70e4c798e521c9c71881390442359c2388c791a11324e39481df1a4201d47dd8ccd1a3639645fa8ffe9a1344941298dc30172342405d4c798e521c9c71881390442359c23882531cc23ff47ce833b06623e346e187191e1e31e40ad81c91c8d31e638d8395093a43f45e78e5318f205ac7dd8bc1078e3b4c70a90d509e213dc64984ea98f31c6c1ca849d1f761c6c69083c5078e05ac5e08ed31ca6385486a84f118f20f7c7eb4cc58ca2193c32d86570e523e6c6fa86531c0a36cc6a986a91d920bf47308fc505da37ec6718f9504a61c9a6a9cec905d20bac09c81351aa538163548ec90e3a381417e81b11cc23f146a18be117da0bb409f8ccd1a221c0c3954df58c9e194c7cd872b0e1a1c0c3998df51b6634cc38e8e0505fa06c46a18d411f223444722c2a105da3f12688c13d0e660bf479f8bfd1ba137d632786531cda37d439588dd1ada3fdc490893d0ca21c0c3998b751f36362c76c870d16ce3d148168715144a344432b865b0da61ca488e8a9b1c8a43ac09a82a91ace331471882e916160894111872714da0b141698abb1e7238b46fd8ce321da427c6db8dbd1f9238cc0d381b1036a0cf419d871f13da1c6c459895b0e3a271457e8e61210a3f1483c8ee71ae2408c128824b1f52057c4aa8d6f0ab226b47a88d771ab626948578e1b137a24746788e1912723bdc7ac895119f6383c52889a114ca26e453d8dd71ed23d1c67c8a4f14c229dc5498f491da22afc7b98a8d21b23ac480a8ccd007a006c08990169b6f1c9c154813501d236dc7d48fe521ae154c8888ceb0e3201040934db78e360aa42de90850b660bf419d871d1b1a069438f8f091f7a34ee24b90fea1af3e1486b81ed0e3138b615482ed17a637f472881eb1f09391639587030e66194432b865b1f361ca46e18e45026a0aa46628e3105d21c9c16283750e3201ec7168e1d024e2f2466881e919d53916328865b0cae1ca47cd8ca106ea1c6472280e90e561c0c39987151a1234ec4f789ed034a06b47e381391b6e439c5ef843f0936316c6808dd91f7a3e940cc82ed09ea41547764d3b8e5639146888d090c9e194c7368df511ba35b47fb8921127a24ac49b89571aaa25144a88d830ca2196c32b87291f361c3438187331a7629b465083750e32340c07488b30e362c2c7a98dc316ea362c76c8b671e8a40b438a8a25223a2a6c6bf81a5174606b47e381391b6e256c4d290e7135a2f7c7078d5d087e367462d8d01137a268470e8dd919da427c5dc82ef05da3d6c4dc871d138a39346688cf11eca375c8118fb11dee3d647a38d6f19f633e46bb8a51149e42bc80f891d126535fe3958e451a121944327865b0cae1ca47cd86530e1a1c0c3998d3b14da32841bd836f1a06355407488b30e362c2c7368df511ba35b47fb8921127a24ac49b89571ea62dd46c58ed916ce3d148168715144a1b4c88e8a9b0e3e41e47cf903b1ade35dc857891d1266254c6c189a51aba3b9c4a68d7f1b0243840d881c113423fc438e89c5137e12ec8278e1b1c3243b421f8cf11eb2256c84f8cfb1dee29448934d7f9256193c3298e6d0e5623746888e4501d222cc38d871f1f3e40ec6b78d77215e24744998ee7129a37d46b68ff7124224f449b895712a6360c7a99079134a357468486510cb6195c3948f9b0e1a1c0c3998d3b14da32841bd836f1a0635545858b751b16))))) (q (q (q (ReplayFast.packedGroup 6 0x35b44914e439a32255a5d0ce371341411e71b89a4a24f3ba4527504f9dd22942727cdd9157d3ce66ec8ac0981335b4490511d94ee2974549911c9d873b0c795505d913641746044d7f993635fa825cfe31922326c6674bc197822f0c7694f2180e63c82768cdd914ce298c53e8a911e92337c768904b157e37f479c4ebd85fa350a7d0cfa10b8a1cc27fbc8670ece21a288eca73211337648444dd59de63752844ca8f211135c668c895b1ae134666b68d191242447438e8ff720c624aa88ecd6d1a323b344904ee99dd21c9c88e8ebd0e5135b646e8d6c9d7b3af472787189abb37046824bc994ee29745498a7319be2f225d1d02d1e8937e638f851d1bf135fe64b8cce9ea7358c00c8f80a0ab2bf46e68afe9813100c38f511f94ce29ec53e8a6d223e2982858c6c30d7642c26dbcd211b6d4086810871a981b30346048ba51e8a41946914dd99576369c55c4ceb86de119a86bcfc103b212ac870853ca02f12ac8834e258c9e194c6d990eb1c4a11c283ccec921d536f66d38d669b6f0f040b150e98e3e32e486590e89c5b369476486a11f89331e66386d8a04b01ec8124f3994ba3dcc53c8a8c9c533b243528ffc9897312c3904f299e5238a284bc71f13da3b9c84b4eb3a0421c6a72cc2211cb1410668d839520823aca792c1a9035a3c9438e4e7d8b96399a74bc71d1a863a5c73e846e9993332424e510f8e6218d48874fd79ce2135c23750098a7a402466181d89d1f06e4747871d0a561cca5e2cbc51da5446688c84d70e3936460748d9098bb330462e4c939d9236bc84182ea9e1f32cc21c816aa2432f148904bfb85fa04ec5fd4d098ee60592810c3991f75369e6d39020a0b7416c6fd878105d136e639587111d4f3a9c3954c6f98de1cda846ced3180a40426feca6f223e29b276ad0430e4d329e38f8ca70d823b5278ac71f0d863c526f1c2512089317624e8c5d1bc5335e0438cd697f30bec7954d618e3e3724784900b0f3e400a872c04321ca3582662ce8b1bbd35860208dc308cd407e774901e98f317143954bd1892a2f4274dce9b1f5d346668c893c9fef346449d4d6d9ada3fda6acc86710d22e9c6ac871c996b179c2f58736996711040858718a17b0eec85e4ba997521cca88ccda5223140e62e59038a0ef144c83b501388221c6a5f7cbef0e35391672287309c6738cc3904fb39a3e3eca7cec37d1f39332e1be8ccaa1fb01dc87e4c1398261c7288ac6512229354e1608d529e833d0438c4df98d7a37e277dca7314ea3bec5374efd86563342698ca6114ba29dc5398a93179137362f28dcc9dd34474774872897df0f047dd4ddb8c7e1c9c1138fae9e7b0b8c79e8dda998712d46edc1390e413e86398863f1ccd32866d28ca09d9f39d436c4bd9886a43b2626c65b0ca20b8a650ce750dba364a723c1a521861c7a6c9c7331d1e364a5d9cfc502ee059271bc9931f4a26525f6c0b717da02fa855cda5062e373a605cc0b054a416a6f5c2c51bd5340e08280fd1bf63bbc6f5c2bf1bd53bee536911f1df52f265478d891792340a863cdb321d5340e8168d03157e3b42788cc411e2142266c48ed1157e2f267b98d8717ca2a22712c6351b39389e081810b08dd431662f8cd2a0af415c38e4cbf8e3e1af47f84e518e6239447fe4bd397a61cc268acd150e6132ee65d8cbf1d7d410e398825320852fae7fe8beb1f893a1e7cd8e489ba337445fe8eec9a231ccc17e813f027a34446668be71ba13cfe79f843b0e3a1ccc17e81b10ca6193c74382ef1a8209441938ec905520a9c150872706ea431469c846aa18b10ec39986510cb604f46fd90c51c4d3a1e79f871d0e660bf40d886510cae1ca432d86530c9e3a1c7c88e251cc634cc09f813d199a092c5e4871d05fa06c48448dfb1e9e1c9c1ba90c71d9218fc73050c7887611aa743c71d0e660bf40d886510c9e194c32d86570e523e6c79f8e87218e10ec5fe8d970e561c7439982fd036242ac68882a105da39141938e5104a63f843938e3706ea2eca855c72b0e3a0bf40d88d431cc634cc85582a105da39141938e5104a602a405280ad1fc21c9c7238e37176718fc5d950ab8e3a0bf40d890891bf6338c8558727194236bc68a50ab86ea42aa743c43b0e3a1ccc17e81b11cae39d4743872b0db23aa462690891ba2344469c8ce31cc62f6479586a521d60dd46504bd984a602a405280ad0e4e391c855cf9508d5313617e82a11c8a0c9c35282530e4e0dd45d98e3718993a1e38e873305fa3e44731813f027a33346e8824b17930a8417683269e7f1c6479f807b0ca2195c3948f8d0cb61c7439981b11aa6422417e8f9b0ca6193c5e48eed1ba239d45fe8e8721562f5c5ec82ef03ce3504128872b1d9e0c9c2e28fa105361b646688c270e523ebc7ef82250bda17947ff8d1b1bfd42ae38e8f911c4a398c699813f21d633341c090aa9d0f3e3438e82fd1d9218fc7548fc497931c6438e8ce3027a04047ca8d391a8643ac5e483811c393cfe328865b0e3a1ccc0d886570e521c646a982fd1f36194c3278f3f1d0e0bac1718dfb02723e34671837d1f2a376a743c71d0e6606c46a9908905fa0884393837d1d0e338c09e8f951a7243aa743c71d0e660bf411087271d0e08940d88d5321123bb46fd8e7505d204e46618ea91f89330e393837d0c7e3a748758fa91986367279fc6510cb6) (q (ReplayFast.packedGroup 6 0x14347d18bc1201e1c7c6708bab0292033c6e6816b07963fe2830d0190e55316e6e290190e55401e80386570e51401e80b8c07200e076474884ab0a79401e80b81c51986347c6c8871b198e3aa4603853d21fa401c62d81351986357c21a9060a00f194c09a8cc309360e5438c8f8d21ce43446d986e31e7d316e6e19125016d418632990ed20c236cc65b871d08ce329462d506188d211c421d8f9520c142de85b871ea02f12ac6c74d5b814a398a7bdc71b18fe320c1dc8eb8980f301c3954f4da07635bc6c38e43137a254448e8f83226624d44a68d8113723d947ac8cfb1ae23d8c6788d7d136a3d9c7a38cf914ce3d7488f8f4d1e063dec7bb8efb14c644ac7b78f791c1627146ad892a980f301c2559016980f12ac6038f3f0e561c546c74c078956301c287871f034a401a603c7051a3e301c38f81a52009301e38290c298831c7c2d98e550b7a310475c4c25984a301c66851458e3e3c2466786c3200133fe7fb8f82a02f1c546c790172121447e533911e9d7b3af438e4be5834a41ca66fc721034a409a7e7c73105623f3a7a5c6350d6e3d2c33d8f3e9eaf1ccc5d19139225532366d3858305c53b5e1548ed69ed7040c0935007a00e363a602cc051c1144d65468e09226a3c0c7b58f79161e3dbc6468f56994f33cc653502d929a44cc49a4c9999323fa2646cc8d19e62a227cbc2531f2d341e7be8f7b138e3c0c7668d06a2873bec48e9142976f2edc38e4e078e261cac2c18fae9b2336443954d8b88d2119c21e8c50982f3ff460b8f2a97472e8c6c54f739ee6362a606cc0d1b153b6676c8d8a974b2e946c54f4989aa328c6d94ca7951e3bca721c9511c85361e48e8d6c97f3092c5fc4d959b2a1cc27ccc2531f313bce7798d869b23364438a8f9b0e4144868078eeca03340f480c4ba199a20a7417550c98e3a43246694e8397ba39347415047986a1ca26c2cda71c693ba62558d8e99e733cc7744d4981fa35225d1cba30e653be68328cd11da2348a847ca85041a2a0a73ece7d0e6136466c8908ea0a336cc8284bf18e6218d45f84d879b0e3dac5878f57191a3be46c250199b4e3eba81ed03d2031393e7d18ce11b993d463988e671b8238826c1cdfb1b0633426c8c4ab1b21360e14e82e4a25333347268e809a231c7439982fd1a523cac7228e491a2233340b28d43177e3742724c25105de3caa61acc350e3136466c88e491b1d3dfe68f8ec90d4a3f127b5cf6b1efd36166c291289c87390c6c14d199a323d4279cce431ea135b66b689389ae735b449b4c09981224da6b5cd6b1ae536266c48f389b0f361c7274d839b06411a7a8cf51208d36066c08ba09c1f383c5d05009a0123efa87cc65321f132960a78ca4a127172c8494c07980e4482723c7031c8d328e6518ca69a833504398511d9b4e1622761cec30e6138a668f8e28a0f741ec3984d4f9a3e353a741c72714de3a0c88e4dd5936a24cc6ea511f94f6447c5374f73951a3dcc7278a911e923ce47038b492059413e7a48f3899f733ec827508994e64222768cfb11da13d0e39585c71b7144b657e8aff0bee17c439b5141929a45048964d07a2663822760cec11a0e3d0a71dce3b209d2ede04c8bb6a06f40dc33c51098b7a44227b4cf6919be2f945484e818e522a6c7404d9f8e5617bc2bf8d9e9af7438c667886707be21a26eac94d1af93bfe77f8a8f1baa3ce47b98d7aa1273ca42e29092a25b1c7c4f690751eee44b271dcf5919f545068a08f7c9abf119c2388cb7189136462558d9099ef35ac67b8d5f1c7638245318cfe9deb0dd42334eff9e9236245f28a8c986b010c61a4d299a521c726bbc5b720d9423e84787209adf35bc6bb50f98c9e1b5487c4e81a1b23b42780ce4d19ca4152816cdd9151240b47808f4522523a0476c8f5716ee440c77f4c41988231148054cffa26e44aa77fceff19fe3bd2602cc051abd450e7bb89331efa25348a0cd7d136944de89b8f6ea1bf219c434809d21bd3dc66b28d6f1aee2474499894d1ee225146af84fd1ad6226c7c1513f8e5636d4868513d9b6a434289dcdc105d1437e433886921c642bc86f51399c9a338482a51379e063de289acf731c9d356e1548d5aa26735ac6af51319792333a743c6d91afe3f7a67eccfd01d23a1c67e4bcb895632a27b0cf6119f133f6390872b0e2a12ac6c7512d9c1233dc7818e3b1ef2298c7b7912c99531c2c65450f18e661c0c8784d7b9c9e44a46bd8eff19f9403e8078bcb1cbd44be67b8e3b14c644aa896ca7d2255358e38c8f811ac6003c0098734a25733cc53c8ee921132a4c8444f539ea61c62829c71d20a6333a844ccdf2111401e3d0900699ff2c3c67f4fcb854e1cc2646cf0122512e8e5d18ed8a24f3d1c67cccf9224d41d64a2907512852f263938a6d18562f226becd7d1919425e7a38f7719f233dc8939096980b3e0c6b54bff97fe30146c94d5b85fa39827aaceed05f2334277dccf71c75425e71d8ed0a0bb417444c4e379c6e425a774cee91df535de46e8d769bb337647aa4bbb9bb22eea80fce371bb2407a757ce3711ba3ba47574e0b9c6e23747054d7591ba35d26b5c8dd1ad53dae6ec8f6a99e73ba46794f4d91ba3d32708ce3711ba3842678cee919e13c0e71b8f029ae335c471b8d5a99b338dc6b88cd8991b38dc4ce4e3b9dd22932894cdd91579346668c89549adb) (ReplayFast.packedGroup 6 0x3ebc7de8c530afe30cc39b4cad88ce32b42384e999b221c6c1ca87190cae1ca41c983911f5e3f7c62c8c731d32379c39b8f8d0c7e33aa6f3c5171e7d3a661ca871907260e4476590e71f1931762378c5d1ce12f8666181cb039e071473581350ca204dc0998c0717c2364438d86570e521cc474e87270442347c387853d21f643f466386d91cbe41bc6e0871903be1cac73e85cb1d323b246d78de71b9e0bac8348ce317aa1b746508eed0e662fcc7ef8c111bbe09f47728e1c97c3364438d86570e521cc487d8be11a4201ec38c83951ab92f866c887310e1e347c05b80bf207a2f8469290091fbe373c6ed86e9192e331c36c8733222237046508c931f4630445ce50fb9b86439487d8d5ea18b119c2388cb721893b167c687289cd7072c7358ec498df31d46374e6b980e41ca762c1cf03961cc4387843b086a1c6487686351d8a347c8394ec58e62399c849872a97ff1c6c6cc90c11a423fe2742ce29198d349681e8d249c97298c7254bc18e3e147465f5121895637b2724ce490e61417663e905c9cbf39d436c4df587ce40f46908df49d1f1c7c747852c9d07370c1c14d4b9f4a352a6a6c7290e3207b46a64d119a221cc2803c077200d2f5e5eb8e82992718f46494f4989ae3d227aacf550e653a5674a8730a20f12ac8834ee99dd21c82855d03d215531967cd8c649abb36447dd505d99024172746c73104a63a32703cecd1b0d44d67868fb122693c2e7ff8fad17ea3c2a701c3e31ff1417682e909b0e353c5687081ad1e2933f61e08cfd0e3540f681e872a9c430a9c6d38fa78cca3712816cdd71ece271c4da8ecd205a35f277ecef10e3937566b58dd51a0d3f46399900d1fa20be477e50ad8e4206c47e34f4b887232cc21d8719086a1cac3278d9d1b5e01ec0b286571e961ca42e28f8c9e971c3468f90ef1e953b3e76790269e5312ac794853d0e2a1caa794cf291b221c6c2988135215a1cc481087290e563e9c7dd90fd072a1c6408190410e4e17146e08e211f42380c33581a50e3e42947844f29a15a1cc4255870f1b1d42b625590ad1b1e1c5439550ad980e364481087290a6204d438d82a90e563eec1ca87191f1a42b47fe8f292032381c6e250ad8e5642b42e28d5c9cb339643944c518e561c547d7500f9ede38447cf89eea22f347c6038dce9ddf1c6c1cc908098171cac38b8d912101450e5368d711c3633c46b98e43137a38647ac8cfb2036254470789b91bae3d1c67c911f1ed2334c73691431a6137ae6f58c0b1ddd345e6678c9f993a327c6e54d479b820ba287ac4ab0cfe1c7433686690cd619f433d90f51a3e1c3c6a38d171b1d351e33f871d1b4a19a4335867d0cf643d409d870f1a8e350c0908da50cda1c7409d870f1a8e350c34c86691a3e364438d9117072a1c648078e2702123142807c13b00f6059288bc71d0cda1c3c34c86691a3e445c68b8d8ea1eb364438d871f0a1e372435e90f4a22f32cc38e8da50276351c6a18cc92201450638d8e391f7541d62da85bf21a9433e86787329da31ca454d8ed09b371c7c6cd90752266450284dc89b213622626eec66b0db142265328a5d14f6422260fc73105fa0b8c80c8e609c9729e453b8dfd14b938be395871b0b020e6478f500b99223ae281fc731049640fa803c71b1a4201ec8034bdf9d4e36f47d74cf78e3e3e7c7738cf6a25f3e940b44d318e4e29b484f8d30980b40ec6b78d7312a2383c48e8933129a35f44dd8dd71ece27144db8f03174e301267bc9ed207635bc6b98e4312a2383c4df891d126625346be89bb1eca3d6467d8cd91eb633c44da8f671e8e33e45338f5d223e1c744e38ba71c6e3e0c67b4dd99bb22e8a767cd1f1d9d3dd67b78f75225d448e1dc9122a277327424c8deea10b1cc4733904b9bb63c72644cfa5096e05926a7cc7d1d7134266848162a06f40dc6a74bc58a1e1c1429e50c7887a431a656ccb7093a33246568f189e5b1d240b34bd197a20dbc7964d939e4233340a48164980f301c38a872a9d530cc417550078e320e547dd4f0f8e3201ec78750178e360f0c7dd4e139c261c6a603cc071b221c6c80b8651200e073c3958ea91b82364c6828dc51b4e3f8c6488c9b178a394c7fc8fbd0e3234846fb8c892096195c24b8c450e523e34842913b17be1c7c7da900aa277405c80381cf0ca21cac6c8871b1b2644ec6e08d05178a394c38c8fbd0cae1ca47fc8ea91b8a369c644904b1f1a421460c8da5188a3f8c64d8dbb1cea071c60382ed1c5e34ac66887331c96307c37185ef0be63b4c7898bfb1fdd2f166c8871b1d52405c3289007039e364c73a8dc1038e301c17782ed178a13fc6ee9117201e397c717873309563a8c29e4ddd8e56194480b8dc1200e073c6c98d050b7a1c9c71886570e512f166c8871b0e563aa480b8651200e073c6c98dc51b4e3f8c64d8c911b82341438f84f309fa3c246208c890e4e3eec71883990e5144261e391089b271cac153872721a20c3c80b9007038e12ac6c9853ca00f401c1888319202e19446038d910e360bbc1768d1f1d52331c6e08e7518b6330c09a81c50ca64184175853d178a144c2868db31dda377438f912117823a140a18bff1ca63fe47de8ccd1d8a346c7358470978b39d480b8c0705da1c7479f9077194a143c5e24d939b221c6c7548e75202e301c17782ed0dc61ccc79f8d931dda))) (q (ReplayFast.packedGroup 6 0xee47744c4d878e3ba2628c3bf1dd13b161e28ee89b5f0fbc7744e8587f23ba26c5c3fb1dd140e61f98ee89cf7364473d4fbd9b223ef274ecd911f7530a661490b29aef3ba439583c3077235dc8914d4f9b2232046a74bcf9b222f3a68ecd1d1dd136fe0e1833b1b7d3b5672a8ed49d2b391c79f4d938202364a682cee907d20efc38c82a704a6341466181351d2a3a746598435207238940df871d05fa0c9c176814f1a86362c3548e851b5d3a7632b8e9d1d8940e67748e951a0a04d466183e919fa34840b58db71c4a1c740d88ca50e561c3436c4e9584a60a9c1f18d151d2a369438e90391fd2111422890eca0733ba415382531d2a1c7468a8da52086341409a8cc307d20f8c1df8d211f4a40e40d281590e3e411c3cd8d5f1fea116432790c6a0733ba467e825320860bb483d83bf0e3234840b586510202195c6fd8cd10e520afc7a74d0587d60a9c3288dc11f363412823cee91a360e648234f6b826a3daa82ad0550e55448689090390e62172c3955039a242301c81c872aa24344846288c07189931462558c511b4e19445f78bcb196637b46d18dc497df2f2c5f78ded222a1cc486b81cd0162059c6288da70cca36445e18cb31bda12ac775906f0a7a195c39387191d461ca408487331bf6349c6c150d7a1ae194485250d79bda435a852cee90e622f2c6598ded222a069438f90a509562f14775905f0cae37cc39987270e520e546e090ed0e3233ac84190f697972f2c39550a59bda37048424bcb9b222f2c3988ded214a357468d911707da344c3358f50989b347c6f68f50a22f36441b9837d0e321c9c03d8c3520421ca2852cc511dd20f0c1dc8bcb1b4e429468f8e87222d429677483c31a422fbc6f68d09181642947648c4c97972fbc6038bcb0e3e06948034bcba20e2f2c79f5115a22a1cc4154912109561cc4603853d1d222f4c7e280b51f6a42445f05115a22a194415490091b89445688a8ec90c7a376c6e250099b4e314288acc691ccd2fbe6c88cfd20421ca45f7866d0e6219d488a8d13224a0fb25f7cd91095644546f68cfd17de1944663849b1b82194c2698f29218a0df4393900919560b8a88ad1150e62172c3955115980e40e43954d03a07a347c15486a71ff937b66618e6b1bd9311e0c78ff0989f313c62390569a5f34bc3934e01980e05b25ffcd9111653ba66c8871a9b5b3e047604bf18c722fc46d687369cd340f42e580b697c72f8c7344bf188ee11cc6d74d4987aa3fd26f5c5850afe3902803d00702c52f7e39985ef19713a4e0d28e930e923bc26cccda505fa3fca605c71f1b221c6c7848eb92246348436181651f4a2fa25e2c4ab17894486890872098d331a46058721034a1cac6cc81c917bd44367ef8dbb1a252f7e33690fd0e42195c39487a91a3e3704328910b0e4e17145ef8faf221a369c3998deb19c635248768bf10e39366639590fd18d2302c39081a50cae1ca43d48d991b8204d43288c1d0e4e44343998fc921c206c438e90f917be2fc2886c6d51b221c6c38f866b0f523f7c83685e907e6443475c4c0b98d21ea460581a51dd1302e3368d9121fa1ea4255853d18d2195c3948d1f0e3e441c287871d0e6635243958c0b039a2ffc09a86511bd6369c7d74c0b8f523ba2634c7a918d212ac6058e6b1b1d302e634866d1b221c6c68f90250e320e5432b87290f52302c87e8d5d1b4e38040b38651020a03f468191150e6634ac75190f51b8e42f2634c66d1b221c6c68f90250e320e543d48721026a194487e90811b8238046d3812505c536066c08ee71299378e6f180b69dff33cc77f4c8d9b823232705c9351d9a44ca7bac72b0b0238d26f9ccaf1be535d666184ab1f9135b668c903b1ade3e0c6b58d6d12a2383c4df8d75126a25346be89bb1eca3d6467d8cd91eb633c47048f03136e3d9c7a38cf914ce3d7488f8dd51eea35d47048f031ef2382c76689c69bcf18dc5ec500f834a1c7c8838f3e9a17342c8998e091e063de48074cad8e3e1af424b9000a0133b241538e669d333e2c7df4be197c2076260ec13522152f867358fbe9e3312746648f189cd739ac38a872a9cd739ac66181cf1b22195c3948be1026a07140e58c1d1d321cac83790390e3240247c64e999b223a648218727201240f47988ccb08cd40268738d910e361cac80490d118b231442bf85851e26439c8048c6d0e5612746568c2d1bcd3a6638d90fb0e5643f480480b7207a094c74c8727093a32b4873837b06de31a46f34c1d9cd6330c32881cf17c204d40e281cb0e561cc46c886570e52402460e849d199232b47dd8fbd1b82194c6358df5186613c482f8c4921da3cec873846f19c63b246ed82eb1bca1c641b583711fbe32d48884de59d921c9c0ef8ceb009237946498c1b0e6633447518c20983b364438d90090e62195c1ca87192126307487e90fb016e40646e080bf17da02dc39887192126346c72e8f0b0e4e3e8431f8d2d1c023fcc8228ea3020236940848dd09e171c6468d872903be3c2c75d4c1da0be0e5438c8d1b0e62195c3948e9d0e4e32ac0ef8dc11ffe33ac60e8c231cea309c8768ce31cb62e8260ec7311cfa331c36c8dcf19261b743994c238e623a743938ceb20be1b548768ce31cb60bac7648ff31b4a43d46cb4e5b9cb6308c6fd871d19a21ccc60e8c1920ed33ae1518f329c5738ac6ef4de7a012) (q (ReplayFast.packedGroup 6 0x357c86b8719207a195c39487031fbe3e342f98ea0996f32dc8764ffb996e1114876502b999a335c8154ebf8e663afc3d38ffaa0231c7c09d81a91de240448468be29bd3116c3958de90c7e18e465b845908ba117c7648dc10cae193c7128c6521da34cc63087270e52088438e8f1921f6346c6b48fff1cfe41a45fa824f1f2238aa62bc72b08963b2c62b8d569c47388c7204f1b9b163f9a829cbef222a414a71fce3f0e4132a657f8afd04ee1cac88187329e231c7c7848ccf1e223f9a787c43b1e1d3f463958fd10cae1ca43288c0719523c6c6e084ab1f42363c60e87269fa3301c3988c6919531cac6548c071f421c9c7e887171c5e42147f68dc10cae1ca41108f1d1ce21b7436c4ca989563f446f48717210a32a438f8e2f1a3e3a8c0d2900b21fa059a842d0850cae1ca2842cfd10e2e12ac6f490851a3e43f465791211fda38bc75687191d221c74883871f0c9e2f946d98d789d231c5c2558de90e66347c87e8c071fda37047498f350e3e3a440e690930ca21b543358fdf2012412c7f98c9705ce3c246fd8be90212429a748cd1f095637a4749871f0e2e1ccc87e8f351c5e3a447f68dc11a161b548038be9021243046fd904b1b323ebc6cb8da70cca3aaa756d0d708763ab47298cc9093a1c9c2788f1f0e3e436c0d28efca10b12ac7e88c070e2e3fb46e08fa10e4e421438c90d7087631743948f1f213239c46608c48a10b421432b8728a10b12ac7e88de9180e1c5c7f68dc1210a424c0e6807b207a3e848908e2f1d2231647398fd7221e2f62739c71d0e4e1ccc62c8d2f1ce60a8c67a8dfb0ca243da890c4ab1fa2301c38b91211fda38bc6e0843920163e84842903d0b6a3b1438c8c5d0e5235e462c8c6d08ce3f5c7388c2d1982354434b9031206614bc61b8e829d8b435c7629012986f30dc82f8e8f1c2a37dc7dd4c5d9dd6317483e8eee9af33f4438b8fed1b8212ac23790e718b240f48254fd1980e1cc27d0c7310e2e3e8278dcc070e1e1cc2779cb0b1de542d686b90b49c5f12ac29e4c599d9234ba78fcec90c7a08846e24f2f8e660bf4797500f9c123b048994bc58d861b62603c72b0e2a301a5e6cbcd1c393b862338ee119663422603cc07095614f2603cfed180e42445e2900e9fdb330c7358d8e980f301c87e8fed200e059c6598bc31d463c7c3948c590e4e3e347748e2e98b31ccc39584ab1d22301c8688c591d4e40f48438f310b8a2f4c7fe8f1b1f0e417c852846f05421c7c38e8dfb1d9617c47e84ea79f5e3a9c6d38d789e3f1cac7758e2f0e4e43442c090871f5d38be6039043054e42046d38fa69fdb3fb43948eeb1c5e3c7c71087269fdb1cac5e78719212243f47c68d5321a23fb479482a90082040c5e58ded1ed638046da8bc70e66194482d4fed979e1c647c684391fda42442558cc7178a3cfc3298fb69dab362c81c90c11da92f1660384ab21fa42445e2853d0e3e3a8c0d281671fda2f3c36c86570e321b8c39490d11f19402e7f6866d0e61410686b871900f6040c8204d618cf619f46b04fed89a2349c33a84d11d3a1b5c8488fed034a054438f900b09321b5c38f864f1b5e19cc5e7871909a23a7475987292122132c6e086d50ca2125c6de8ff11aa63a3487091191b6634cc7898ebd18ea31cc75a4fed8ce6134436b8fed095614f46298f29197e3a3438e864f1b6532fe25586d70a7a2f3c38c84d11d3a3acc39490911e523e3474684d91d433c4c7508f3e9fdb19cc5e7871909a23a7475987290dae42442658fed093232fc6c68e8d0c9e36cc79f8f8d21a23a8462a8f12997f43840d881a9092e32fc3994e8d8cda133c68f846f21ce3b2474687269fdb19cc33a84d11d3a1b5c84884cb099e347c38e864f093236cc7f68d13207a340c7148eda9fdb3fb47f490e11c5a363423750918e4212ac6c74fbb9cf613c424e4ee9a1ae1c62685cd1f099644be8978fa51e5938fe0d28e3e97ff2ffc6858ee89bd737ac7744d919b223eea6b6cbff1ad944366c8910c9c172ffc70550fba1f63ba26eacbff1ba9380e6c88e02a28336448a0502d97fe40b278acf151dd1366e5ff8d9aa0eb364483a4eef9b223bba891d1231dd144268848ee89ef736447bd50179b22405a7a6cbff1e9931066c88c409ff336447fc4e139b22384a89dcd912275402e6c8900aa16f42dc7744c0597fe30128a2d1451dd13ae66c88eb899ef2ffc67b8ee8a137426c7744e2f9b2238ba683cbff1a0d44ce5ff91329ad72ffc6b54d6f97fe35ba7b8cbff1ee140866c890209b6f36dc7745041a0823ba2759cd911d6543a68748ee89f6b36447dd4f519b223eea6b0cd611dd142066c89080a0df36448374d699ad23ba25edcbdb1dd143566c890d49f9b36447e651179b223ae2689cd911a2535766c88fba9e273c4c7745023a0463ba27cfcf9f1dd12fa66c88be8a10f364484351119b2244425decd91177943366c890cca16b364485a509da13a3ba2865d0cb1dd1420e6c8906ea18343047744eaf97fe3aba708cbff1c21404e6c890129e3f364478f4f099e123ba2729cd911ca538f66c88e3c9c8339047744e399c723ba270acd911c2937be6c88dee9bff36446ff4df79bee3ba282fc3931dd142961c88ee89a4f36447fc4d379a6e3ba27f3cd911fcd3bae1cc8ee8a1af0e54774511587863ba26f6c3cb1dd12f2e1de8ee897df) (ReplayFast.packedGroup 6 0x408c2e0906f222a405c7c7905f0936374c38e8e951d31374e6e98d4d1fbe3ebc8178c730b1a4472811c72b21ce1cc460387210ca2256c09a892b2162331c3298e6d18123ce466c8e5f19ca31f463d8133026e28945b3865715361ca45ba8881204e337c0df8e471d2a1c7c4f687331db22e8c8118f9f1dce3d146b78951180a24747078f47126626fc67c894d1eb635f467889bb1eca3d6467d911f14ce3d747b48df7135a2f5c4e28ba71e5e3e2472b82fd1f06092c12982ed1dda37543938a6d1616338c7bb910921da3bec38c909f1a62392c8948a5d15fe3a2c539827d007631625ebd0e70e62301c3908651216231ec63e872b1cbe409c74a8cdf0e3e37dc4d68a2513da3e7c09a892b1102331c3298e6d12b63b9c6028f4719f2302479c89511c1e26fc8118d6f123a24cc4a68d7d13763d947ac8cfb223e33647ad8cf114ce3d747b48b6716ea391c76c8f4517461ccc0df8ce5026604dc32b8a9b0e522c2c71b8efb1c962a4c8278bd722121c646a9807b1f2e29b47268ed12286338c7aa4e4d980a3d1c67c8e4b195239346ac91051c223abc6534bd78e62301c51289ed0e3e3e7c4408ee7180a3d1c67c8e371df6298c6048f3912a2383c4df894d1afa26ec7b28f5919f6447c66c8f5b19e2299c7ae8f6916ce1c9c5eb8253215d37de21c8df71e0d42be4f68c091e721c7c77389511c1e26fc4a68d7d13763d947ac8cfb19b23d6c6788f9f110230147a38cf914ce3d7488f8a9b0e5238dc77d8e4b225242bc0398f83017a44cc04490151c1244dc7b94c4b8e42069462550b1a1ce1cc46038721026a330c32b87290db2397c663865321620724813912521061c647c690d1193642746d98f171bce43aa858cb0b0e56439c3988c070e42194466386531cbe1b6409a892b12b628945b38cc30cae1ca45ba90b10e3e27b47cf8ee70d7a316c83d903b0e663b6479f8719207a09441298d6f1e8a3e347ef91391c9e42fc72b89ad138a450c21a8dd2a163194c603872119be06946258e33224a3efc38e873321623c5c6bb849b1b2141ee585872b21ce1cc460387210ca2256c09a892b198e194c7368c091e72336472f86d921fa28945b38cc30cae2a6c3948b751f3e3b9c5e286bd18b640ec4a887331db23cfc38c8d6f1c1e38cc83d8f451b663e3448e89bf13da332c86890bf12663d6c4d6894d19e226e46be8f65136a3d647b38cfb1e8e33e45338f5d1906445c6678bbd1886311424d849708ce3f6c7ca4c83a23e1c647c68d53180e1c843998e33169228946418c2b0bda41545308e57138a38dc77d8ef9179204047cc90471a0a3d4262dd0d70876394c27e849ca13b1cac60387210e3a3cfc74a8c290bd235dc84e8d269af735ec5d3871ca1cf19448738c5b19861cac73585cb1c4a428c31a8bd92121428e73386b721463cfa712c64f0ca6389487d90ef20a139ae72f864f0ca6439c7358c5b1986409c0e48f711c4a36cc87d90511b421a1481e86b6a1f711848484f71a1ce39ac512872b1cbe316c8138e9519be27b4329864f1cda24ac440871f1dce256c7cf8c051e8e33e44e386d90e3a2e9c7b88d7d1f0644cc7048f03136e3df47bb8efb1c96302479c8d651ade247449989531c1e26fc70c8f5919f633647b18cf114ce3d7488f8b6516ea391c5d1873303922c2c09981370cae2a6c39490fb135a33dc7bc8afd15fe32a47b7827904fa3c846798dd91d62025405f80bd173642ac70650fba1ce1cac72f8e6b204e072462d8cc30872057484890fb1cd2399a62cceb11bb1316e09a90e6a083271c0bc89c4a1cf3f443905137a26e33ca79ec73305fa3cd46e84eeb9dd63ef2872cec91b82195c328872921ca088479e90e69bdf3d446f78d8b1aed439e8739040a1cb194476487270c7e3ff48728cc318b5439632787270c6e367482050e788761c6432b8bd90e5218d431b8f8d0e6141068488ffb1d9219447fe90410e4e439c09a8c5aa0833b24848873104a63ff2848cdc10cae424431e863f0e4e3fec394904108e204d48855041a0821ca431f90910c7218d48728c591fa23fec76490271cbe43b476786a31a5e1c6474e837106d60d546908d2d1fbe3ef47d78fa518aa31cc5f88fda9d9f3f4484886390c6a439462c90271cea377472f86990cda3b3c7fd903d1d3a34846968fa5186a3efc7028fdf193a36ec7f48ef1209130d673a90e121a531660d29048a0831ca4872863d0c7e1c9c8488ffb208211c41f48d90a08304d488550e58c7e1c9c86b87191dd61ca40ef863d0442417c8528d1b1fa218d48488ffb21ca01ec8208c59186a3eb4238872b207a042465b83e906da3f7c7d78d2718e6315464e911d17e2162c8148dc121da193c72c8fff17ea377c6708bb5002e10147ed84f909da377464990ca996f3bac394822121ae1c640ef8d1b207a01ec7d68cb71b8239647ff8bf51bbe2ec485481c91d3532de86b87191dd632dc81380171bbe30045fb8dc11d4932de86b8719204e397c68590ed092e3f6a7fdcffb0e3a37a43988ec9196e11246c78fc51efe301c3908c651f36350c65286d89b1f37a43988ffb0e3a0bf439986510cae1ca46e0845b0e561c0c6c78c65196e338c7648e291cbe1b648618c071d2a2fec8138ed320de1c646a98c251e9e0bac39385c71b0938a622d872b0e06363c6f487311ff6116422e845f1c52)))) (q (q (ReplayFast.packedGroup 6 0x6946b386570e5233a47098e530e32042408186511d8219a4352864f09323ae48458e27218a368c6328d39062e3e72760cb0b0cae385472f813f1fa21c8469a8d1f17ba37c40b28d8b1ca61c640848f351ace3cdc6688b4916ce28947f381a513da26b44ad8ee71a3226f482e903b1ade040c4958d73220a3b046b5906312a636044dc8f651eb233ec8168f4719f237547bb8efb1ae23d6c6788f5d19662dd46428c7d20aa3b4460682fd03623dfc7618d750e4e3e4c2334df199d2348466b8ee91be138567e88d6705de385438c90d71a6e384c38f4d378e4206947788d211d3938566b382ef1fa21c84749871f1c2a359c7e8872105de3a4c38f86c31b1634dc69d8f3e9a6f3f443908d6705de3a4c38f8d8b21ae28944f689ad1ae2256c7738d19137a3d6c67886c30ca22d245ba905d207635bc329864f092e39b487f90bb1a6e361c48e89c712a238647078f59137233ec6eb8f5d1e8e33e477c8da916ce3d146a08ba49b53359c81b8da89cbf3f443908ce9199a397c38c8bb7036206a487087330e3e362c6568d9a9cbf3f4439090d71b361c7c0d28e9d1a42397c69a4bb79fa21c845db871f1d26347c69a4bb79ace3f443908d8b0d8634d468f8e931b36125c87f90bb176d366e6c58fbc9d731c7c6c58be89acf3f443908d670e3e1cac75c8d1f0e621c348584eb9834a43f47784d6796ca1cc46c58d670e662e943638b75198e3d1468f8eb91fce3e9409d8be89d733f4439987210d8e362c0d28eb91f4a2fa275ccfd1144a26b44ad8ee720ba40ec6b7864f0e66331c3348e6d1b0e254470789b91d7214744e38dd70e4206944f68f4719f2347c68c89bd1ae23d947b18cf11ebe33ec7ae891d0ca22d2470990d7092e34dc77cc71914ce3f44512895b135a195c54d8729190a31f482a905d161601ec0b28f350212040c601892b1a4624cc71b8efb1df233b48768d9b18ce36b275cc733198e347c7e887210d8e362c85c8fe7034a32b47094fe782ce05a469087491dd23f9a6b3cfd11ace1c840d28c7d19023ae46908ef11a3e34d26b3cd67092e384a6d4c72b0e0e36a26b3c6c31fa2362c87f900321761c843988d351a3e1ea4334864f1ace43946cc8d8b190a31f46a78e531f7a1c646a28499079e34346a58c5f1c4d36666598fd10e4206c46c58d4f1ca63ef438c84990212040c7138d3908ce0f9c6cc4d6798fa32040b28d21222d31be1b58c6e998f1c048584df19b163f9a662c043198a37c2861c66d2161397e68f8ef09bab24ac6ea5063926624d449590632265439e6a08ccc9bfb3f447e3501ba01626b269acf9b216140de35386ab216132c665890371a6938763618e13092243fa6a4c71d1d96352439b4ffb9ff611c25d6c93312a53f766c58fdc9b57330c2558daa97732ee45d68e1c9ebb3d7480d8dfd14c942c6858872aa04736cc1be90eaa163195c39490b12046439c3988dc10ca238c4393864f0ca63f4472f90c30e66391c7e390271e46331c1be8d6720f20b8a861c6530c9e408c87387311fa242c471f871f21863cfc6d98bc51cbe195c3948dc10ca238c4393906118520bf472b8e451dda434460f813d0bda09dc13c8ec90552444438c810119ae3e8c7278e3d05de05927d1d0d10bda444438c8ce51f46005470e8dc321d541865858fd1144a408c8738731216238fc4f6895b0e3e3b9c68c8cd90c9e194c7368f9f207635bc6c389511c1e26fc7ad8cf1123a2d9c5ba90c31db23d1432b87291b8219447188a6d0e4e2a6c4e28e191eb233ec80d90611ace41c4173892b05a637ec4998ce3129a43b46be909f137629946eb8a7b1e8e3da467c8a6114ee324463f91090e323d4c03d81011d8244cc7048f03136e3df47bb8efb1a62297457e8aff1e0229cc13e833d002a37647e48e1d01d600ec7584c91a1ce2d9c5ba90230e623f448588e3f0e3e430c76c8f451e7e2f144f686570e5237043288e310c9e194c512895b138a2c2c6d98f9f207635bc773872721a232448a189ad1c7a12dc64b8c9899232bf489c83391c91418658586530c9e408c87387311fa242c471f871f21863cfc6d9865116ce2dd45d18bc51dce3e7c4f686570e52370471887271cda28944ad8da720c232447f18faf2222171c84385bd1caa220482f90a50936125c6bd91171c7a12f46208c43187e26b428d85191f023f6c7a690ed225a41341b78fd2a1cf439c6e090b11e3a19446e08fd1204642c473e8499202e3e3c0d2871f178a430c39982e305ce1cac16290750d6e399c79f8e170d0a335283ad0c120ea38148498718a02f39f424c872b0b961adc5de90171d0d39f632890230c9e194c6e08fd12162195c3948e7d0e3e430c39982e3182a0b9c162872b1c4a399c7388c7921823694393910b054643cc668871d216604f47e48e9709363812712d0230ca2370485886570e52359c79f8e311c4a343c3934e7da046194472f8dc11fa2337c39585cb1cfa428c6b38e249f1f397c8134cc79b4e088439587270b8e3eba873cda70cae1ca4110872b0e4e17147d750239fa21c8273dcd2100f63ba473d50b18e5642c48118e5f21ce1cc460387210392409c80b849b20be445469390830386194c66386d919ca194409a8cc30cae17047c78dd30e3a3cfc35e871f02762edc85b5023a162194c66386d921ce1cc460387210ca204d466186570e56) (q (ReplayFast.packedGroup 6 0x1cac38690191fbe3dec858913b0cd637146678c97180d37167648dc49b23314486b8d9099d333a462890d71b2133a6674872b2186410a674c719049233a482b824f205533a67499057225e33a46b780b50e3a415c7198fbf0e66438479f8eb69c9b330c1be8ffa981f3ff460b8c0e9e5b43848058d0b1fe206447968168987716ec33e8c069c3b050c08081689dd33ba470e4fd19fa230ea78acf151c3944368868e4c9bb33ba470e4d359a6a3872872d0e51c3938fe7e88e3e9d033a046ec4fc99fa23f22808d0111c393f1e7e88fc69ed73dac70e4c29985238726dfcdbf1c392ffe8868bfe9adb44346b64e939d26387289ad10d226942b67e890ac99bf3f4466f4cf7a21a33da5f2cbe51c393d5e7408f5697473a045d14efba21a3bea606ce811819391e7238e1c9f373e6c70e4e339fa238ca6f0cde11c393c8e7918e1c98cb319470e50e1a1c2387280fd10d203d446e7e8911aa04f3f448134f8b9f163872757d10d1d5d3d167408f449edf44347b74e6f9cde3872706ce0d1c39433e0d68e1c9bbb04cc70e503781d6387264fc0e71c393b860e48e1ca0af069470e4f2583523872625c1c11c3936ae0d88e1c9d7b3f447e34fc19fa23f027dfcfd11f7d39de09a8e1c979b2bf484b4ffb9ff6119a6e7c67f1b9d3dd681e8d6f1eea1c9a627cc4f0e653fce33f8c069a2f19fc6034c4f989e345a603cc071fe53f0e6038fc29b9f301c6e74ea785fa1cc27c6c29b0e61370e15487309c4709443984d6f84a61cc2678c2a10e61434e73a90d29e6f3cdc3984ceb858233aa658cc8b1961411e86b90469ec744347b18cf09eb744347ad8cf09c37443470d8cf09acb35946b7503ba07635ba7afd10d1ebd38ee8868e3a9ec344347b05127a21a449a5fbc70d1a3e42c2752cbf31d4a2fdc1a5500f8e561c0c8364ec7a1ae3b1a82ed10d1ede2ffc7bc8d7b1e0641748074fdd8bc23f7284bd10d212d2fe65fc8730a1cf40fc74f90e69a6f41cc2374e1f8cd6445a740cb65180e2d9a654cca91d013c6e6948ccca1871c34861510d9fa2289270ecfd10e413cfe3358cc69d971c3463490b09a031c3463490b099f71c048614f5f9ebe33ea5d6cd731e7226f470c8f65138e26e47668e0f123a2eb2829c49b1d39301e3958c070e1a1c8486190b11a3e1a7435286a70cd619a463490fd20a6059c6808fa518761ccc7658f3f0c9e36cc2378cc31c3a443478d4ecb827638fc38e8cc308de114422290ec98773e943958faf1fbe31cc85885f30bd217848368dff221a429482f8c3b0e3e04ec38e8ecb1c3d30ee35e8f091ef62fa40cc9026a0a71cac38690b10d4e3f7c3358c070e42069438f90530bd21af483691171e1243ae6228be8a0a71cac3868c070e42069438f864f216231a43538faf1fbe31cc33486a520a636cc8758c3b1a6e1c6421d8e5306d6388a69bc72b0e1a42c469b8c690d4a430c60387210c9e19a48298db321d6370c39986570e52072487e8d1f1f1a3a9c1ba8101179a0592753c72b0e1a42c43538ea71f19414e6038f3f0e413c5687081b11e2a414a69bc72b1a6e1c3463490b09a6f1cac3868d371cee301c3908ebd0e3e06946d58c4b1c663efc39990e11e4a42c468f8fe71a4e3e940c78d2120ae3b841f090269e4b3c9487087330e56327c62790a1206e377486750378daa1ada75ed0b10daa301c39090b10cd63af481c864f0cd240dc6d88db320da3cfa6d8cc070e4236c432b87291b8242c43358ebd1e12339c327869d1a3e40dc3288c85189634dc73b90eb1aaa42e40d88d75213211bc38c8f4b1b3a354c0a68fa5027a37ec7f88f4f0e4e0df473c85531e7a1bc47ec50b9a07241b43994ebd980e1c8432790b10cd21a746428c4b1a6e3af485c90e11aea3a6479f85232196397c2378d5521763d2a72fc72b21621a7460387211cbe400c85d8c5f1e9643b424e8cbd1a7a3c4a72fc4971f79432e6428c070e42312c858869d0cd2193c75e90b91a6e3a6479f90370de63f7a74cc4d91aaa43fa75ec6d5216142e63958d37180e1c8485c90011e96124c6e48d552202114465e8c651d7a3afa6d8cc851cee301c390872b1f7e36c487090b11d32347c33590cb21723f9a642cd37180e1c846428e5f21d6444c2378f4b1f4a370c38e90b10d3a19ac7f483e5017e378c1ef83dd1db9444e69b8c070e421c7472f90eb1b8632146ba90e12162444c34e866b097a3fd41f280bf016e2fb41ef808f04a2437272fc71d088a114485886690c9e334a642c71d00f61c6421d90d7190a114472f8df32161397e603872118ca35d2642cd37180e1c8438e807b0e32435c21d8d21213211ac6d58d7506e60dd46e190e121621c9c642869d04a619ac7fa80b907be435269bc6a50d5242c273bd0c30e1a1caa78dc7211f8e42b48708ede9903385438e4c858e3e32146408c7d1e3612448a24e1d8e3e362c70e4ed79dae1cc286fcba721be1c727e6d0d71f9944f6395870318fa321489e872a9cf3370c7c98e791ced385670a8d3720163ba269bcfd10e413ba67cd90b09c2b3f443908e150e3e3ba468f8d349dd31c847498ee91a6d385670a8e5f027e3f4439086c31a6a347c6c58bdd1c263f9c0e481a51ace195c3948c7d190a37043288f9b092e38c487f8727227e3cfa5eece151cbe04fc7e887210d8634d468f8bdd1be205946598d8b1fce) (ReplayFast.packedGroup 6 0x383c4df8f5b1eba3db43998bf9227204f47b6873320de3e6c8588d1f17f2415c4f6895b0e3e3b9c68c8cd91cee24ac7cf903b1ae6254470789bf1eb6406c5d68e3b1eba22047c38ecd180a35f47b0911f1eee3bec5318ec31c921cac58587271c8a44e46d58f2b21ca402c5df8189014a02a40b28f351aea32cc77a8718a2731ccc6d58e1522722dd476c8f451ba233343288ce122612efe7cd90b11a3e402c5df90fd02c93e1e7b687331a3e2fe4805871d1d4e36ac7c38fc51a8233c46e88d11027a356a6bed03b1d9a2474499894d1afa26d47be8d0719fe27127b6cf6d0e061caa7b6d0571bb2347c82187271eda414c3958f110de64342788c71f0d7a43442f085e91b6a3c4424b9034a0a73db46ec8d1f20ae1c7c82187271cee31ec63e8c87191e1cac38190e520a6349c6cf90d11bfe36bc37786f320be126424b8f1319ba11b41b78e409edb2dd45d28f451bb2347c82b871f0d7a410c393872b0e0643947b68df90a3a43e465d8bdf0d1632e475f90f10be6197c6438c8f19163f541b791409edb415c4f6871f1f3e40ec4ad8e771256376480d8bad1c763b9c83788810e56193c3298e6d180a449c88f891d1266195c54d872922062c2c68f8651208629b45a4871d138e33dc5d38e371a463bec6018f6d1c963ccc7a08a9317fe3abc77f4d418e3a35047538f1aa0df41bc68f8dd8a0df41bc6288ebd19863d0c674872706fa39dc5d78ffa98a33d0c628871919d21c9c833871d1c2a2fbc744912319fa34841be906f21c23c947c5871f1bb2347c7d98f2d194611e47ca865719623f542a990ec9e8733a4393906f1e86420c38c8e9d20be408454d87291a4e3af46618dc119d229b41be895b20ce271c38e8b751cee24ac3288f9b0c9e194c8298497169242c473689451a3e406c80586d51a16302468c8f371f4e3a4c6b88cb11fe225444de871f13da386c6298e0f1c323e7c68e89b91c7640ec6eb8f5d123a449c4998f851d923e547e28ce30e562c2c7538cd10e6630347d89103203d3e167c28fd518e234fa7a1d0670e3a41bc7928f8b0e3e376468f8e9d2106125c7968718a0cf419c6748726a0cf41bc8338ee91a3e41ca833d067216239dc8378f431c9a3af48708fc119d202d43958c290e061ccc71f871f1ef63b2431d86371cc236946df90c90c9a1ca27bdc72b0e3e3dec2e3837d08ce11ac227844b1aba44541f18fe50bfe3ea463b8c952246451470985e3186230e439b4fe58e56171c7f2857f1bd63ef466d8e389abb112c227872b0b8e0df46ae8d2707da30e46d78c2f1bd6136c6a490231fc9419e8378e771c9a3af48708fc106fa347c8059067016a02c43958e651e56059c5cc85c708d636940bc8fa51786113c76f8c0f07c6380c1e983d11f6a33bc6178c391b6619c462b502398ee3ea2837d06f1a3e3ba2837cf9b19d21c9c837871d1cee193c8728653204541be674872720ae1c7c73b906f0e56171c7238703173e347c6f78fdf21ca126c24c85f31e2611ba799ccf105823cca837c7331d4e39146d58ce90e4e0df473b8ee920de347c80587191e6e3e1c7e28ec9016a3f2416c8de1201a2ff45f38cd71e6a33446778d11218e39327d3ccf11e6539de73b8d1f1f3642c273bce771f4e1cac585895b20ae1c7c7738d1919b23e7c81d89ed16ea3f3c3938a6d1b862f4c7288fc517d6388c6dc8d47189602d405980af015222044338f831ad63dac86b8fcd179e2ef463d8c2b135a403c82a89bd0e662e8c6888f5b1d4e381c7058ef7138a25446c08e371c3226e477d8e3b1bae42248938e4a9ed7415c38f8f9f207635ac6e18fc51b4a2fac4ad8ee71a3233644f68b750e32040c7b58ed70e3a27146448e071c16386c28e89511b0225343998ba3137e35f470c89bb1c76375c7ae9127176626b40b28e371df6195c3948bb922512ece8058dd89daf370c76b8bb30e66402c7234c898e323dac081871f0e3a32242298fea9a8f415c7e48d471afe1c626a3c7270e56415c38f8d4721ae0dd419d87330e0632347f090e51f0a17842f4854121a935fe7e490e11b4a1c7c081807b00823dac0bd871d1912114c7f54db99f9e1c9c6e18e511b713e9e73b86511b863f1c7288fc51f4e1ccc19d8d469f4f38d46d38fa698d3435c86a4df98e3e40e425e8df89ac73c3468c89bd1ae240ec5d68f631f0635ac6b989511c1e26e48168f5f1eba35b484b8d63150a082c5414ce999d2347c7744ce999d21cac38690b10cd219ac2e58fdf18d2415c872871f180e3dec64b8d7f199e2f6c6404c698e5633a438685cb216219ac841871918d23f7c6858c7317de36dc5d7906d1b9a042408087331bf63c548068ebd1b4a330c8488c0698e71cac2e5870d1f5e3f7c63990b10cd63a746938d13214a31541f68f2721f612a47898d3698d31cac3868c69216133a66748fcb1ff943ee23190fa99d333a46b74ff9a2463fe2674cce90e3e40f46c88733198e3cfc38086bd0cd243946038c3b1b4a358433d8f091f4a37247f99001015a43847314d918e561c348728d910e3233a438f870d0cae1ca40ef90b10cd2193c80c903d180e369460580431e4639dc23791011e9202b47064f23a16219a43278c691e45302e38690b10cd6193c8618cb31b3a1a0c6054f239b4a11bc8808f491e46330478c8d431bfa346c0a5814d1f55406681e8cc3095e))) (q (q (ReplayFast.packedGroup 6 0x16d42df8d2d0e3a19fc28e90951b962ea4227844b0bde17cc83f91409a5b3ba4860873320ae04ec73d8d2d198d3c9679287331dd21cac38390570e3a345c6e78de91a3e402c6098fa509f63f9a792c13b1e4a3ba4399872b0e0e415c787909b2122330c7e3509b9dd21ccc39587071a2e426c6634cd993de336480d4d179a2e3ba280dcee90e66406c84d867f0e0e301c68f905720e63cfc8488499177a41b284dd00b1a3e415c38e90fd1de1406e3998cc71dd1373e6e78ee899b31ccc7748cc720ae347c8058cd90e3a43f47784cd9a0ae347c8058cd921fa3bc266cc95b1a32336480d89bd1eb63ba42df85b5213640ec70389511c1e26e47b28e3b1eba402c68f85cb0b8a29bc393888120ae2e9439989c51bae449c627871900f638748128d09125604246be8f771df62dd432886691e8a2d2432b8c030e522a6c5dd8d22989f3ba482b8c4f1a02193c77487330a52435c68f90730d361a8c2da87070cd23ef48888dff2102436c6d98e851d6a30f4637846a989f16fc2da87330e3a19fc3838c4f1ca53ba67748d1f1bb13ba677489ad1ae23fdc7b0906f110239dc4958b7519921c6403d816302ce256c08081091d7a1cac58590651d263b346048f39137a38647b190e1219e365438f89ed1f36194432b8f0d1f3e38ec8138729153635f46028f5d066e0cd47d88bcd174543867668c091e7226f46b88f6321c22dd44408733174a376438191031e8a409c0c786530ca2195c38f89ed21f241ac5a4872915363e7c71d8ced1a4635f46028f5d19a23ec484b4e9396ea26b438e8e931b5605bc3288733174a244c5a491031e8a33dc6914ebd9ec23af4821906f1dd2332438c8fbf0e56377403d816302120404832865715362c2c81b8c9f12b6059c8978b75135a220473b892b1b823e6c32986510c9e42c481390d11cda41ac5a48e430e662e947c691030bd244f47a28cd11bfe348c24b8bc10e3a3a4c67b4bc1978206640cb832f13de22646ac8d7d1ac5390e77489ad1cee24ac7b0906f19921c6432786531cda302403d8163020204248358e43137a35c47fb8e191ec6256c4a88e0f1372375c7af8f5d1f3642c436a90270ca23704821872b0cae2a6c3948b0b225e2dd44408bf91bf6365419583291f621c7c4f68be91a8240747cf8ed51b1636bc8938d7d1f5e356488f8f771b4e15fc2c28f8315223bec1759133209e392c764913517a22f045d14cc9a0863d848378e7706ea41cc86b86510e56332475e8cc31d3a2ef46e08f9b189a409c86890871b6a3ebc3998da708ce3b247548fc4999341bc7b08ee9199243f40b38fa521c23e6c24990b1204e1b546234cc9a1c239dc8378f61208641cc39590d706ea3ba424e8cc90ca63e6c63290b1204e11b436a8ec90c6e39947ca8fc517d637cc79d90d318c6369473783332022059c3998fef1a4201ec7dc4ee9a0163ba27c6cf8d182e3f1481e8c191b0a0baa6a0c71d1b563502821d0430e4d3fde7fb90431d4e1c9a7fbcd1f1bb13a9e75387331cee24ac4e38ecd181241bc44089c51fee359448e893312a63d8481f8f3712b63ce47078cd9137e42b44d68e9f13722eb47b18fc11d8e059c7789041027a1c7c4f68e491e563f147228f9f1dce38ec3958b0b199a3dd41708cd11f0640b46be8f5d22062a6c5a4908f212e2dd46064ec79ec242b47e08cc320e63a9c3998e771a4201ec763871906ea119c79885651c693f064e289c71f823af40bf81751e5602bc0b350ada0163762753c9c51d4e42b43934ea79d4e3452856d0ad1a3e34d2856cf61138a42b46618dab1d4e39dc8398fc50cae3b2416c82df05ba119c1ba87191d4a439c8058d349d4b3a945f98c0106953d867b0872721be33947b6873320ae27b44ad871f1dce346466c8e7712563e7c81d8d7312a2383c4df8f5b16ea41bc4408dc10ca23e6c32786530cae2e8c8588e6d0e52347c80d900b1f0e321c6478c8b180a2fe45d68d7d224e38ec7bb8f5d1df63b1c7d38c7d1dc23ebc5858da719520b9c6c98dfa98fb195c54d905713da1c7c7cf903b12b639dc4958f9b2162406c5d68e3b1dce41bc440864f0ca639b46029127223e3e1c6be8f771df6392c549904f1a3233646b989511c1e26fc7ad8f5d1ed2347c8728f6d0e662fe486f8b750ca22e8c7b08a6d0e4e339463e8c7b161632a48948d591bfe435c24c849b220a119c6b68f93138a4432763c71908763b1a7b0cf9b2162347c82150df8e562c2c7cd90b11a3e41bc8218f6d0e66437c75389c520ae1c7c773895b1cee24ac4408f9f1f0e3b34602901b1afa3d844f68f771df6298c7258d1919b240ec6b989511c1e26fc7ad8bad1c763d7488f8f6916ea3b647a28651174638246bd90e30d86362c82a865321fe34c46e44e0994da2a4c7b4901b1dce3e7c7c191331c123c0c7bc8f6f19e644ac5478afd15fe41546c48ef30bca17b47578c691f02310c88b50dfa0ae1c7c773895b1cee24ac83788811f3e3e6c8588f871d9a301480d8d7d1ec227b47bb8efb14c640ec5d68e3b223e346466c8d7312a2383c4df8f5b1eba3db45ba8e4921be1cac5858f83226638247818ec3138a3de47b786511ead3b0e8378f9b2162347c3958ec31c8a2c2c72490570e3e3b9c4ad8e77125622047cf8f871d9a301480d8d7d1ec227b47bb8efb14c640ec5d68e3b223e346466c8d7312a2) (ReplayFast.packedGroup 4 0x38546d58ba71a52256c5f28ee70c9e34644f68e6d137a3d6c6c3891d1c32254471d8e0f1eba26e46eb9127223e3da47ef8ecb0cae43f464b86eb12561ca454d8f09199e42d470f8ba312663fe438c8c431c6e220479a8f811df641747578e4b19e62a4c7408a8f209e2a1454190d91f623bcc0fe820919892f6e774872b0e1a42c433590cf21ca1a1c342866921863f7c70f8be517b6193c7a48d9d1b92326c82c8cd2a1cb43946038ee8998b29b46628ddf008632ac67590370176360c6ee8ee2a1cb3ba4395870d2162347c8724c07980e1ea47e150cfa19e430e77490c30e55433e395871f17cb3ba438690b11a3e2f943348eeb219e415c32790fd1de2446c38e8e3f1b66330c848846e9dd73ba43998eeb1cea1cac3838f3f19f62fdc35e871f20ae337c2e58fd121fa059a775ceeb0e663ba466c8ee70e3e1cac3839057128633ec80d85cb19be064c87e81669dd73ba45fb872a99b31cac66c8eeb0e663ba43838c7f0bd23f7a63fccd91dd231fc39987070e3e3cfc6638669199e36d470a8f0521d131fe66c871f18fe40e488b8c4517d13bae77485c50e4e1c7c86085bf0b6a40f43998eeb1f9a39ec88b8fbd0e521c6468d9047044234bc0ef810102120a7466882bf1ffe081c7ee90eb214133663958cd91dd21ccc39587071e4a)) (q (ReplayFast.packedGroup 2 0x3ba4861903d0e3243345f2871ea07b3ba46b885cb0e1a1714393903d21863bac03d8be50e3e430432b8fbd1a36411c08081090ca21c9c39481df1a5e08846fd829d19a20afc87b8fff1dc2309c8134d71a18626b46b88b751dd63ba48678f9f20761cac38690b11a3e19a433590e51b4a19445ed871d138e) (ReplayFast.packedGroup 0 0x3958d711dd2430c84987191c66433438f4e33a18638cc77550c39ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000200010000000110022010000000110020001000000000120100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000200010000000110022010000000110020001000000000120100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000200010000000110022010000000110020001000000000120100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 96, 113, 124, 128, 160, 169, 173, 184, 188, 220, 237, 253] 0x2000200010000000110022010000000110020001000000000120100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
