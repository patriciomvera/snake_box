import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1b434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc05792f0)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdcdb2362)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x129822)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1378be)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc758730c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd65a5348)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x72064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3345688d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b268)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a432829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x11e23445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x106605262)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x130830)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x125643484)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1b432845) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12689c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x12e25449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x19224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x120890)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x114e22442)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xe21b435865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21d432855) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a844)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11f88e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe0dba24c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13583a)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd4da2246)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x15623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x132834)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd3f8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5)) (.fork (leaf 0xfe1dc39837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1a432825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc157b2f4)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5602c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdd5b3364)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1a22c448889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf616c1d81b)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc8589310)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c437831) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c416)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439855) (leaf 0x148860))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb8569236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x79072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c268)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61b435863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x107607262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12422)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda19422825) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x6604c)) (.fork (leaf 0x1021e43b839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x110e1a268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434865) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c336)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04262)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeb5cf252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xca58d240)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x1021f42e83d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12c828)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124e42274)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc6d8623e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc3382f) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12781e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd5da4246)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21a433865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x118e2a26c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1ac32863)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1a432845) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdd5b324a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1a228448889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x134838)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122814)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac738e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc7d8830e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021c43786d) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x141852))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x73066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11161b434)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x123816)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x106e06262)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf21dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125e44274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1b432825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110619430)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a432849) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x15226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105603262)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeadce252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11c63126e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b435865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a8c4)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc658523e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe0dba372)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1328b4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe75c738c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11862926c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b124a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11d88a)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219422825) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5702e)) (.fork (leaf 0xee19c2b837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12681c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023e440879)) (.fork (leaf 0x340580a012223846010) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a432829) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x15224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120810)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe3dc024e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12363f272)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2744a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x111e1c436)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61b43584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13623c45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10760740c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f637270)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd260)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc2d853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10d613266)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c460881)) (.fork (leaf 0xfe1dc39857) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea19422825) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x110e1a432)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a432849) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d338)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x105e04406)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcad8e240)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c698b3)) (.fork (leaf 0xf61d439863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2744680d) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c8a8)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758723e)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xced96242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1035ff260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13783e)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdcdb224a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x44c3c143358456242a197c44d123d041e0838904865b35940af8d66864f256c1154323993a0dbc64f43139a5e34c4432886702810c3618c84d6860b16d4481430398e2321217ecce502b6339a179cd8705e50bee1ec84d282530424073812885ef037c1734115822a045c09440e981d23642179c0e91b1d0ba61e1890e85cf17142f6413589ce136a094c8531225045e09481350f01045608a81170f0109d613a891085cb1b9436f4105920a1a2c082868882130424482410b920a19b43208688820f042c083868681cf039c48242e185c22402171c4e709a9043629482d282130434084868685c3204416782cc85bf0d1c4b3834885bb241c248829485af34bc2228d3085ab35ec2768d7c81d3362c0b08d8c81cf039c074868685a720442e288230ed21fe2166c2cd12010b462e585ea8347068c48342cf8e3a2422166c5eb133217a2165c9010e2a0aa2116c22d121508a6114890a8593243c15d896b05dd0afe3b4887c85770bcc48742b982c2143a119c23312150ab626a891485571d243c142a9920220442e885ea854f0a8c14e813a854b051c322866d0c7d0a66119895d04590a5e1b68369027d0a560ce890685270f4426e42918bde2402147c7d50fae0502146c5f312010a2e27e84ff0db50a26268828586660cc409d427d864e0c9409d427985f20bfc09f42619b5a36f20f3c1e717cd097e0f38be484bb079c5f1425b83ce2f8212cc1e717bd05b60b68af884ab05b457b425382da2bd2126c16d15e508960b68af083230644575422183222ba210fc19115cd086e0c88ae4843306445714195832a2b3210ac1951595084e0ca8ac8841f0654563420d832a2b12101c00b157907fe0eb8a6c83fb075c53541fb83ae29a20fcc1d714cd07de05c8a4a8337066c51d41f5833628e20d2c1a5145907760d28a2a831728740ee818b141d07ce0ee8a0a83df0cb409d41eb97f22fec0f4c289121d079e5ed800117b90796567864915a1078e37186e50dce1ba40a087930f2e24820f0c199120d0766040807a8393290c52281978b4624220cacac1028e2b0a0c8cadf15c204e648381390ca6244a0c3cacf12962b420bbcafb15fa05d60b5890682db2bb40a58aee81772abc5568a87128e2a22005c00b153a2aaa005c1e10176075c537819314c20724528819b148205dc0ba8187032206540b6800b1b7636e44e8400b8016277a0b6c16d13d906560ca89f6832306445024187830e28520bac175144905de0cb8a328177075c0c980b9033606945418a8514e629b452e8a5f14aa293451d8a2d03b2062c0bb8a0d141e28244fe80bb13f5076650e81d9143107860eb819301722a6454d8a871512077c53f8a6d14be292c521893d1489077e5448a8714e2250c53941dd83ba27e40a189fa83bb05dc4fe41d98c06240a0ebca63029229920c9c0b90392293a05cc1d703b2064c0c58177143e288450c8a0d141e28244fe80b913f507660d28a2e83af066c51e41c9839206940cb8a308393066c51f41a5944e000c514419b946a051451b419782ea064c5114175830e05d450941878322061c5014191832a06444fa4195832a065c6dc8db7139d065e00589dc832b05b44f5419382ea062c5084175830e05d450041878322061c4f941918322064c6db8db51399064e00589da832305b44f4418b82ea05dc4ff4175830e05d44f84187830e062c6da8db31395062e00589d8830f05b44f3417782ea27bc0bb81871b6236bc4e34187801627520bbc16d13c505d60ba81771b6636c44e441778016275a0bac9e502db23f44f0400b91f2274a004c0091316002a0b2c0091312002a0b0c009130e002a0afc009130a002a0adc00912f2002a003c00912c2002a002c0051262001a0a5c005125e001a0a4c005125a001a001c0051256001a000c0011252000a0a3c001124e000a0a2c001124a000a0a1c0011246000a0a0c8ff11f6247209fc8fd11f2246a09ec8fb11fe246209dc8f911fa245a09ac763000d04ae3b0800682531d7c00341218eba001a08dc75b000d045e3ab8006822b1d5400341138e7e000a088c73d0005043e39d8002821b1994003410b8cc6001a084c661000d041e32f8006820b197400340f58cb2001a074c657000d039e32a800681cb18f400140e18b76001a06fc5b7000d03762c6800281b3161400340d78b02001a06ac57d000d03462ac8002819f155c00140c78aaa000a05dc553000502e62a880028167001c2a780048147001c2a680048143001c2a58004813f001c2a38004813b001c2a280048137000c2a180008133000c2a08000812f000c29f8000812b000c29e80008127000c29d80008123000c29c8000811f0f14004407f8532001203cc291000901de130800080eb094c004407382920012038c141000901be09f800480d704f4002406981420012033c09f0009019604d800480c7025400240618126001202fc09100090176047800480b701dc000405980e20002028c06f0001013603580048097019c002402f80ca0012016c05d000900ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cd4112cb21043305dc586420d956606720bbc38702ee089410c8ad3156208320bbc17715fd0e1e54f826194ea2a2a0ccca09033107fe503819883fb09840fe81ff1b4507f60fe8daa84c309841c381ff1b410e1e0fe8da8865b0cb46b183871ab10cb61968d6c87230e446b083871aad0e461968d6a84bf097c6af83871aa9097e1968d6884bb09741c48ce284bb0bf4678425b84b60e24670425b85fa33ba129c25307123372129c2fd19d50936126825303d63012129c38d182509361c58c20843f087c12681eb180509361c68c10843f0e2c60f421b8436087c0f58c00843f0e34607421b87163072107c20f043607ac5ff421b871a3032107c38b1835079e0f3820f07662f2a107c38f17b107e612f81f907662f220fcc38f17ad07d612e81f507662f1a0fac38f17a907ce12d81f307662f120f9c38f17a507760ee8253034a2b5c10f41dd82ee2c0a0cec19d049a086c1078ad4833b05dc580419983f206640ce81f503ba07cc1c84289922a13ec14443a3922613ec1d1436f80020dba06ec9150632139c06e895d09b5116606e891488af0514046807a828f0514040831b00f504660a381630266046222ac7f7133e1ffa117c90b066a2554117445392121b4c4ca86d0829b052c221812f034e048c0a64449922a13644bb84d4888f245426d895d09a9110626c89148873134448a443789b62452217c42f122510d6367890888671b34484443180021d0a216c84f122510ae428891282c30584476442990aa244a0b2c1650a5d03b60768900884f17ac48044258bd22402211c5ed12011086380890a883f1bf4485441d829216f2131c00104c5104e20989108837051c08c43cd82b60f3220cc14b0cd1105e0a2807a81e303c448040eb81d62402077c0ef120100c60a18030833f067c483429b800a0a6a20ac41b122110462088910881f1054488440d8862244a205c4371225057e0af84a88307060c482417d82fa2412036c00300d905e60bc890482ff05fc482418183022412204c1470c7d095e003825685db0bb448743fd8d1224121fcc16511e10bd617a890e85d70bac4874009801223d21f9c70312150fbe269891487db08bc48542318462242a14cc29912150f96307890287c705142c843dd8c12240a1ebc6ff1215084e37d890a83f700242994049809215cc48241a5842607ec55b8ab90176240c54e8aa1151a06941eaca710bc229ca0fdca9d03f500ce64e8033193d05ee0bd8904879f0ac415b813a87971fd44db87fa87930f7409d43c7910226e443c43918722286a0fdc1fb15490b5616a8d80878b0b546bf419d833a291a0ccc19914ad0f0e6ad889b1ab90c066268301189d0efe5c186eb17090ee640f890287672f041888bbe875b2e445c1895f17090e9e2ee86fa87470a1c21c41a18342241a1ccc49102aa119a1c9c76d0aca1e0a19dc66d0cea04f2188c73512050bc6485823b066908ae485823b0456080e0ea81d3027507de178890e83bf19dc33c813c83af10cc48941c989320cea0cac1430ab5064e1ac8c888323193c37286d8830f1ea43d2813c82db0dac1b3891e817331341888c4e816b1fe44dd87f48017061c1c9816d0322066c56e819503ee072400580b90326075c55e8abf03be080c5398a71155e2ab45218a45016a179c48042039496297c1018a73155e29542fb8902840729b452d8a6b15022a5454e8aa68393072453d820301762a420fbc203017607dc54a8aa900162afa1c9c177160d061e58d8b1907262c240c38b0a8727066c56c822104aa08560bb8b04833708541c981fb1552066c0fb8a9687272aec0fd8a9d154907ee0cd8a931522077c0d2c18b14ed066e0c581c914f9062e0fd83930732066c0d2839103150e660ce8a488727066452c4391921e241c50c8057142d0e3e5e68007179d0e36603800518110e2e60a8773182d0e2666b82e919b10e1e6a888911aa50b5616a891083ff36740b28d9e83fb36940048da683ef072454081ff0332064c52e41c983fa07240ce81f68393066452d419d948629140e48085120105de57d8177121619ec57e419994a60c1452a406b920e0664035819c870b052409f4381902215b43b2878286df0a041588262869334bc2248d30867f022c09f41ef865207ba19ec4d712290cee143842e85df1a2c482417582ea19cc48542e38c2e0502170c5f112010b3e2208443027d0b2605280a9027509fe3c8879b028104a627383d909b9045e3ef87e3028104560a882988227244c13f8441021710e44a7843281bb0c64171403980d604fa01bc765027900d608887650fed00ce3ed87d9028100be4a6819e804f216442f8920804b009c01280dd005e0b244838027006600e401b8035120a009406e890305c22404167888f005e000c0a18913121e0aec17784a103d2044c094810b105604f42cb89088227244c4808811022a268c328833b12022044489882b10ae045c0898140867704f42c981410ed21e1408d8782822b240408a85971211045648989011022044c0a08115067320b4415813c866f0bbc48742f7966e2d32089c2cd05ee240206ec033120200d448282cf006e204444780390006050c089890f07860ef448185c505c2042c3b480dc826b0f4409a40dd8ffa0374088813c8227240448282cf1022223c48185c50bda1da430a87850f0626cc0a041118222) (ReplayFast.packedGroup 6 0x243c62d8c5d0bd30c046208c231859179e1e185551a0a244461c890f185e310462e8c6f190232546558cbf04b633fc68885e31a1a33f417e8cbb194e324463e8c6d0bcb315c62c83011846118a2f1c1ff1a521624266848b0712176e074848705e6178a2bec6d713521b522a2c6a71211124e447854485d71b9c2d386d883bb0ba4175400b83ca124c0ee8b1d093a176c00541dd83ba002a24ec1af16110f0e67983eb19e907964888acf15a20f0c0f289088787049448241ff8786244c24e8906833306642be89010ae207fa2aaccc9198e155440d89008bc7366c0fe45db834a066a2e9c5d70b5a0f8a08dc5650726046c3c241c98392244a09ac91509f604d22e4c3ab076a247a2e0c16902d621ea27ac1a709e916fe40983a108a9040e2bb8103027d16f63a2874f086116ee1d083968b730a1c1de83648b6f175c2ed813c854b04f419c8651054903561f280d507b916d648086170ad214d42d4c9930845168e30c861b124114d629a8900809f009402780308b27240438e856d0599164613582828b1f1e1408d87828b1b15c42b6803102ba2412141c28304c5022601f803080fb022403e45518aa21e2a183c307027d021e043807c8a93242c12585488b1734a4266853f0b1334ec69e82d71a32348a2c3c747086106f659881bd1665161658f832c89d313a415c458392121b9c2cf818a8b0313ac0b2443398fa06766488ca68317242421989a1086902ee0c580bb033915fe04184d08afb07fc02481988af72cc43498b328af324140a885728aef020c1b682de835f2cc40d78b3286ff32741bf8c9e8ae7241409f84d1081701040c141d79226075c4b5840a8adf3434691456796b62d8a2afc1e906c9045e64e8117193d03d636d80f50da9156e3a484308ab30ad4157813a8aaf2fa413a8bea8aab331c1db8cc88aa708fc11c891e8a9b1b8c2a6455193221e22291c6e50a4503fe5578aad01f203fc09f454f8376057a2a6c6e91241152e64a8caa80fb01f420b454982d208a22a3c05509fd151619d887a8a8734442a0cd271a7512766ad849d1ab914fe1c8838901d2121c10a82f304a914f637381408a77093c48f43ed856a0abc10142ef921608a44a983ec81b315ac3c280d905dd14e63a480d68a6f157c0ca40d78f06035c3c545358ad2185c1704533920618542d483e4873311bc1cc45318b5e0f8a241c48308cd14be48088170ada14b648085a10e3a109a295c90b0472091c14c40ab814e02ac09d45238c9e1b7211ac1cd046914864438882830724140be89490305040e1388369069504060818101123d14662b181948a2315940ca43eb922a0fac417891285cb193c172450f8e1a19c4383450d8b4e1b9c285c6df13461b6a11ac0ad046906de0d881b7052d065e0cb8900805f241c017829487930f6c1e4450589b2134404182de8a07099c13144ff807602ac0a98030826b04d448a44f5824606020e8c1d1039e04ea279c26b04c513b6188824b0425136e3958709084113660d381ab052d135e0a881570425135611d82450841134e098841a87d30fa41f3813a82f305e44a8817a89a3069c0d5813e899f0f8427384dc846b092c11d81510469042e0858912891f17541f14485864632aa075c90101e224ec075447f810603b223ccd091a3d094e67c8ccd04a511ce63c8c9288e331e4646446598a631a2231cc2918790e3e6148c4287170e3c1c5446197122e7a22fcb891749117610c8b7288b72d7c5b943b396be2de2106c20d169905de0bb8b28871b2c3c594438782ee2c8a196cb0f1645096612c84851971096612c847f194909661078479191d083e107847318f5083e0f9847118d507ce0f983b318a907ce0f5838d187d07ae0f581f3041e09645f841eb83d630aa0f9c26103e611945db426184c2118c5d04261844a11845c542258432117c5ba4219843211745b04219841a116c5a7420d83b2089459c41d982ee086459241cb828a004c13e81d882ef08340bb8b1080f705140528081039601ea0c5c18b091d06760c58aa1033a0e1c55a420d831608341308aa285ab0cb416a448b865a122a1c8c391091513366968d40899734ac6a044c99a5a34fa263cd2b1a7d13166808d168983340468a44bf9986097225dcc9b196112de64c8cb0896b326c65744b1993232ba256cc71190d12a66248c5e894f312c63044a5849a30d20f3cbab03cd128e5d681e689372e045ca449796fe2e5224acb81172d002e0058b448927002c5a1448f954208320c5c48f031629e2247ca75151d07f66ca81fc84ab364c0fe42219b2a366210acd931b31066e0cd8b2c83bb066c595400b8336002c59741a583ba2c4a0cdc48f042a095411081a503362b6a247c1dd162d12360ee8b1483fb365c0fe40e99b1203a216acd7905a9122e6bb82d4878b35d41e244879ae60f12196cd4f06590e466a6832c871335241c8425f9a8a097a12eccd504b9096e669825a85fb334417e838919bd0bf617e8cec890b328423fcc8b08f331dc239cc6708e331441d9cc3b071b07ac613424d97ee093210fcbf5043d086e5f9821a87172fbc10741eb84b20e2c1c68bed03d62ff21c6c38d18150e2e1c58c1883cf2ef40f341f9977607e20facbb903e90e3e5da81f284b3119412c838f17660ecc5e1438f871e2f42232cb9d08c72e1c230cb7108bf2d7422ecb4b08b7))) (q (q (ReplayFast.packedGroup 6 0x1ae631d8d26863724542808458811b11841c5407b811a0c6c03d46b7852e0c641a646b5824605fa218c13d0b6210c20ecc3d512062a742f981d88aab15541eac3d512050c36280830c8d67201c358c18708a91abe2ef8c448d5b1a342a146ab8ece1db409e46a7827602341ad46a592fe0cf234ec6a90d5604f2347c90b0a8a1a3a30dc5b30fa50fa648983e9050e186a08cc3e90231102633b840882bb241401d815c8d37012402387888d3307d45c68ba28d2f0d6c4b9835c8aff17c432f4065868601941a541f58c7e07d20ccc63f03310e2e31f838a83f318fc0fc44a38c7e128a0f3c63f03cd07ce31f81f283ff09340ff8d051a190d1e485824b045109b61a5834704da15fa217c913050e0e8c038842e8c1f13940b245499216149c2a440eb92020104075406386ca018c1ad4397873a0c541cb458d80aa16322f7c901102e15b421345eb988e17aa2b3c5c30e1e1c1a193cb91075a0efc2b3422d845a0c9c3074549921617bc4a085488d0f2cc434d8b32860f34e46828478800734bc6988867000502e66268c4f01720c1a342c5b7027a1dac3fe4125824a2422339c005028109fe626827f189d18d6448876910f518be3178635062518fe5d88245175d066e0cd8b1f164d18a6632831d18c5000e69780031a611286250890e8a33173428c46238c4618a40a045d98b6603521cdc397074a0e6c48f45d58baa176409e45ff835a06a448f4435919610d22fcc883134e21e2206c91303921264143897b0819106e101866b0835155e585838d120a2cec59e81af163a0cb2193c90b064e08b2262c8e5001113063a481870861126e188824b0db5037e06f8684837706cc0dd8296892b1cbc10943c3893612545c18b8516f6257c5b742fd8cd6139c22340df8846037c213425d8ce62452129c3c304a5096612e82528437097426041f583ea086a0cdc19b1681094e2fc84c4849b17e468941e585fa328c65e419984a6155c0cc81e504b1087e10f8557049a30da2f0c21f1865177e10f8c3085fb0bf42ff425b9982096a2c8c0af0d0d1286250890689eb1784481424589ea24243928245120113d648287211211136e2ef890287930f3c09d83c90c790c7e157831f0b21123e27a8904846b14a411a448389b6242a1f3c6ab0b36123a0e5c00d03950a9604d82a485070f9c14143db8f6a120a001c45100050dbe1ed831704d60dba2d2c63f1215165635185950b4a0f8a1c6c48d07191a56188872f053111fe23f89008b730c542dc46938ee21dbc09e4691911e163a347c9150a4e0fba346ccbf04b51a2e0b3803180aa00c2344c88f0ada1e0a343c0b102751a162c781408cf72454294833c87f323341fc466991ce19a4489467387de105c335466f854a04f2335c3df07c204ea334c8eb088e0f4448a4667815e105a152c09701261a84152466587861302078c03b01e1198e32b8659123d015e02b89068cc3329c32fc5ff19760bf20dfcb31037e2cca07fc021003e03fc48085f31205197639789028cb70b5c18989128cb3313432a8c4e8caf313c626830b121d0c3e185830f123d1956187890e8ca7247c24481ad052919363b781de806f1dac01b464b922a0fbc4ba84408c9316c409e876f0fe9182e3058a730aa90c962e585970d460c92077c0ef1201190e5b783bf16ee2e321fec9050ada0ff22a1c3890bf2150a320cd3b071116c63d887b502790c963da85b107c50a0e1928267053a0a0a1d6cb93075a2dbc5bb463f8462250411441f7921e07dc4b483368c7b0a0418b84f2888b240438e8901102215b4211432f9a5e34c41a4832e838f241411d817c838b07140e3891e824b04943248904800711142278913027e2194001463b8bf2344231cc30506bd18ce13a86248c5b258c1a3462b84e21892313c813100e0d1a1afc36112d20d7a312c34b12760d122afc7530abd188639786d48c3f1f840b041978e1e16842134085810a065a30dc133085d000e00181408c271d4c21846119026201c1a1460f86221b72306c5dd12050b2e480856d0595049609289108c17178448145318f16035c09581408907175c298446988d2120a2ddc315015a0ef42dd42e38c2a0b8a304c8110ff1180e03f813e8b8f02340a342fb922a139c17d405780ae243a2c5c9010b8e0a420aec15d02f5155654e80ba86830d044b983428a7f241c09781a7033d07fe48881ff0b1506960f28b1f120e241458581af034a2c9c59d44bf83fe14fa1e1c555097d094e1e1855504a5097e0ff825e85fb155417e448d83ca12321c5c557071507ae0f28557033207ac621421b8aae086a10fc557043d12962ab84a48c0307940d24177833207940bb419b83ca066a107c1990aae07941078c8c88bb07940cc845c844b07940cc822483e706640f2855703e631a21c3c19903ca0e1a130c1e503320982106c1e5033208320ecc1e50332076205dc1e5033202ea10cc1e5033208645bc439183fe0e4216ac1ff05a9122e0ff848a871307fc1c444c587861312260c3c30981096e2aa825a84bb1554662825c8bff0f0c67e45f9878633fa2fbc81907f105c60b18167027505be0b78171027503be077893301d90dee1b98079027d0dce1b9837b123d17ce557861d155917c663a8323086517be48581690bdb092c11843fd8e3a0ff22aec19903ca2c7c10641958aea15740ca45eb9872) (ReplayFast.packedGroup 6 0x7ee27b81fa80af015c1ee4443871a16143674013922613ec00941d7922604bc22181d68e831d04697477780a60bfc0fb47758ada223c355878284ab2d645b1825512110fce20f899d07e51dce38785d1083d1dae5c681f888cb239c23245cd920215a430b84228ac724042e6856289c7170c2714765877617fa3b1c01b003200742b9476198b612b23afc6f70ebb02341df890888bb242422e83bf01191c1638289048eb303fc3794643848a08ec3ac8236855f0abc2a041fd96c6190a074c0e903f9176e38785da8eb7177439147598b422402205c90506f207142054757877e117a3aacca704b51d3e378825a8e9b1784622444f889e09fa3a5c47103c909561d98414842b085412a4747985a1d1632181f48c472abc3118aac8ac7240440b8563032d16ae2cf85ab08391c6e4c083ee8df302ec19646cd98b61b422f6c90b02a217b2080caaf02022ab22b3c71b1a7511e634f856684bf343c6918d3d07120b5407481fd0df2097c69b8d3905ae340c23c45d598460fa2260c3851a7512ee38f84ba88c7325c65543e9871e175461c846284db0ec413640138026003c1f4441b802e004c20d411983a6004c08c44a38eca026c260421f8946087a0f3c1e7043d129625184a48443079c25240e981d2088210ac0e9042912b636684ac8e3f1b3464146d18d9a32020cdc19b0da107e65d481f88d9f2cf436745098a1223a448946a78e3e245224ac49512150bf617e89148a271a9c48543a7874e242a271c6a7121508de11b890087a7138c48542f98f520be20e7c3e1039d0e9628983a4863f0f4c18f462183be1aac43e44658ca21192243c4871a6111962d9862084ef118c2328c7e84c709dc13147438de634ea0a7c153029e04ea379c6f31a5d1d0642e8d308e7f1a7c383473d971a117a0cbc19712011cee4038739903e1fea39bc78913721e0239ac66b07dd1cb62be83dd0ca2034409e472b89ce192a391c81f0dd90fe640b888b07f10bde17b83b287f31c8c1fc46d3900e1da43ff463f903e16dc3fd44579016171431f42f387120bca0cec19d04b51016042845688032414200840502ff0604499817e8d9309140c141a5834a1b3a2abc5570d9d175662c86d289c7170c39786a682b3241411d81590d9110561df8b8c878b241c58f81af03e50bce16a825f01d20f1411082f303f9103e48884151292103a0adc15b0bfd0e9623d84e3074a090c0b244ff87c219ac2ac84fe892b1a7c2ea84948ab719dc0ef86ab0ab51c9e28685230281168e4cb819088c324541958438889f052c05c428d8b460a321c5c46107150e166978d31062611442278384839f053c0e74725922a07342948438886710cc32f45e38bc6341468643a78e5e0e9a269c1a909a51c861268d268e3f19ac35e44618dfa1182186c1cd06191c6e693825b0c751c5e42d85a28e072c2c4828907163e06bc381450f920a08ec2874715921602b4178437d900e1da43fb4375993a327c1ba837d123d143e48280470a1d1c4e5d381f88d4f1a7c38784208b372cec36741ef83de1a9a17cc59b05f11c2e62b86d28e0b011c0e34703865a0bda380c06100d20d7a2e9c049008e1e0a17cc6a30ba5071664e8c9f06f20df41ba81c485370be414d46f38de634c220cc6e508311bfe17b8b648dfb0bdc22d46fb852e0cfa37cc3c505e51bd66178c408bcb315c3698c7c8aeb1794369436196ca0d821b2c63b1ae21bd21b0cb6f0c862ddc2ba433f86ca0d8413d833e83eb2e8c0fa460385ee2d945bb406386ca018c30146f7950e24044818a9d0be6117225dcc9509761214332868d098e18ec37acd271a760e2424545418502098a130c261071512fe263863b0a8212fa379c44f08a204fa378cc7f19220c8c65344d3848205f20e7c1cf09a51bbe32384528ddb201c3b488008b5f2334465892087cf16bc1f346e98602308a371c46308c9184e3a486128dc31f740b046a18d421a8c09e46d597061bac5c24075845201d419a45878e9e161a35fc9050ada223c082437986fe04fc64e8379193d179661c890f185e31042f24009904a002231fc693103e2002314c1490281173e3918719124108c6118890a890f21744318920846f173c2b18426846308dc1238230860f3464691830687ab121c17943ad8b8a207c3fe41ff875a07fa0ccc62907aa1afc0cc45e3875a178a2f3c3ad0c52179a2aec6bf07aa157225fc3ad097d1196314846483d71afc1ea863f03d512b631484ac860718a4181417787aa05da107c62907aa1afc31f820e88bb0f5435f845c844b0f5435f8224870f0f541c3426187aa1afc130420d87aa1afc10640bb87aa02ea17bc6bf05ed086635f83d50431002e35f800b16aa2db2074c3ad01d10bce1d682f28da718a463646d18d7e2d4a367c6bf16a11b363148c6e89bf245426f84ef086d14f6372853c8bb7174438341f38d7e18a41ea8c3903e5122e1d6848b0bb515d65c78b5b08b514de2ba85368d97116c22fc45f03e91b2648280470d8d10ee167843a8d8f241408f850f88fa05ea1e0c72f0d3e143a0fdc3c103f51b0e202843a875b0eb44898d8311d236121d6cd830a1236120ddcb7d075906de0db81bb02d90a36148898f05191b060ab890689a7047c26946bf968e15145a446bd922a139c19083ee8d772454195850108711a966268791189d10e648a86a50871)) (q (ReplayFast.packedGroup 6 0x2dec5c84135922a0c84273831f0a35037e48a83190269036648088110ada1afc06c80de84471ca4383421d8d0e0d1a103c029122104b6140850281c304b40d381a081ab240c2d9872f0c52207c07080d481eb1cbc2d980f483f30994131417b8d5621ea016c4a10059023e09c81a080ef243c61c80b90951016643c84a103c100f63fc89bf0fed00ae40f83db0c910026471873111320022014c4db09ba00a448a83df07c2164416489011206207c304402980521a7c4844029805202c426e80af0cd62452014c90309ba24541ef83e10592136c01480c7121100a6305848d0336002c26e891507be0f841648901153a1d5c5b483c307a2244c1ec803d07d61c0c5b281bb12fe087411384db0ed20c6419e850106c207e410f84f709de14244828907035e2c7c304881d104220442908d191a8635c46598223040e31d4014872f0592240426d857112121c3c16684230bf61b6c3ca86c5111617da014c18300ee13641fd889108f6123c1a288830bfe0164250808f005600a433540778e5e2dbc61c8b0b120217cc5438c8902f61e3c1fb85cd1a0a24245ac84431a5e1c9c1df82610bc21a946178575097500a601481f6805701dc015813a808b241423e80451209123e27383190695011624784d9052e01140c142ab902e0aaa2d5c72b122900f6447803c8527139c14944dd844e087448a84e70c950e2e0db838a80e7139c18c807288db11b4248846680e7140426e407180e601c40d0458b920e06ac322441b84d60aba1edc59707b5065e0d38182818f2404405870f032e106c17c80c708bf19dc35844438aba2d6422d85550886095448486d508bd13362d0858a84db12840fb41c789ce040a020c13f09a201040e3417d84da05f212fc4cd04bd167e48384d903411506335813b050a09a61348540852713ec1494425920214bc38e85a11332109220cc64708310a3e29e828f0b56050220ec59f0839068e4158612807b1da43804011815200f400841a1920e068449c81a28e0319c43bd46cb8da60cec36587710ef51b4e415876f11051b2e19d8339110118a648185b3103e1cbc2ee83e4868f15ec314812682eb19c40ba8347120d07f60e6890916b207f20b2c23f02c91b063ce86d28b8f2dbc1df86ca881304e4204451b922a080c1d54185834e048c0c244d38b8e04ea208c6c109421a3a082c245047604121d5c9150e360cf2167c91107a20b3a064ca8901922a1a167c911027e0b3c3d340bd817a030c1a142c58ae20b143c442b98c5e0f0203cc07900fe104208ec11d0d3e242208ec11d0632245208ec671120e2414360846f0d6a047414b886d10ee19e433b82b9120619c448285dd0e5e135215cc777020618ac3128813076a0eac2b982750ba6134c0bc817d0f02101c0d6879f0b62245448783dd086e1c0415c851b123d0f7627783dc8f3f16fc481477789ce2452391c501067d047633889050f02241c484811d0d821d8c3918902823b2454273831902391c8e33889050bba1cbc26a46b5920a048c0d3817e809f013c09d4511814602843118902890f0914387833487170e2c48341bd8e5e06f222bc0370a2108662438908841b1e7422b4031841a0862008c01100610136106804c81b303644824643900e190a28cc79d0e450ff604d83fc8123024428c468f8d6a241a08ec69f0d1d003e007811c8ee71dcc48542f38eee243a12fc25f05e511e639784788c271e7c30943338f42242a03ec33303aa029403e4581848616022a3c2b50a8d0fce1f9890a87cf1e8c1f34119801e0462251c09509451eb600e8019024d007e011801f024d148644b85208e9713440bf42f58e9607fa0bcc1791209035606a81408577243c15d893905e91ea61ec839887fb241419d888f07f91e9e138840e8c8b014c14a43fd8c8a0ff23b6c3a101020d0a28cc76d03be14623adc79d0eb5138e271890a871700bc0d08053071500b60d0802d03c11e861eb89ab04251dee3bd887c8f330ba41de83ca8f2f245419587248f2b153434f850a8b6b240440885b4809b08640fa4039809a00e2136c4d904d91e4e040813a860f241c0aa84910d690bce68c8d0f1a460c1c69e82f28f1b25bc1764581876a160215fc2bf0ef7270c43d426784ce1e4a0f1c77b0f1a078a3c9c2a70a811ac634986b0822b242c11d81148f2304ec153803182e200c23bcc7690c121fe448080830c4d18b631683448eaf12344838b1f164e1de2193cb6316fa0c9a304c7690c111ce648085a110160a4220fc5c50e71080612285450402107a288c13d0b6e144220ac27306990606448888f030108662aa848d164e166c5b28219082a2422269c4d31209122e1c4848a890f08943ab43c1890e34ba0bfc17f120906f634f83c109ae2412093cb311666241c0de81268f1f1c3c484478187b224523bfc2970c491ad60d58053005d1a06482829709b21ad22c0c47b0b0119fe340867f0f051dee2a6878f03c517ae2ee841a884b240440b856d084912ee25485eb060612ea39fca9d070d16662cc85ee8a770c443bd441b8e5e1cfa194c5dd07810abe19482ae87d30c0c258438b825a04fa123c2470a7506d61c583e8824f06d409f411d823a049c20d477d903e17741e5477b827207823bcc443093a166a217c91309f610ba2c2c5b3051e1d4447387d2832b065409e43dd89ee247a07ec0fd00d9) (ReplayFast.packedGroup 6 0x1a3437b873d185a310412c838b0e1615fa22ec0a304fe113c39382e506da142431c443b87fe0fec3a54397877a0a7c1cb4377920211e433c872f081e1c3c2ee869f05f21ce40c3880b0c9a077c19c86171002161c29e85fb0a150d762428103192904be64483230961040e30d84ac802f005c48840938126025433c8494802f2e64585860112060714544838d08b6089c38981e7120a06bc34f8b1f065a1bfc3a284070e5e177400b890109aa0e9c132871109062a742e38b6f121e35c448a8d4319120d7463a860d06460c0c61184b1185a18a42408c951956117418c84e70ec632241d081030aee113c1bb870b0be2096c12c8d051a86122c21d8d43025e34642458c39188110ee68c8499050e13ec1e8843a88bb32cc34682590a0a03fc22e85e68a0b322422783770e1617c432f838a86ef30e4620435d8ed219e433b85dd0e5e1a7c17c81870dda0ce41bb855b01a2208429085af124215340f4879511aa0c1436e835d107e187a269c3dd06bd122e6448003089e131c385848b0be2159a21ec6a90cee1dca1e3c90502a208ec30643a584ae05b2045c08b06da0d7a18fc01107620c6410c81c3801e071a0c2c68f09420f1a075c5470836073c0e884d2809f1564027405b92260f441d1401392260c7c4808547077a0a1c24c801307a20e9427d842f0746070c09d85b90d2e10f402d80eb0a3a0a4a0bec23b008e0612059c905008e05f204fc72306e60dc2011c9050a0a060a010c023004202e204ec09d013e09fa051c0a3016609fa00dc019003602e205fc0bf030518d63398126871f308c2ea838f0959173631a865e85eb09643718d7118ea322419182f483ff35c42e6865f03fd1a065ac826084cb1774132460d86320ec4023847d0cf61d8c34045958d1a12fe6b884be83bb243c174878d03b9134e05584d282af16c42ca40d18c1a1e62067c0d1019e1c1a00bc01702ae2412376c1870dd9178e2b881828b2b165409e42f785ee178a2edcc41065a176a338cb590df90ee659383b88b1b163416645db8dfe1d1a0abc15102ae0cca00bc6710665005618c801707be0052207c6a90cee176a159c2b30a4a1ea203fc07f081d1bee38584ac8de32044374c7690c151b563b483b680cf019c16f46d185561b3e1d880810c6d1b163a685408c5330b43144507843a1bfa09bc9130a0e04da20dc3df08351afe27d83d1086d18a624086288d4b1cbc481469181be244a33dc27309ce0d2a32ec3bb079918de13984e7068518be40983a10ffd17a6317865b0c6e0f022a0c6cd0bd21502213c34b0c4a0d14480808510361c3c2134649920a11bc35a411392260f4408944e189de13842234647844e2d6c19342a187b20a821aec35d12ea0d8a12fc90508de1ad40e3424d849a349c12f439d90260e743fe44c59132131231acc890de102e605c890e891b186c24646298a82186e61c8c408557004409d4037806e0aac09e4619922a14043cb46138b8a20443fc43ad90220eb2233c52707b2119a1c6c38d0d9e2c7c19640fd89a203f409f45e38bc62422307c6fd163e1be22f1c3bf0d3109de13b8c908bc310e4488436986d2241a2efc903153a17cc1c343b98b36127405d438b849a178c488436986da0da41c5428d851a24021bbc81d100a200218ac6fd093a10aa081c31502050dc6268837106ee17fa095c3b900ad0486090812b0f0d16a632e84208abb09bc14d4137826e244a05dc0bb0d9e2c7c37c455587fa1bfc2d48b0883cf002c22d83c3044e079a26ec4dd120d03ae075890082ef0c5c0bb454198ba1b42256cc5d0e3d123662e84ac880f178420344818bc2311a236c5df080d066e0cd8b6688b7066c5b4400b8336002a1d9c55d076510ae2ae845a87fb15745b2438d8aaa0e32133c555091902ee05d838c808305440204015802a099a150c2a108d908661538540806300c410c42a388de18d20fec1fd12150a76215890a84d30a74134429386320a4a008c2a300210b861708900875f0ebc24041a38ece068a048c0950121025e04b83fc801f058c007460b903e16c440044e38b621df2206c16d06bd079e38981e6862f02ec2464137826e1032113cb6f077e089a0c2c47d030904b618b812c86eb242c0e2c72f09c5070e18f80aa838307140e081c306e90896112875c876f20442e8803c81db24041db80ec8bef0da431545ed86321dfa2e6cc890be1088e34f87090445171e34f872f0a1916a60d789068aaf2454195867a807f04ec01f87908a37239c30d44db854205a423642e18b520b82266c9010c321c64266421389b6081c10945139872243c20384a90dd2177a281c2750f050386483815101c10b1613a82c48853142421444dd81c2136628084d8893f127c0fd44d986321bea25dc0e1120d10c63a98430890308f428a84810c1d129e17c880b0d61101e2538c391889095654e80bb0aae1c0c12a440384e22442196c555065905fe201840702fd07f62e8851283eb242c5cd81fd03e9123e593859a84ab24245ac825503ea171c0e68b98888734bc1fa8910885b05b431242cf8f560cac22a401d8042008c00e891109ce0b3a215c1cd0bd90b9e48082e305cd03ae0b68297048203ec075442389ce24521b0c9130856270c21643478ada1a42132c90b0e5e1082009c9130932004a131c91509f60f4406e40d98ed2241444780d8844f)))) (q (q (q (ReplayFast.packedGroup 6 0xacc06740ed92061cbc00985dd0b6604ac00e88e70d3e1b6c07a8465103e0d7448289110ed2108c48a80c7063201fc09a83e501aa048404180f907161ed43d881df0426019c07683a10079048600e80130ea20d7448285dd018e06f41c887690b66207c473891109a204fc017818302461284023804903021b4c09086210f6a146a014c03d005203b209ac013012207ba077c275027901fe488827100fd015e00986d4803b2444489801d07a2245200ec35d120a244c48a801d1222139c48787690026240c2ee869f0e5e16cc06381bd00ae00a409a8319007a111c409828b0dd605341db80670ae5015e00989030b66243c40f85dd0e5e015c0de835d120a031c34f8913122a0074488849903fa059429f83a1064215cc0778066826b24542a3852902690e462ee89051222031c0de876281df0e5406f40678106019c077427d802209f4368438b8c5e15da1bbc30b07990ac6599821d0cfa163a130c2610b120e2410482b101d10d9624e848e8613088c184435d8652240a05fc0bb093a02fa15ccd0d05710d6e258854b0cca16521a5c2231a760c261848214867f09ac31242f584461a3417a821484cb09941b243098712082216ac2d501d10bd62a1820885d3152c16ac6ad04110ae6682891104c216241c48209042a0ac616a82a98996099416b8d18854f343413040938d9a1504051809283cb329c0f242658c761322130c63b1a51096e64b8cac84a3325425b400b8016125a124c00b0785088e6b88390841335c41ea4207810a0f8a0ffc691122107e63298906823b0a9c08e4185860e06120f7c5c50de104f6218813c826316a4485402f805e04c2020c041120905f60a8817c83db0c6427041d787b224520e2c6bf1229044e28b8112834b061c1d94011801a00420cfc6c5121d061e1c683fc82ef09c421d407f80fe18aa05fc1770b35029e053854706420e840e784e70cd602ac2ac81f904d602f4032834309a202fa0b2c77d0f6a05943be40cf819e0e9a0b2c7b103be0e9a098c19f052a04e4188857c819f177440f867710ee19e42d887f481231c3c04886a5019d04b615c86310bd1009e2e8870f0cf21a941eb4013804e004c48a83d91221047609682aa822711ac27583b502c903f604082de81c3080c1494027804e0ca44814027804e004c4888905122a149c487839905620adc10185aa81a334ec04e8384804f009c34f89030e1a0992049c5070e89009e48880930026009c481869f023a0e9a063c69f0e5e1352049c903018e201c17c869f074e024c22f40c78026241448a82b3121d016e5ac82f6804f24041e989028027004c1948902804b004410c40158af61a1c31a401380260054488401392021c3c02d8013121e092c48280e1040e240c0a88915039a0c64280808b12221e5c21c82d30a3e145410484dd004e060c2b880250552101417e405b9222005402d40b5903a20143fc4015921e004c4818905122a00542ee831909ce17dc280808b0d3e1cbc0de84d50ae61ad425d847508f6092412881ed0819016e48081c512050146644835c804f06ac013403f861203f2013c371067d00564818013120a005448a890f004e1774397869f09aa06f41258769002e2444070876309b1009e2ee89150a02031c3cb8910802b245418c890f0026005409b8910802f0ba41de80b4802b240c17c809306721a7c1d381df000219dc0c385dd038a24040de891500261404482890f06fa156c068854703d2157c0f7835b026207b42cf401392222414481872f0d3e177426b890f122a005448984fb07a2075c089849900b60a1c18c826309ce07141328901002609143b1857300c60a5c1748778802b244401f8cb3120a005c0a880150476243c48185c70e5e2c2c300800b077e2dbc24b869f035e35c448a8d431912009c63a860d06460c646118b1f034a116c11384a5153a011437c86ff16ee1dac2368303096230e435786cd192a32ac34682590716197c2f8870b188230b439e8b590df9011604e845c804f00fc48182f90bba1cbc34f8769100e0df405a87a5104220740ef85eb04460afc38888870a9a16bc49088d50dba194435885370e4e009c370403f802e00544878207122a14a44828547122a0cac0a884e70742106c10185570c961a9c03e8081028e0d541a68403087500561df8b6f120a06bc5858a87071a240458f832d0dfe2ddc487890306ee00546b88915063200fc24180450e7a0c04659860108b6089c00584970ed6087c1918c750be6350c6448c390a260c0c258874d0d9a3254655868d04b207fc2ba8a9d0d01011648281af16b21bf201fc015161618041c6845b044e002c1df8b6f092e24140d78b1f065a1bfc5bb876b043e2454481837706320c8c63a85dd121e005c10385c70e5e1a7c6a18c89072e308c2da846d08ba0c0c258803f0e7a30b43148c95195630e4620870b0be2096c17a8a8712022c7c48185f3120a0efc5b781af16162a745ac8260807f2c2c1968905035e19c200ac01712060ddc48a84e7063224042ee890502a2243c10381af161635c429485150412120c00a8273008a0d2c213862d075215c43638183007e06b40d4805109a5120e6598601071a116c113800b077e2dbc24b8b1f065a1bfc5bb876b043e0ddc1918c750bba171c397869f1a86322461185b508da30e418186af096211743668c951956) (ReplayFast.packedGroup 6 0x14242fb812b184632cc23683031a0a06fc64484b10cca032c054820b042e0b2454e83c904d6350c312836d024e03346828c750336089c5b783bf00162e6c389821f184611b41818323096219942a282eb02722c7c2cf848f161207d437c8629185a1bf40fe40cd8006131c0f140cb9a0a001448585ab03a6243c0ea812b196631d40a78b590336089c5b783bf00162e6c389821f004a308c23683030646240c0ca82a501ba06fc64484b10cca03443b4888f09ee037c68c84e703da0c6406580051216009444781d303aa04ac6598c230632139c2fb85090a8a037c68c832318ea06540a7890302d205ac0b88d43110209ac312835706da322409384b10cca07442638223042a08241c48d3b0d721a342a5862903ea2c7c24740cb8a56032c002852b09ee14242a284e70632240c48586e70a1a1a540e7823f09120f74216816d0b920eec13582df0406036c066868b05b20f32065c1f9003e131c0f183cf02260f24234868b07ba10b40b685c900920eec13a82df0f0e032c1bb41fd8a96023434685d5086600a20f1c32318ea350c111821504120e2469d86b90d1a152c31481f5163e123a0dfc54509ce0c642d983570c4a09ac101814303ae026419c401f86321eb400f81bf0b92071a0ebc7690b660d5c04c80ef81de18920e8cd31000620ec17540d198ea00140a7890b16b2066c1138b6f077e002c5cd8713043e243c2d58025184611b418181d303aa04ac65980dd0a12151406f8d1909ce0c641918195120630e458f80d103ae02a410582c9153a0f2431e826b1a8618941ab836d025e32240e88d3103fa000a0ebc005032a2e6c0a7890b16b2066c11387130b56037448780251846074c0ea812b196631d45b783bf0016087c236830318722c7c0688d050ed2223c27b84e703da0c6429581d7079e044c1e4846900aa1a2c1ee842d04da012413a830b0f0d075e002852b12160094611819518721abc58f889711321da444781d303aa04ac659831909ce17dc27b850901be3464152814f1206350c0eb86e70dca09fc0f1880f0ef6115433a82b10b62123c0fa81f900cd075e25080051216074c0ea812b1966151406f8d1906320c8c63a8903039e142c28686dd0b66011441e8c890d9a075a0fec83d05d507e61a480030b9215da0f1c6e50dce09fc6118319032a00140a781e30a9a20142a88785026a09d42b581f50c4a0c4c1ab806683af34c41ad40d19a0a0c6427385f71216075406f8d19064631d40a7816902e2350c135862506ae0db464481270962123c33281f50c5230b42a58c410d1a1ae401484cb0cc2088c648821518fa08243858389003603420e8c4a1163e0ee40fa8629185a152c620868d04b2131c111821504120e2469d87210cc2324463e870b189a02e416d806a839f151427383190622265c34a86d9047e04e429d81a100aa06dc19f8202837b2a7405f4195922600144858263122105de28a84e5067905960db8645052d058e3ce873a804b07540e9802482a707d461640998bae02642d8863f040e189a0a7ca9d062d053630286070dbd04d61b2838c825715642dd41259a860e22091c3d11221029e15286930676029a090c529103e1b0207cc4f50b6e1a54328857c81eb242c11783ef0152029433540ed921614a438a40eb879601fc33a85b081ab139c39a40cf82d205ac3bd40c78b8a1822055c3cf0731029e2db81948123139c35b40879216058c0e985a480ff223c3b482be80f31f2c20e40678e9a30b40978c410cca1c2c263805105e9019604682770cc101660f2802880af1b94377403f8d1a19841298721098e0d2a014cd0505710076682826112210016002801312061d6a004cd051222244c68d82d704c90016488800503ae2444009891509ce240c2ee881f00120c6400e8903122a0d7448289110632002400283e107be0e84055806710221cbc34f85c30026103c04886e8803b0db43bc40098026240c2ee8911122a139c00283eb06ba241448787690632002400e89030bba06f200ec0270c4a007427385470eda19aa00ec77d007a1ed43d8861103be020415181850cd61ad40a18055027e138c34e807909da049420480588013240c2ee8013003a24541ae890512220014487876906320fac29080090e5e16cc0de812b004e00a4273876d09fd00a605a803d101e1e52013c177120900161ae89051222004c48789030bba009c0aa8769122a0acc18c8005007a0064409825e800b009c1ae890502aa243c4888649000a139c18c807f060e04fa013c0131206207c2ee8911122a139c18c802900ae00fc01489030bba004c1ae89051222243c48a8319000a0e8411a80a700ce009c21e86f080af0db43bc403f86ba001400989151222241401489030bba207c18c84e7007e054c0e784e70742019413581d10156021c0a7403f86da1de2014c35d120a2444009801d122a139c48185dd121e1da418c807f000a00fc3be87b50f62077c3bd88910052240c2ee81bc80531ad42b9813f008224cc12082430402014c1998029055a0c4427c84f103f100fe1ae89051222245448780eb000900a609f8053007d00161ae89051222243c00e80130d3e239c48185dd103e1cbc2d980f50db604ac07681550c9212443b4802f03560f9406a8005027e020c07c835d120a1774063869f1222004c48a80cf0566015c01440cf922a)) (q (ReplayFast.packedGroup 6 0x243c0bb84e707c20f7c39284390bee19ac0b882c90a3e0154295823300fe1da433685f909420da414a81e100d6189413a83f507f601b4045835f007204fc0ed854f009613a42a985c90cb900564888c39000a242c487814f077e2dbc0058195054a00b41f58319064631d44818b9b07a20f6427383e107be34646a185f7059209f4611888f0ed2088458f80151a0a007c294851f0a2a12e403f80cf196619d4295809301320c0c066845b044e1c4c05184b50cca131c11180e904120e2469d86b90d1a152c64485b100da00bc2df827500aa0d0404082fc805f00b41ec876907d617e425080051216065444780cf0a2a147c29484e7054a0c6448186690b6601b4021802e803f00140a783bf16de002c5cd890b07c20f7c13e8c2304420b241ec8d4307a234642738319064631d421c80f509ee13bc11f823916b2007c331819b091e12a41138b6306061c4c3a2819f185a12d4620870b18fa118c06540cd953a0ee2051c5f718ea1abc0cf86cd0e8a028c10e848f16b22d8a04ccc390952144c0518713043a089c247845a80db01fc33a8769103e03ac2eb813c802b00b4002890b121e0f841ef827d0ed22c7c0a783bf16de002c5cd8c230442223c16483d91a860f4468c84e71872065415283eb06320c8c63a89030a8a25740ea84bd040605c40958b59028601542958cb30336089c38985130d5e0c0c68280cd096a199400a8311132e1a5424f823f00da1224216816d013101b6659876907d60c64191899700da0c4434a806b047e0592036c0990c4900566598323000a053c63a8b9b12162d640cd82270e26308c35780cd096a19944ae8545032a240c286806d002a131c172822304fe085410483891a761ae4346846318fa1c2c620813502a5026613a8443098e088c10a8209071234ec35c868d0a96322404c813c819b033405186cc8197086c02986b90996088c10a8209071234ec049c349088610b2029c3230d1a1d546598c910256064c0a3401586320c8c63a83050b6632241af84b106da199400a84c7091e088c0fa82150c520ba2016c911000a242c016850101b900b60168910808706dc319402d8086001448581ed0196147c00f831909ce17dc1318d1901ba14a465985271a861454487814f16de0efc0058195054a0c8c63a8903173612844e18c39163e036c6118221091e223c3b4807f08b6033c33a8d05044e1c4c28986af060600b435186a101de3224258866500a60014485890f01ba12840ca80db1a0a032c2948cb318ea053c5b783bf00162e6c6118221163e07b428f801f091e116c11387130a260c0c1918319054a139c4e187690a4e01fc33a85151a8600b435180ef191212c433289a918721abc44780cf0bee14241318d19120605242d3851101f620f436b831101262a242e2871d102215b408940939a0a2c7c07e8b1f01262a741c340fd8a961a3400e86b91a1a132c3308223192203a463e8209071234ec379801b0b161c2c58485da81f714440a480051216243c06e84a1032a036c68280cb0a5232cc63a814f16de0efc0058b9b1846088458f81ed0a3e007c247845b044e1c4c289830306460c6415284e713861da4293807f0cea14546a1802d0d4603bc64484b10cca1a8461c86af111e033c28482631a3234c407d8c23000a2e6c0a7845b044e1c4c3578d051216065458f831909ce17dc1318d19064631d43a9810f19120e042588a890cca131c11180e904120e2469d86b90d1a152c0498a9d070d03ee2638361044604e40748209071234ec35c868d0a961b3432b86590172198c12381b10341014e0298003062615dc2b58813022216fa029c4c7044603a410483891a761ae4346854b0d9a024c32c844f0cc604042bb852b01921cfa021c005121607b4065851f003e037428482631a3214a465985271a8614544878195054a0c8c63a814f12062e6c447876900fe033c36586d3110619d468281450bae16b43518b1f091e116c0f382270e26010c0028b9b029e242c0f6801f163e123c22d82270e26079c06e850904c634642738319064631d448181490dce0bac0ab81d1093604e464481a1036e18941398c2308da0c0c2588665098e088c0748209071234ec35c868d0a9618a43a28b5916c5010e0218c2308da0c0c029806d096a1994263822301d208241c48d3b0d721a342a58c89103e03aa036c4e7063203f2029cc230c521d145ac8b628087139c18c800512160c7c1d8827300a60bfc021867b036e00bc036848901f610b2089c59d0c2a17d2077c35701dd00b663a8005029e2dbc1df800b1736242c250819501b6308c1108b1f003e123c22d82270e26144c1818c390d5e1da444780cf138614241318d1909ce32cc15283190646240c0eb802d191212c433280450d9a152c34686b90996088c0748209071234ec07ecd2f1a62000c1898451003215dc2b585ed1026140a022c27f0b46011200fcb31166606e400f402d89420c6427385f71206001448581490b4e1b9c175850d093604e429d81a1005a01540db813f0c4a003c0d981b104d604ec2e480fc81b70c64367831f076219ec02982ff069e0d4417640cb81962442068c73310421312066c6290d9a07d4010821d091d032e002814f12162d640cd822716de0efc0058b9b0e26087c4878195054a0c641918c751206037c2d580dd09ce34640e981d5004a) (ReplayFast.packedGroup 6 0x31fc371826b052e020c046834d019210aa012c44f00cd000e27380050002243c26f800f120a242c0a882f1100e00bc6598c390a8a240c11d829d0d2a0454012850d03a607540558d43049e14ac5cd814f16162a7405d81e708b6089c389801f184611b45ac8b630e8a30b4240848d086e1424291827f1a0a02ec5b18745038a3464403823b0b0204ac013806706920c4c001832f0b9205b404183bb01ee0d3423f80f3079a1e6c162402f9216241408a824f02a20bc4295823b07da151c1de839b045606b41578281030609d415d86550d35009e3ce873b034616cc07c4025922613ec14381c50392042c0c48400804712d433086651a1a132c6918d3d0611007e487800512160044000801f014a0054488401f800a242c000890502a20bc40128910802b056410c400f801e00144858015015202943358910802b00144858023001e12bc28a851f121e000448281510a5600544888319120a08ec0a8802f085a009c1fd801e8047003c002890b00460294054866b1221008e0028001120a242c11d890f001e05442958115045e093c0ea84b3002a244418c89050b0200bc335842d00760fec1ff8178803f0ffc03e815d0cd5003e002890b0046001448581ed003e0004255890f001e2442011c0dd1221003e4858319120a08ec0a88763078e00bc007852b035200fc0c1826b0186070c164400f863217dc482815104761d8c28a851f085a17240b6826b0046071c16f803b001e1e4a017c763063224142448475035a1ad40178183038e17b40af8049102609d432a8736807f1d8c18c80571209007e002890b003e000402c89108073052417584d1011d007e4888005121607b463a8b9b029e00045858905153a02ec22d823b053a089c38981e7045e095420383030646075448781d3023a308c31484b5185a04ac659801f120615140a886950a1a2d6408a824f0a5600e468c8319035e02ac2c081f91a86198c61c8c410e1631f42318043007d01660548319120a08ec0a8876309ce16ac101826b00af02f40cb85ec80870efc5b784730dc6183c0464039922200144858262805f1d8c0bf85ec805b0b24115401f800a242c48982631221005618c8905047605441d780b3058611dc2164001803e240c00a80050002065415282f90d26242c29481cd0a9200b200fc0050002242c0e68501049616940438167050a1782000c911000a0054485890f003e05a429383d905421da44478807005e00043a487830092010c10185aa805f0014487801f1206065400a890b0a4e05a4150803907b200bc2d5404381520adc345401f832a0a9400a80051206242c00f852905f21a4c016c07f0cea1aca00fc90f000a00540ca89031216010c01680390022007c052866b0b55007e002890b0022007a029c81f0bb100b64878043032a0a9400a890305f21a4c6a18005121600b44158057111e201c0d1874909461e0c02980a10af60c4c68280590c9e2124420887f0cfa106202ccd1900b202a4052866b0b5501666448005029e0efc5b7800b1736308c1108c39121608bc5ac823b047e08e40cd8b09044e2c7c1c6832d0e262d8c37e85130d5e1d140468c2d0aea0e3c246805104a2086c25f868d1966118427b84ef0cc61b8c3a74053802a240c17c8057100e0654152802d0e921dd4544882b094607a40d18c890d26223c3c58005029e0efc5b7800b1736308c11087a50b0e000448780431872350c48581170c4606f422d84e7044e3414325871302460f8428986af1a320b2458f822f16b208ec11f823916c62c243a2832d185a123462084b100da152c10d806b19660cac1de846109ee13bc331830f0e160aec1c185590102072c54e835508560d3404682710dc6087463f820f1922014c02c4057800a243c021890b0022015c052866b0b55015e002890f0086242c008801e805b243c0218195002a240c17c800512160cec3378143111e15940168105045e029433585aa805b0654002890f0086005448182f90cde050c02b82a5100e223c61c8c231736053c5ac819b044e1c4c1df8b6f001608842898b1f0726242c0168d190b6e350c03c80a50cd616aa03cc1171a0a00145cd814f16b2066c11387130d5e240c1df8b6f121608bc11d823f04722c241c6832d16c61d14616848d188201e40b184610d4e0d640e54079991204bc036854b043601ac6598461065609d427383a10d4e02043338355069901b6081870b0632195c32c83dd087101ae682835b0a960e1434687ad003600a437e870b00c9015e002890b121e010c00a890305f20654337814300ae029433585aa80af243c021801512060be40ca866f0286007a025c81f0f3a1612021c015032a240c002890b03a6009401c802f008600041644043900e223c48581d50a8a0a9417c8693005e00043d2882b0e92128c2de81710f0614f402188070a1a1a5412284530cfe2204423884305d5010e0a0864f00ae0914341822d1086220201cc807111e0a9417c86930a72029a017c807111e07542a282a505f21a4c19d866f08ae050c1c9811b040619ac13a853d055e00bc0a0864f029a1a143e087c3031500be2d3850d0b0617f403c401f8632035400f8438805b13ec24c828707a20a2408c81330d86110200fc3b109ce0c6404081cb06aa105200ac005005a00540ca890312220c641f5890b049614040e6854900f6))) (q (q (ReplayFast.packedGroup 6 0x24041908005102205142cb80d50ab2163202ec90900ba004c483405d9202242402e89010cee19e40f7890280bb11e4481405b8646118a02cc3230969003e63e8c9104b61d5412c847103ca003a02bc903103e14ca023c85f008d001e19780070781011e1718861008d01265438a9d00220c52023c71705c5011644786ca8087054414f805501620222020c5c50a3100fe40f80c68077083c19181e4807331d4191801a805f149c1ec84da805b066c124401b9a0a24440cf8c2d0a963104346801d0d7234342658661044632440748c7d04121c2c1c4801b0e85009e13a80850f9e0d12012c9010b961662011c04b05c500862608388801b2a1c4808903153a003200fc1f308e1004654385df1201003e0cc824c801b17cc0f94005815e02c4353400180022452001c24705b900063b48003000a242c000890504760544006824b053202a4052866b12210036488800f0022201c002814f00022c2c4828a9d0176116c1248b9b18460884113871308da0efc5b7800307d6242c11d8151035e240c3b183d907a20f841ef8d431226346416480d10a56045434a8021049e00340d681a706f22c7c37c86ff0e8a30b4240848d004632cc487801f11ce009a00fcc89003e04bc28a84c30a4211543d28d050cca30e4620802d00fa0dcc335835f02860c1402e805f0d42142c07885c507f200ba00fc90b07c20f7c1e88d1907b2350c482823b02a206bc5cd801f16b21bf4682808d071e0d6c0128d2e805f02d42a6402d8de602e4263870b0446014416a402587e20fdc0ae4023800a0004482890b00060f841ef81510a52007c2a3890e801b00144858001120a000c1f083df05920454127800f07a234641ec8d4302a208ec3b189030022201c0a78b0b153a02ec22d82491736308c11082270e2611b41df8b6f035e008c00681d500fa08ac07686f30a2a04846598d0508aa322401f8b1f0df21bfc3a28c2d090212340978665098e088c0748209071234ec35c868d0a960e3c0468b590df9008e4828183007619aa008c911000a0004482890b02a2000c1f083df0a1e0fdc487890b120a0b2408a824f04760544023818308fa05f400882ab003e01f428a804106e209ec2ae4021897a12e411740158356069c0d681a9013d000e3b48911000a242c001895d08b2003c002890b000614a400a88070a4e240c01284f51872243c00b821108aa0b3c090814f00022c2c4828a9d0176116c1248b9b184608840a8823b0ec632cc6a185150a3e12ac27d84ef0a023464113871308da1abc01080c3018a02dc5448aad1a0a061c3a28c2d091a04bc332802d11221ad401181a9035a17fc0b9841304ea0dec01c869a8047241411d840b1616060408f8b59059200bc14086630172095c030806906c5008600a8c23001e001448580030a52201c2938903004a30e45cd814f00022c2c4828a9d0176116c28082270e261abc124822108da13ec68c84ef08aa0484644815104761d8c0108cb31a86145428f81af030606a40d381c10cc61d842588d050cca008c448817916b2047c01782c915120324060826b0121008e68288071846350c05d8b1f0df21bfc02d8c2d18821c2c028868d004500fe64e8c9f08161f8c3df814b0d6a22442984025800a242c001895d08b200140a780011616241454e80bb08b609245cd80151846088448581150496089c389846d02a214ac0078903000614a440384550a4e0484644823b0ec632cc6a185150a3e13ec2778d190cc630e43578761004a341401688910d6a102c2588665007e04345448b59005d00fe002890b000614a4659800f0a4e005440380251a0a240c0908c890a3e000448281510a5614542778663029e2c2c54e80bb08b609245cd8c230442045412582270e2611b461c86af0ec208ec22a802d11221ad420584b10cca13ec68c890f0ec6350c5ac8b63005e1d145448c2d01c6034c620870b00a21a3435c84cb044603a410483890f8a0a5c69d869b065e00e618783cc805f34141df8b6f191202ec5b18745185a310438580510d1a007435c8d0d099619841118c9101d231fc10486e30712023469d8759085500b640387c50ba50096002890b0006147c000890502a214ac28a84ef0cc6053c5858a9d0176116c1248b9b002a308c11081150496089c389846d18721abc3b083bf16de003c48185290a4e0484644823b1966350c0d78183038212c458f86f90dfe016c6168c410e16014434682591a0a00745ac8d0d0dfa0192011c6b90996088c074820907121f1469d80d70709005648780051216000448281510476000c28a851f02fa11f43828011002a029403e81150af209e41b8818f031a09ec137829b089617fc1dd82ec804300144858003001e0004481890f1222244c1438499085e0e8c27d85150a3e241411d81510ec610fc0908807059e111c03187650801000e0018768803f00b4485400386322444273800512160004007890f003e308c5cd890504760a745858a9d01762d645b18745185a053c22d82270e2612040f3846d091a000c48180ad09ea058c64481ff1966029405481510ec60efc5b7864b086e07142a281d30416080c2848d190156350c61c8c411a0a008c62081030e16008401c80448047008c64e8c9f06fe1f8c37980248047071468c854b06b61a346978d310de60e1435c845101fe0274011870b1922) (ReplayFast.packedGroup 6 0x11ac001800f1205000e483836706d606dc001403d800a07540e9895d07b202ac483403b99120c8c2a54037963e241c48089030be60122002c0051229009e480812d05c215a448082e10ae2196c1c2859d03561b241484025920217142da88110ed2005a00ec18716ed006e12781fa802f24042b6871d068e014a005c901120617cc54e8c8918462a1c58f8049011a1754028821b098e088c10a8209071234ec35c80070e9e31f41e2800b18e900564808811083e17143d8801a801f240434480270b25002e2128b0a800b001448740099202241438e856d102200e42d08237006d001e64483230339001648480071202005c4808909000e003c2b1800900161c3c00281a30d3a00544814005800a244448984fd07a2139c2244017920e1b54009401587ce077c1f9400b8026241a004c909000e24040048911000a14a435d40098daa004c48340079202003c40b89090b42001c482871d004a08dc01b4007800e240400780411205001e002800712220024484800f06361da448089070016005c29781371216092c0a885150a3e149c1fc8501102e0fac2618521002a06840f8835f003a08140c189030ae202d406884cd05c2153449085af11aa1f840238160803b2404005837d0f4a242c12581510ed20fe42d08903046602d406882450c860a342a686a10869002e2e289028013140418c8438800f00144858619122100164848901001e16844888005000e0b2c482890700260acc36a4007922200141ec890b0a4e16aa002c901001e2424002890700260104481400596de099c48483bf0016308c5cd8221001e00ec2978b0b071a116c323871308da1da448580050a52240440b803d120a32cc28f851507f2350c6828907163e06bc19686ff0e8a30b4240848d025e1994004800704c62442003cd190ed200f46598d0512222dbc61189030ebe034405a85d518720144346801d0d72343426585cd04461b8c07486570412001c3204009984600243468b59036a014201dc9010b8a240a002c901001e00140208902800b003c02b803b00ae0014007403b96de099c48483bf0016308c5cd82210a5e2c2c1c6845b0c8e1c4c2368b1f065a241448381af0dfe1d146168481091a32cc48889010ed20c6421c84fb1a32244c64483f91a86341440b8903153a1d7c06880b50baa0e3c01d84cd06460f041ad400592222dbc4848c23173614bc585838d120a242c4838b1f035e0cb43af86ff12062a743a28c2d0baa001401dcb9b150e099c484852f16160e3422d86470e26241448381af163e0cb437f874518462dbc1df800b044211b46168481091a04bc6828051043624444808319087217cc4858151046213dc2778c891a8608bc11e8b590cc60f1463f874f192200a461c803a80af24042e28902806f241404b856d111e00da01ac05104361d3c25f401b920a0cec06c400f801e00d448585271202006c408891105f60c743b48455120500d648489010036241c36a80128037240c4848901001e17142928811120e0c843b4801b0566244200dc9050e3a15b44478347122203641738129052621d4437810901ce10a200cc1df08f1003e484890100ba006c482871d0ada003c00c8501120a223c18c890b0a52244420d84cf00e616441f5876902ea21ea00cc811007224443b48811111e15b418d83eb092600d42e28902801f240400d89050ada242438e800f191201745cd890b120e2c7c00c89070036241444789010ada0c6402e890b121214a41de891109ce1af4230800507d613bc27b88110ed2220c2e086890f0a240c250807504ea164c042802706860d541cf825d061e0ad402a8336803320443b48347003215ec1738902807324042cb82d080372444484805d001e015c00d8b9b12160c6c1f589031222098c68c83190a02022c483824b02a212ec3b48901196634146118267163e04d422d8249044206bc1918c891a8631d416984dd187201dc0c28411060617e42588b0b0cca0cb45ac86ff064e0bdc38980388037242c48381af163e32245cd801998ea099c09a89110646350c13189131a32240c6828cb31846099c22d82490442191c389846d060612c433289010b8a16d461c80190e8a004437f40199a0a2444314801b0a960064346838504c9015e0078323191231d402e8b9b18462a1c1338907163e04d422d8249044206bc485815100221bfc0dd871308da0c0c258852912220c6448089030be62a741188d051a86242430c8439000a2dbc3a284ef09ee0cd41df8c2d0c5208f45ac854b0cc60c5410d808d0baa31f46488755005207942388c390dc5003e480800f007e240a029c1410b3a0b32007c05d121614a4190891109ce242448080050d7a0fac007805d1216244430c890700ba2424190890b0a52244427383ab122610e42848005120205ac243822912060c4402f89030b6615f4072881f03de171404a872c801f241c11782451206017c03082ef049631d45cd8c23150e099c48886bd07d60eac4898907163e04d422d82490442191c389846d06062a7448089030be600442aa87450c52016461685b3077e2dbc4858005045e091461c8d19087214244088d4305de06bc1888b590afa1bf43278651011a1aac2ea887b111e2c2c0f785c500ae014c1e28143046e09fc019800f0d4e02140c9866680c3241404b888f02f5017e29486bd07c2)) (q (ReplayFast.packedGroup 6 0x2a001c0050012241c0aa8003122a0a84488400b92021744387869f026100264828329120500060008906800f245400289110006243c0178906800b242400280070652240a003c005001a00444888905121e004c33b8679120616c448089070d3e24542e8800306ea003c015800900860a7c003800b006d004e48080050e1e17ac481401192020c943b780191205003e1ed820c801b001400989068017240c1ab881f073a19ea004c90106420c741d64005800a245448889011206242c001890f007e14a401a4005922a240c006890b0a5200240058911121e139c4ae85150a3e0c6448085c50052000c483888f0ed220442228593000a011408680cf0c3a021425086370c5a0b1c16082bd036e0bcc0fb82bb052e01541a8835305fa105c1088205034201c4037815f0749002e01482a512021714405800b094d002648089030be62a741df8b9b150e2c2c004869916b20692004c003121e0c044858901120617cc54e8a8704ce002422d8b0b002a09245cd8713043e00342948cb306463224203801118ea0fa4007801f0d9a00ec34682590046198464885e518721bd2008c901120617cc54e8a8704ce002422d8b0b002a09245cd8713043e101c482890712160544001890f060224441318d19001a14a465985150a3e0c8c644802901a230e43a680170022003c37a86fb00761a3412c84c7003603a410480211a0a1ae2008c905120217140148d2f1a621d04432886710c6113417187390066056c2e7400f920a241c0d78b1f1616240448185f3153a2a1c5ac8224801b240448185f3153a2a1c133800908b6003c584801504922e6c389821f077e242c48884e7061a2dbc00e8699080e000c487803519660764012871d06020c8c64485c516b20034046801f002e3414013400f9a0a241c0d78a87153a240448185f30012099c22d8b1f0022003c1248b9b0e26087c1df890b1222139c1868b6f0c061a642038003121e00d465980250e3a0c041918c890b8a2d64006808d003e005c013c66518721bd437d803b0d1a00c43308c910bca31d42d085ee804b240448185f3153a2a1c133800908b62c2c00a824917361c4c10f8905120e06bc58f804d080e242c0a8890f122200b468c84e700060c041918c89005203442e283bf061a00d45b78cb30ebe007c00b8d050cca009437d803b0d1a00c435c86610996324400d85e501d231d4104880b0042009a012c905120e06bc58f8b0b1202240c2f98a9d17362a1c5ac8024806b0a7c1cb80af0162001c353402d800600d4480890b005a03841438769120e126402a81dd0c2500de01a83190a520e5c2678590804724446828022806b0f7c1988268804f0fe40134023854e0aa400d802301d100c64888d05006100ce480880b0e720b8412285e280630a9c154801b042a008e104802100460b5c68c856e805b0a0c294839701620382014c0291226098c48840299202240c1ba8908804b00c41128c2f03d5008e69e8124804334ec092401f985e120200dcd430445005e3b084b0802b061c0dd400f8dfe06ea006c315120d002e48085610a59002605f8906800b240438e856d102200e2001c90f000a000c0048908800b001400580030eb6240a005c909000a004c483400786320754101866b050213ca002c90b000a001c0e68914800f000c0058913000e003c48140078006001c00589131a32242c48a8911000a2e6c4838267163e04d422d86470e2607d46118c2d09020924110846d091a2d644ae8b6f1a8605440978d051912240448483f9077e241c0d78b1f102e308c4818037084a1714068808d1616009c2ea800d0069003e47389091202168440b80050a8a16cc2e281910a6a008c025828e80172444131890a800f241c248890b02a2001448a81d503a60f3c488846f08cd000e0038003000a242c4ae89148007000c003c9011212241c00987691022240c192801901360c942e88019012a182a001c007121224044818003120a1c7400780031216245448180070642002a007c3250029002e482888f1212240438e856d000a07342d98545004a2444073810709ce19a436c4003800e240c480803f1216001448a8321120e05445cd8909039a2a1c1338b590336089c3898c2318ea2c7c09a81f50c5230b41df8b6f006e02342ea8c7d00b6001c48185b3120217cc54e802d044211b4181805903a607540018d430a8a17142da891109ce19a4682821b0016003c48880de801f244c68c8191004a00cc58583c508e61d5435c84cb0446085420d8209009e0082005c41b0b21001e0018d43121631d45cd8c23150e099c002891516b200b41108909039a066c113871308da0c0c4838b1f026a07d43148c2d077e2dbc01b808d0baa003c659803b00b231f400382591912324448089030be62a7419188110ed217142da80171216241c0a88909120624042e285b5000631d45cd8c2304ce001448a8b59005a08840e6819b044e1c4c2368303163e04d40fa862900b230b424083bf16de074c0ea8d431222098c20d89131a32164402783851a0a002a00bc9051612005c014857b003e0792007c03b00b231d463e800704b232242bf802880072404484800312161c3c00285450ba21a942104003922a244401e8905000a25740e981d5079e0dbc0b7890912020f6423483c909ce0c6440889070922006c3b4805508ce) (ReplayFast.packedGroup 0 0x4848001121e000c003890a8007245400280030a4e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408100800600000804000000000000000000000a000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408100800600000804000000000000000000000a000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408100800600000804000000000000000000000a000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 85, 87, 174, 183, 205, 206, 219, 228, 235, 242, 250] 0x40408100800600000804000000000000000000000a000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
