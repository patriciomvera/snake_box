import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0xc21642b819) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x15a29416825)) (.fork (leaf 0x110197) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb155b2b4)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1962ac45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a81d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12689c)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e88c)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c6788f)) (.fork (leaf 0xba1542681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xba15426845)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb956b236)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0xea19431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfe5f525e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be3446788f)) (.fork (leaf 0xc21642a819) (leaf 0x106605262))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0xd219c32829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de33c5788f)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4748b1)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434851) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x130830)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b819) (leaf 0x1318b2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619431843) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc4087f)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x13625c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xff5f73ec)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc21742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11b806)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c871) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c7250)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1025fd3f8)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21642b849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xde19c17827)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1101d1)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e440879)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc357f23c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14620c11803)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf8dea25a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd95ab248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a859)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba56d236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b434865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c5b8a7)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfedf63ea)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b21642a849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12781e)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b846))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbf57723a)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x101dfc260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b21642b819) (leaf 0x105e04262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe05b924c)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1da1b435865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x16626c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xc217c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x720d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x114a27)) (.fork (leaf 0xf21dc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3184b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12c828)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10613f) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2644b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xffdf83ee)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb8569236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c4e89b)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f82e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e234467891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x122894)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x102dfe3fa)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0x1b21842c857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1941a825)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0xce18c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c440871)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf85e925a)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35469855)) (.fork (leaf 0xca18c22825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfedf625e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21642a849) (leaf 0x106605408))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x11318d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe0dba372)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4688b1)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf45e1258)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c678cb)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5388)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434831) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1308b0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21e42c857) (leaf 0x105603262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2b44e88d)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb836e)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141f5)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf825e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb7d68236)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x14227c4e89b)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe2dbe24e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfcdf23e2)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 21 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0x10218428821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d82a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x102dfe260)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b849) (leaf 0x131832))) (.fork (.fork (leaf 0x106131) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644b889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2344580d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f44087d)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b435865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x105169) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1a432825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac2782f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114195) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21642a819) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x1358ba))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4f897)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12789e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc638a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1025fd260)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xc21642a849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb4d62234)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe05b9370)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61bc3584b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x12223c46889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678c7)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb8d6a236)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12f8ae)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467851)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11e80c)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf75e725a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xda19416825)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1035ff260)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22ea1e3c73712e61d8a1e2c85f03a50f0e4d6838514520e021c2c38513590f0639b89b28777081429f43b985be0ac21dbc43f09750d061a0833d03950ed623584730106123c0eb433b868a0cea1d9c9750ec50ec60f287310d521a921d7c963129d0eb615e821705590e7e10482b0873b0ac450d82aa873707544d4439980122624490896f13310e264148a6f10590dae4d9895514f625421b4c8f111e6074a1aec4410a0d0d6e32789a286a7222c1a94359918622fc4df435782fe21ec1a9c88d03b10d1e32989a286770d0c0e5433993521c0453186fa866f047408f81d6866b0efc1de81ca866720ac4d6417f935e21dc0bf887a8663211c45b432f87160e440eb432d9c623902136c26d19450cae1368ca0863309b464f431784da3272189c26d193508461088bb8862308445db430d84222ed2185c21117650c161088bb0844308845d5430384422ea2180c221174d0bfe1108ba485f708845d14225844a2e3217cc22517150bde1128b8885eb08945c342f3844a2e12178c00b16f90bbe12c8b2485db096459142eb84b22c82170c259163d0b760718b028487090c57942d384862bc2122c24515c9096e1228ae2844f2b5412d8227158d0b4612d8ac2859b22cc53988b6858b258c2ef8750857f25c43f688fa857302bc218810e856f0cfc25f42a190ae235c458429993521c0452886fe852718c44c68798851f1ad437f4287935a137c194837c850b32d465b82838fde0cac4d6426d992e000464c425383a226a211ec10f004a0452015c9ab06be00ac1b3423995f62bf4119c5e1135d08965c081e5170508865cf86c11741087e5c78a01172106865dd8bbd032b06540d089a70dae26a2108cbad03d62eba081cb6d16d62cfc4fc8b4081cf040c5ab400b80162d9c5ab810b001608dc12c8b6701ce2c545928b37001609640718b6701ce2da45a68b4f167e2d045998b2304da2c4a085cb2913ee2caa073cb57161627ac586400b8506039c12c8b27046e2c641298b0904862be4085821f044208941198211001638fc71e8a888017002c54b421184222a92119c239155d08961198abc84430894566421f843e2b72085c23d15d5039e12c823701c6090c1228b3b167a2ca45958b25162a2c5c5858b0515e62b94085822704422b145638ac1156a039c559410b95aa2b3c085428384b208dc0718b5116a62cfc5a0826b166e2c9458b826d96062bec4f18afc84d72d0459f8b2913e62caa12dc25b1562076c559425b84422ad212ccb1b03d22c7211bc0e304a62c1a071c25904b608dc113822115ae2b645688ac5158e2b0455a80e31565096e1228ae684b3090c57a425384a6091411e8ae884a7090c57b424595be000c570424395da0784577423d843e08dc56d421f844a087c56542258466089455d4233847208cc5564239847208f471e8e3b150d08f60058a94847308445514237843e089c564421f844a087c55c4225846608945554233846608dc71d8e39150908de0058a92846708445504227843e088455b421f844a087c5544225844a089c71c8e371505089e0058a90844b084454f4221843e2a9c11082251c6a38cc53f422580162a32110c2111535087e10f82211c6e38d4540422180162a3a10fca9d0423267c54c400b93362a2a004c0091492002a103c009148e002a102c009148a002a0f9c0091486002a0f7c0091472002a003c009143e002a002c005139e001a0f5c005139a001a0f4c0051396001a001c0051392001a000c001138e000a0f2c001138a000a0f0c0011386000a0edc0011382000a0ecc9a1133a26ea0ebc99f133626e20e9c99d134226da0e5c99b133e26d20dbc933001506ae498800a830f239c00541859006001a0c1c801000d06063fe800682ff1fec003417d8fee001a0bdc7f5000d05e63f9800682ef1fc400341758faa000a0b9c7d3000505c63e8800282db1f3c001416b8d9a001a0b3c6cb000d0596364800682bb1b1c003415b8d86001a0a9c611000d053e3078006829b1834003414b8c16001a0a4c609000d051e3038006828b181400341438c06001a0a0c5c9000504fe2e28002827b170400341378b6e001a099c5b5000d04ae2d980068213160400141058afe000a079c57d000503b62bd800281d315e400140e78aee000a071c5750005038600385730009037e003857100090356003856f00090316003856d0009030e003856b000903060038569000902fe0018567000102f60018565000102ee0018563000102e60018561000102de001855f000102d6001855d000102ce21c800881530cdc00240a1866a001204ec333000902661988004812f0cbc0024095865a0012048c3030001023e0c3800481170614002408383020012040c17f000901fe0be800480fb05ec002407b82ee001203cc175000901d60a6800080e7052c000407182860002037c0c5000901b6060800480d702fc0024069817a0012033c0bb0009019605b800480c702d4002406181660012024c07f0001011e03c8000805f01d4002402d80e60012015c06f000900a60368004804f01a4002402580ca0012011c063000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x269a03bc00300ed06b60d689a6836b06d44d344bd897a26c225bc4b7136112ee25d89b0897312e44d8458383ca1a9217ec00705f90dfe1bf89ac86cf0d9c4d5436586ca26aa1b0c361135512fe25f89b0870f0e1c4d6437d86fa26b22c0c951136515fe00489988adb25344d944fd92ae26ca17bc95313650bae4a789b2848b13f44d9410b83c2173a021c0431355033e17b80cf16ea2db45b5810b019e2dd40818b6b16da2ddc3408b5716b62d141228b2901b62caa085c9a30249033e2b682eb16ae042c2bf856d019e09145a38b2d05c214d411c82d304b615541688abf13aa2b022bfc56d13462d045a280cf0489042e59f8b4502160912067cb29019e2caa2bec20905b60aca0d7c1af134d15ee4628625059915e61a4834b039515de4d989730e6e14322acc9b1097a12ec4c885588aeb2fc43868bf28ae7112c0e5428f93521c141474571913a228c4df4381935a0df41c0831f005b00b40eb45558aaa2b4a175c2eb16bd12a62548e048adf12a4701456d85d62d8211cc23915fd14d629a8b0e807f26ac01f802f06c115ae37c89a88ad3093450182508acf342c1c98d0c8acb31043bc8c428ac7353c4478d5086bf26ac1af809706c1158638c820303b200140eb455f98fa0b9463d455d989e310450e8c428ab7227c4df436386c626aa2acc34d116113a627489271359155e4d584b586ce274c1b14383897a28bc25a435986b222da178c315091e11ba07cc9a301fa274c07c42ed83260aec15742dd85860aa2135c22b0452072a12cc9a90d7e135211bc193055108960b184da84430e0c4d6421f888e1324235421183b6160a080c6b70ee61d9a073c84f1096074a071c11313d2046206ec8b514ea22c2005c21f0aae08441108243173a089417682dd0016038c11b825916fa2dac5bf8b2904d6039c5958b2916da2dac57d8afd01ba18f44d140e796062c5c0738b2916d62c2c08040e7964a2c4c5918b39169a039c5b142dd85ba2ccc178810316910bb6178810305da2d345b2800b16fd155e0d08bc6843f2f6c5ec85571792087c5e5455784862e64181831105f306845e2424385f2155c1758b6504860bb45a7455796f60bac5af8b5716f22db44fd8b6a85d7090c5a58b4904d609161138b2e8487089c16e8b34844f0bac2ab8559048609142aa82268ab308e458045578a6a2c422aacacf00ba2b422a9cc89000e322a2a8ccc3000a33122a7ccd1069a334a2a4cd7d086e35ea28bcdd5099a375a254c4a91c02145c6ff44a9895226ca2a0ce21040e388a177ce29001238aa176c2dd16720bbc29a823716290b76176854104720b722a0c535162508e657d82391346026c57e453f878a074c40388b08a7b10fc1da453b8d7e1ed43b5427d988209f4621453993660f9c1e2894c8a6b2c2c0588b0c8a5f2dac5b686990d2607621e3c6bf0f6a0f1a296c5850c95106e442841a83ab26cc4aa895710be0f9a0e8c9a903a201ec0ea452b83b2149e0f481d68a4b162437545218d6a1bf21d4c8330751147e2ed8750893336ec24c8dbc875320e40ec415b875226aa09ec9a90df6056c09e81d88a3726bc28c8a7710f9146643a89ae82b726a426a815b0df5144e1d583a103ad14464d487bf0d721352287cd4f1aa222944d7450d9366253453b89548a170184032824a856f26c426f82b6841b1b9c4d3420b841608340e5402b93560d9c015847308d602a404181d68a1319444d14505841a021202ec05f00ba26a2280c4cb089211aa27fc48f0922075a27bc0d101a6072a279c45908ae072a278c9ad07060e1c4ed434d9362202c1a689ac89df0cbc1b044ed90ee26ba275c26503ad139649284d489bb228445381d889b7092c4ef824e899b13344d844d58dee26a2269c9b1097a28c425b439d85be06241ce44cf91a623744df405f80be16a44d644c5889a12da260c11903b2001419b44b3889a1152258c71f0e4626fa256c9a9135a1084273839b06fa074404a807b03ad0f1643083c4895337fc7008965135d0f7e37f8a4d0df905363f28411028b242448789be8287268c0a683df028605143244033806626aa253c381135910664708418894b2fdc6064269988209a4621449f90fe26ba241c92908c10f3e22383ce89031efc2fa873b07d1053e2e883ca829b268c0a7814d0c9111f628e824e88eb127c4de44678cfa1c6c3e6446591fe29bc48144198f8e1062230c9b1096a28f425c4455896a26c20f9cde903e637aa220ca1705510f4616d8118829305241e8443b9b7636f448a891703b110e63df87c3022510d64f38112886734a469d442f9b0e07bc6c4441f9c16107a212c7e503b1108e53d83da884326b42738380840b081470a441f840a384a20dc857116d0ec636886bb076110664c48998882f25bc4b689be882b0aac50a82a688271f940c0841191fa29f4480440f8c2a173a202c625131a22da1ffc6d30f5a0ff638386fe873726a4273839a87f71c1c38589be87f336ec2498dbc87ef225c4df42059c1e081470843f38d7e23ea1f8c7bf07d10fb639f873d03a50fae1b4894c87d325cc35f876287cf1cec39c81d287cb088c15343df8eda29b43b243db8c32237c45a43d98dee299c37c43d58fd223ea1e9c15303b10f3e4d9820f079d0f460c281d886af0d5c4d743cf8a2a140a1e6c369057d0f2e430873b0c3e173a1e4c85711ae)) (q (ReplayFast.packedGroup 6 0xb7c08746958eee26fa347cd471ab1021e043858e8d1b35646b3468b85be067c1534325864a16b21f2c2db07c9122e24589bc8d130b0c1ce46878eea0762342c6d10daa074a341cc21186919fe20c89b08cfb1acc3b9876a8cef05ac0ae876a8ceb26c40c986739362132c26945f78bee042a338c9a30bbe1e942da466f9362067c22a466d8f42195a335c79d088a1e62333c4e909ce1532330c6b70ed5196e3ce86578da61e6232ac4e90971194e2f786790ced19464d4892504b1193e4d384d102c2193c0cb81ae8c9f269c2688161061e16640d7464d8dbe1b740e9464b883226a437084b68b33063c0e5417985b20aca09ec54d0b3205e409e44458db61b640e94443888a110c0e5464986c2288c1b246439346177433c835a8ae7132420c42338466268a20cc4b7141612fa0f1c4490ae505a60b48592835b269c26b8161035a281c0d741df83be078c0eb40ad815a023420c4155934e0b240aa81ae8c7b132426241a3806e068c2c6463b8c52042a0bac8c7135d05ce0b9817511f50c6e18d89aa8c6b356c6a18d2d1a6518ce13d82468c5f13244d8843f056d189e264833f097518866d08dae862f365c6b983168bc3354c6b145cf9a6235122e6cd311a81172e6878d22850b0a1467d45c999ca33ea2a9cce51a01153e2a9854e8b8f311c62d45c5988e3182233c4671861158660e8c308abf307461b4305860a30320d0c1a117d115465e78be88a8306845f14313979e2f8a17fc2d30abe3442169c2850aa233f2142c28505a60bfc1898cac850b0a1467342d38a820b4c2e78c728a8314ac2e68c5c8a57145c2e58c488a2f119c2e48c3288cf119c2e38c1e88cf0c142e28c0e860b0bec1828bf885f7068417d8be483430bcc0d08bd08063003c00681db00ae0d0401840078f46001c23343ab875620dc42083a10a5512a638981fd0ac1053e0f085eb029d089e11385e084b7089c5ad825b0a822dca179c22705e6145c5ae41f383e612a22e9c1f30ba515562aa85d28c3b36dc6e4461b9b72371a30acdb71b8d184e6ce8daa8c2336746d4460f9ad60caa306cd4d1abd182e6a58d5e8c1335346ae46079a963572302cd291a79180e6838d1a8c03342468d45ff9a1234722fec30d19e109b6633826c8bf731a413645ed987e314a2f4cc3d18a5179e61f8c548bcb305c614400b801630122f1c00b180517865ad82f2844f17841138b308bc32cb45a342ef9c320bba188ce1705dd0c0e70c8e1c85f3385c70e40cf819e2fb2168c0cf17d5002e067800b17dd090e1688bd2819f178417c83110606033c1218b9a8bc30b445eb45db85a22f52177ce1b05dd08167068204895337f425445d39bf612a22b7cdf90add17466fb856e83e7374c0f945559ba207ca2a4cdcf0aa914d66e68534865735e419543199aee0c62217cd75085e15246c0442f885e36322afccf90aa30a14671430d99660c32185ccb106150c0665783008a9f32ac17f42858626153c2a88ca9050a32e22a8c551198d153e2a78cd484db31e413642f598ee0bd2170cc7505c1154e63882d28627173c189855318de157c63f45538aa632322e7cc590b9b31142e5cc2f0b93306c2e3cc0b0b8b2fd4182cbe105f706845e642f396e2096a0d0c54103420c1417d8b9316de0bca0d0c1a1177d15065ac8517965a2d0a11ccac104710cb655f823885df0cb417785411c4d0bbe1778e2e865b0cb428b85411c49145e1778e2c83e707cc6f385171bb907ce0f98df08aab15546f285171bb515560f98dee8a6b14d46f185171bb114d60f98dec86570cac2a48d84865710bc6c84319863215246c14319885e363a18bc3170a9235fa18bc42f1b150c361868317050a330218bc551199d0c362a78cdc86170c2c1868285197d0c362a88ccc8617153c66d430186020c2c1428cbc8617154466543018a9e336217fc2ff06020a1465d43018aa2332217fc54f19ad09b613682ff0abe321a17fc55319290bd619582f50abe321217ac55319250b8618c82e10abe320a170c55319210b4e18b82d30abe3202169c553191d0b46168830d019e2e5c18042d183422f0a12dc25b06160bfc17a8b9484b706845e0423985c214d411c82d304b60b442aa458b8b16010c4d1452d9bbe13a46f044c19ae235bc46389ae858317ec05885f30981066e15e82bb058214b44d3415183ca066c0b481508b870aec0b0824e8ab7353c6a8850f0ab5170600088070fd21f5a292c19305b914860f085d30b9d14164d487050a4102160f0808d010913964d387090a49017e02a89a900ae017c27289ac88330784282430780020c3c221830683df07bc44e88ee8013002420c440f83c2103a1e5c1e107950fd615e839e87070e0c4d843ef87ea27a41f74347934619345298346836722cc52f88ba8363269c0d889fd036510d621a8116876323cc1d843ff87fe26a2063c1e9018d16fe37d89a88a07140c4d944fb89f626ca2dec0070f9916ee37e89a88b731bfc4d445b780021f5a2a6c8251359081e103854c8b6b192c4d145b38c9a268a2d8c87d135d16be43c89ae873323741cc45ad80020c1a2d5c87b135d16a60f788ee87130e244d645a7905e26b22d2c8271359166641489ac8b2707940a8443d83de10f22c8c1eb0d9d163e0f0808481fb03f44d140f581ea268a07bc0f7134503ee07d89a28b1b076c01845878362) (q (ReplayFast.packedGroup 6 0x16a2358c7090b751a8e35886a29097113c22881ca86632314198484581ae03640e54843822a276408b44c1898218423c4c3a502b626f2126c2fb0f1212943718bdc8233231445b4065822a276c08c406180c20194126483f9346024c07c47859aaa10be3c28d65085d20f619f89aa90772fc42588bf283ef2fc40fb8bf280d701ac037824c80db019c036824c9073268c1ad8a4b0a111bbe38486ee905f1edc3cc46ad803e007400b84eb0d5904a65b68b6b02511da603387688d1b1a3418c415b9a16056c68643a59a1a342c1d289aa8bc3342c5198d0c862f178418b480390a226ba3b4c06d0495140e4d98245146e140a3b3c9a9033e200a349c1250d26268a127c76914c21d9a034c24900d2093a416cc2d0aca30d462546eb93462d0437542a1854229741e4482b9176297445846fd92c61bf2356c3370d5913ae13184ea876717e439d83b28de3069c0068345006e209a263c4c70de11576628855d185a30d2414c2af13e20a9a253c9ad0442289c2534827839613dc2c648258b421b542c282109047096c36281d89043213440cc8c51165205e06b881488eb36ec6de849908e91f563ea88b089df26ac26484ee840313244d541ff83fe08044de48158156163a408c0c90196072a25ac4a103ae245425a480b883a26f201fc35f007e075a402c77d1b49200e2738252900317740ec47ff89ce189a3fec6390c6e074a3fdc10f13de04423fcc33f13591fde403860e8feb016c21047f3920a298c47f47d193521f443cfc9ad1352014c27384a7005e0e6a21ac051086908ce3cf85df0b69026e04d82328fe3129c1c284e9050623ea278c2cd09e11fbe397896312b11f8e39b897312b1000e001840703ad13be4d5833f09dd1f7e02881168fbb02c405783c68fb70564124447782b2164c23b8470896b000c0ec40998132028425a47d989ce26b23ebc2a111ae1f56404853e8fa70b2412447d180b612b23e7c15908d51f3605881168f97249415f47c9807a075a17ec2e50ed5048609082fc8f8f189408f89a280c7044c031810e8f8b18e41e2462b99ea345467085c88bef18ac2fb47c392e615b23d9c11d014e04523d8c0f500ce03da0fecbf117e607f410181d680ff06bc03f858683ab26cc4b981d481030924040824c8e83048409189bc8cb71eec32d46ff934e058401c86fb832206ba1f5c9b312e60faa375c2f30e01183e46f86311161176e0ba8437117515060f581d88a6b26bc4b186fe8a5b26bc37d85ae860b14b45ee89a30dd62d042a089a9094a1c9c18242438a5a2f7c4d489a717961b8c1218be717f51306260860e862f1d042608316865b0cb429a442f898210ba2a7c52d0bb514ae246854e8603123418042398a5a08e42958c608617123418545fd891a17f2168c52d05a11eae2968242834308e429681a0819f14b406742d38a5a123411c82d2850b08e4296848d0509119e296823908cd145e29682390a2d0bfe11c852d091a0bfc6914795847214b42a04793847214b42958c5a8f1314b411c830485f714b411c82fa85e714b411c82f2820714b411c81028bcb002c2f24555865a15520f9c32d03e5174e19685d28a930cb42a446138e82184a308c7410c210c662608318865713046b6832a8f0b1d046cc477d8e82366a3bdc2db07e900a60d78029036906760cc819d03951de60d281a703951dde25d8a0d097d1dc62188115022602ac02b81ca8edb269c1618193035d06b64d38041059206b21d5cd0b0756343237ec8c50df91026620827b18851006200840913791d864b986bf0ed51a065b6868116d51d7e2a588b68eb3067c16c82ae8eaf0b6c06682ac8ea708e429682fb094a0c142ba8bde8e9b231431188b2871f13440c984b7147e12e21c6c38d071e26f23a5c09b09d903ee4d180f713be03ea3a4c9b109a2062c25d425181260994128474782c2010426b81b88e67159c67f8cdf19d11c7e5f886e30e3e269a2f1cd131a2a159c66f85c8801714b42f1874717ba1d14399800a8e8f0b4400547458dc62f223a0c9b11b2611346ca452d971e058c5c8432d8a5a26c211cc7410472162c1964741934e26ac196804504711cce12180ce8e6318ac2fa810a8d4f033416f86a68e4f15d45e5471b934e00d42658161035d013602680330b191a2606686888e032db40928b6a82fb05f448146ff935e0c6c37ec5df09d91bee529849e881f17d420743d9833e0b7c20a40a387b226a2043c0a3010d05f60be88fa8df30b0c0c982aa8def26c40c984cb096d1bd604581d68de726a438286b305311bc626189bc8ddf1c140ec46ed9b8637141fc8dad1b6116de3ec85b683eb2fc40fa8bf284b731043bf8c42844f15d45ef83128207089c081825a827304e417e46eb865a010c11c46e99a261b9e6748cfe8dcb2fc438e8bf2858b1aac3d282c48dc72fc40f38bf2881b353c2068d508dbf26a435a890302ce16e236bcda31b611b3e17c8310825726a412c86bf02551b365f8871917e51b2e61a86c9983230820b2c9a90d661dac0b285b88d8f145428346c598821e0462144dd9a9e13746a846c382c211c235cc2d505c6122a357c213042a072a356c0a5018d1a9e161818905551a965f8871317e51236652831b194d122e246848a8d471a9c2c1412b825616e234ac7710d2919863b986608d43160c0e9469f83b20d4c3f188888d2f) (ReplayFast.packedGroup 6 0x259610c873705760aa2374ccf7135a26ac67085670dd1258646285b492bb1c4c2b549558f2a25524abc5a104211d6610487588d9f07cc2b786ce880f10340eb8d4f080e35424aac4a50e4e09322f1ccf7135a33ac67f85e28007353c6a8840d00061372207c5d7081d1c4e389871903b1254e620827b1885244e0f481d88097058444e40338066012a486c90d122626fa288c9a90b4614424a8c729081d253e48a81d8926320dc0ec4835908e235c45c46958eea1dcc34a883503b11b3e102841f0d9d18866d68db10c4117462e8841e925b2314423861911b622e248dc84711b6221a44ec52908d51fce49687f2849b24b448d824c860b246c49683048ea724b448d87528b9722742e54239923624b411c4605913a1812219c89d0865068648d81a0850b246c496828488cf246c49684668a2f246c49685168f2b246c3ca4793923624b43c942fb92360bea081c91b0205129649684a48bcb24b42f2400b925a002c60b8c2a840b24c4102441f9262107a4a6c89d1a49252e4968c14929324b46084947913a349a025c04b0b191a1e3b98686807300e401842ff82c2145423542d3925a227448d82d30b9624cc17f494584d230b249fcc4d18321582139c273137917162e282e082af269c02089a702ae24ee26b81ae926f14442cc48779366213443b493399ea178467b49319c0e25f4704455d987615723fac7f5135909ee13d827703ad24be10b8502925b301c10c8c0891831134460446f88e6280c237492989d615a2493c4e309b20982491c0930ad124864028db28b33201c40481d2832f065c2cc458b8b8e14aa277c9ab03ae00f427740458b1601144d3491f867e0e344de84d9070d20963118809104924760f18779096d0cce4d689250fca20242d083328fe7246c2ba89a703fa04a412646eb85b6064c16180cd0a8e0aca128c16104a1061622385150d0105ee0bd81850fe50946164825082a305640a842f392360bcc375491b96522cac06d417782ee06043f946c38e2a340a340c4cb0d8516be223850284e30cbc138838c8a3326bc28c8a750b5d0bce17981030d022d5a48cc9b1088e151c33a490f9362132422387769213064c26884b892030b2c3c185e68df724045388902846f0aec10b8236804f0c6c3094023804e008c1b145098a120d6c41c8045059606ba01ac9a7006a1bea2a0c40711421502289cd0b0a263432445c2e11896317a3a5cd0b111634321cfc2bb073d1bf64d180fb01fa05d43a546138dfa26ba170c61305c114ae309852a85eb184c17a45fb8c2617ea136c61304d90b4e30982d2850b184c14242ff8c260bfa2a0c54103ad080610089b0863b0c742d64905842e0af42f3448982de122247fc9b312c621242c048f989ce11821d7c9b3109a0eba47bc05b0d2d23be4d9898d10ae15b2476c21d077e02ac04248eb82be124423848e98ac634fa364cc4f0aba159436442fd8556110417e444d889a26c2473c84d135d1ac64d4859b0d6122d64d884d1032612da390cbf10e422fca420cd0b10823432325c9b10da622d432548e588f236b2310cdc11b3e188244ccdbb1b7a245c44c48cf923e26fa2dfc59b0e1216fa400c801135d232e00281d88cb72634397865a80db01b441f40ff812603fa464c08308e523060ca84d2900320041ab46ad85ca096233cc0930d5916762ce8678917b26c4268819309a522d626889a68fc726343f1426184ce09844de4221935a0e1c4ed82208b231aac3b987050b2122b617287b5075922a64d182bd114b268c08e883e9017109c40546918d7a160a321c9a30c22292c32141ef8d2207ba309cc6d059631aa067c613019e228c5f340cf819e2ffa451cbf117e62f7c5088bdc913b348468f8851135d22666dd84b51b79225e50982468c5b13a426f8902879f0f3c4d946298c5218b40e948958bae042a035c06d00c301ac03080c691272f2c2a889a717f62ff43718bdd0625110622082aa9033039c40c48918f8223744bb857e8cc325cc39586610d0e1daa447c9a90b4619e20bcc20902f11fc630b87988f5310bc3cfcd551aae158c69f85cc8efb0af427b82a887ef22441fb46118c22268a33cc9a90f7e0962308c5dd0cf214222f6cc4104ee310a2f3c2a913ea0aba281c9b30a2a140a2d9c5ed0bce31046218c39143a30b227dc54709e613ea0a5c5b3029616d2246c2bd042e0aca20cc9b305d629b427e42b7856e152c4d842b7931a0aa209ec9b108320adc25f84e902790cae195848c86030cac30842e185c20c02168c2d117fd184e0678c00891b1df4309430d8efa369a185c30b091a0c346794717861633ba38ac30b19d90c666b48318859f26bc26e87170e2a156a165c2cb134e0b3c3d489a287870f0c3f844ad8f3e12b23e1c9b304321f0a3f7c84d0fdd1ffe3ff89b08e8f0b243a3438f871e26c2325c64b1361189e31389b083470d140d14099813226aa2fbc8590bed222e41b85131082150225ac4a309691dde3bb89b08e5b1cb435486d90b05192632489aa8c5f18bc4d8471f8e3e2fca2a8c54f0aa10f2e2eb85f90795221e4628619116d221617b887f8a9626c243ec0a5022921ee4b884fc90f3045c4fa811090ef258c17b48759366151c12247ef931a1fba439c62510e31ed439b866c90df26c419d8863899212da42ecd670631016602c858c90b705f40ec4855919a)))) (q (q (ReplayFast.packedGroup 6 0x3ac08d4a1393661cbc105c96305d501ae275806b03ad05460e5820b02a11fc60cf87ff135507b63d087f0827707b40eb4135826a04ec0eb4a118106091a505c275048d282646f859901b909d613c827503ad281e113874513912816091843c9407372c2a4427b84f6136a035c09300d5089e2a889c9044e2472500c4470a8e139c41e866e93f7151c06689fa93fb057c26d808f08e1098e13189fc88ab065422a405380a627fe1c884a693fb057c26d49fb833e0b7c24649f9888e12fa4fbc09d09d50bae17b8a7d05d5273e62582f493971dfc465827a825b2db45b5812d0252272c09746fb8e2a273a35bc6b70df521de4d9898d10ed13a627489b093eb345c30249f38b16159429544678a56119c2b2858a92f3269c26589a7057625e22cec59d135127c62a3884d136527be223886e93db26a435f812b13cf1d8c4f3876a93d7033437c45258a4a08a4115882293d325cc4d486bf07d21d8409589e7828e19da4bcc161036920ce362840909511a56419869491b3269c26581610ed90bbe36482ef0d9a2722411c9b1067622d2177cc4f10460bba416c9ad19ee159c41647c185ca10522bfc8d912f21f042bf49e5869a0e3c4d54903931e26ca33bc90302fa19dc0ec49e38d5e1df24f0c2bb0d5e179a4eacb570de10bbe62786c908122752102c20505dd277e053811693bb14cc19a850693b70da43f149d9918a259a38cc7190ad504be0978b6c8633355418c4951842e04c6066813086ef0ddc0e9425b84b614ba498c7171a051a864a889a88c9b1934350477b93521afc09585b90e1e0762378cc2d18322f745e58b3f05e60c4c4d189a90ef615843784237832608dc4fa893092cf18644b349518c9a074c2d087b504b10326064895086231afc0be42f985f20c424ebc6b511f90e8667089ab0bd606346858d0d074217224eac1fd13911c462eb84ec8e1f1c3c38889be8de3162c12d84090de22db45b5852f025a00144a941318586062409849d182060c4a4e7cd03139b345c48f47a98b9e1ea24a8c0ab022d252e02e856a9293014403b440b983230842af840a928f35246ac452b9832145c2c589450a5509c6138826f071909f606a80c1100109ce6208c4304fa09ca378cbcb134e162c29586c5095312a45f845fb8022003c378430b8bf60c2a136c26d061517f62fd85fc860709b42fe4205840a0c0a17cc20505f118164a386049257251c69c491f928e34da168c2d11295033e067894a85eb319417a491d97fa2522486c91f1359216e107885a921324744d844fb89f626ca1a3c34713450f9606d83e48dd7088c3754901921226c232dc6310cb523b6226854b0979224649588908bb3213c2ec447f88fe36b22eac5d512a100c60658030919b086448041ef919a07ba3cfc0c911d91a8e36886a283231e7c4d74039832200e23c9c49b093a0cda21ac11f086909164868dbc813f14541224089813e0222295c7930a55272e24e849b03ad27064e08dba808f011c125499f8f6a1a36392879885c33524346423984720b824a6c05d021d08ce11989a2927f187c31181d292630aec10b82ae8d9f12942af41cf8a920cb436741cd839e0734071424384862522449c8931291063668a894c82af269c161818d02ad1ba6374899e8d4f0bcc3538b3e91a714a4276484196da04b45b548378b3616ea01cc0d900711fce45f88d3117504c616f82b2825f2dac09781308a4f36ec6de843b0946128429345c7861a36ca1d0c837074214ac49f89b70b8d1dee59f8bcb0ef6129400287f28d4b33844d589ad19ee159c4b646898d4a0eaa2dacd0b1a1a21044984137826e16d2315c2f30d122cfa16ec4f705b917864a685e10c5520b667f85ea873f0b6c1cf440b905a09a462544039a9e3544201840b137924ee4d38041127524be49789b291cb318c17a447f91ca11fc23749c997f625223bdcb3f13462f2c4d384a5049a1a9429744a989522fca2ecc5d90ef517ae689894c8a430b9c15c43778bd614821b9c37306ee155a4e3c313094927166998d428ef71ca43984407819a1dea0ffcd4f1aa2101c205840303fd270e45388989103054c44049c1908636f24ddc4a5184526e610485c2936f12942b045419a9e354420685408adf1adc48b8464883f15bc20f485b8a66216a4dacceb19fd15064538540934b350c4d0cd13133f253469945e38bc625324cec12b0dbd266e4d6831f07160e124ccc95310470014411493f97e22fcc0fe81e90e2520b6611882c8dff269c15d86fe905b30b44168c35127d265e62f82e08b1f12946118c34811302242c74131826226f21b2c3651355265629189bc84cf082428e82670b85264e19185ac93171ba44a6436586ce275c1b2485b90961b1a36fc6df10b5210e25084a303ad16fe2df89a88f3f34d46a1879f1a5918a605388428347015406581a28b3f18a40e9859f042100c601b8030930f02bc3fd498380ba038a4c0c0370b1925fe19a86c692ef033415e857c8f9f14543e745cb81620452142c28505a6172c4b7c56719bd25b62e485ca92d7268c4d5855701f202a419b47e78fce25aa3f0c96d09f91f0e10b87c28cf705642c943478b1219ec1a345b78fc216da4b5c91511f916963f288370b491bee48b86fa92d31d04071420d934e1c242c4820c87cb18941f2495597ba25544d4496791be22e209bc13706b5) (q (ReplayFast.packedGroup 6 0x1dac0a387628c5726c426489f88b2b14a428a89af109a0baa27cc9a90e1216542dd44859352165c384833888c3245c4eb43a98fa226b21c9c5f3111a22221c4c0cf05a21eac2a78bdd0c562f221b2c97b0fda23f2193c20f09b50b1e26489b0857f1b94489813a84a71cdc417402d8f6200b432442078f261d020dbc2c7040d06a644d885482df0b943da82aa826325ec4f640ed86d20752027c04f01c503a607485470c4a25444d140e981d226cc3cb86370c7218941b489a302621f0c42689ae81d31e4431b86390f2e0fac4f889ae816b0d344d584d100820d7a048c4eb02dd011642b88d7101203a445c80e9135620243f688d702ea02d44c789b1008a132404880b5131a26ac022844d1362263c264867f068603b40cf81db03520b7c0398829134623144d741a98d5e19ea076c84507b102464d485a1124a153419f88c1036d011605a898d1362263c4d588090fda235c0ed804501da06a41938809135602d44c6898f008a03b44d881a9057e05d446b81db067e204c1c982530daa269c45e836501222782129c9b10fda26a433382df00b6121412943278a9a13a4492838313520b7c1d442bf93621fb446b8831071213a419f8460808b26c40ba80e9135620243f688d7008a02d44c689b1131e26ac0ed819f064e28bc1a181fd05be0ea41c184e9057e1b0432884f9108919464c6898f082901164d485a1124a08442a68831008a0cfc1c9864889f31abc33d43a983c6035c20a4327816a26344c789ab1362076c264867f03c6035c1ec40b581d202dc05a87d6836f26ac2a6883104220e4c1934105843213e2074c80903b6188c31c80e9020a0ea40db89b10a8e283445589a301b626ac46b897110ae0fdc51588850ada19441a18a388ca326c44d584c9089a1fb4448844d13561fb44b889af0c4e1ffc432837b06f219443328888912322443bb41b7875226c451d89a9036e230c4d74a39857a1abc158489189d215321fbc2e505be19420dbc3a9115626c444881b6875326c440483c9131226144c781b6821f0dec08741b78c72188c4d1810501d2036c4d588090fda235c4b88857147220c42a68a3b1352194435f87af05ca16ec4f581b7134e0fdc28286ef075218bc0a64a3b8c72036c1ec4a39924a0f644d44a2b84320af450743f78be60fdc444410f86f2043a259c44d0ce91216360819f0cde12cc24282be89f313e42b64a0f81b61e441584a0b8412098a2e2c0a309d212ea203c5c5141a101a4e5c33b143524be4d984470a8e24ba221c4430cf5255602289aa8ea70bcc4aa424d8ea609344d3409f813e26ca430c05d0b460b6c08742d185a22fc406787ab17962f245078bf28cdb02dc5054277816e09da2c1c73d0b050e1e1c389ac8c2f185c336405380a626b22d2c5a5135909f606f827c8e63218439847498e9226c2332c2e50cc90a0e21b82828f031e044e54893945627ba113c227112521ee43d89b2946f006c00b813a8deb008400e813a82ab01040aa41b588e21bd40da4539936625cc29c4a33946626ca51ac4c90eed28ce1f383ea921326c42648908919323244d9495592aa271a518c31500550bae17589b2863b0d34100867e86130c2418e4a2d85961e8415646f580521bd2193c04506c1037631888df01b90c1e193830693df27bc449426b84d621143454a1b93621324223867e910f263450d459f8c2e167c2c2853e8b3f221c2cc885f0b3d06661a6833f12ce26b20b4c209033205640b44a2b939215d44494459832a12da16ec45708b213e416e49c797ba26a44d38bc90aea271a487c4e9121d096e233825b0b151cc639d8730945326cc395897306d5160e36c8582876b075c18a83b4944f268c01e811f01ed2896204813a843f058c187821e9443355c21748878b32183a408c17505990f4e3f889ac872b23544df40559022072c02a80e2826f04dc1e942e7909a221a12fc39504c105be0b782e704bd287e31c8637143b0da40e983c50b81286e426857a93bf0c5419b474989ce0cfc3a44613935e213430947d9823a277a3dcc7b9073113c616687d909e1282e35d864c8a03058428048b59362151c45a4a0783960d040ce805893df153c4d48bdf17ce281a4a2cc2118761b2249ac5471109238e28e8a0a9103268c2ee888106b518a608e8628848b09146dd45f191c617c444448ef889a111c2c0437f96ae1c043ca415183c605420fec9b1087e138425e41f5935a0dfc518838482772fc45f981fd134e15d44d481f5027519960588665021d232639b856c8edf26cc4b888ee8e37269c164871a8bdf25cc2f7876e8feb27bc4d8423b847608c42f34757926a24f423245c5857a08243ab44a5859a22ec205c8070ff908e6179854f17ce272418984a50816306428b8239128a17123e9c77912ed03f604680fc89632354258469184c601aa336c7bb0cd9126e0b087d28227044c0ee8336892b125424d87408b1b232423541dd8b1a1fd203ec08b00fa077213bc3690d21091e0af8277048d160e47985828b1b02541be4283850620741be406181260182065c0cb0b1918ce04986328d1b1edc3464a198f6e1cdc0f6438787160e1a50bc4330c0d28562eb883884e30e2c1c882709403062c0ef81dc84e309d41384387863e0e1a381c6ef0e051cb635e872c8fe328044d987f1089a26342bb43af93661cbc4c683ae81d7) (ReplayFast.packedGroup 6 0xba65e48193136107fe02b85fb136107ee616800b0bd216cc2b28c19184907e60ff81f903f6100a16bc51713e50a3e21f877708f211ba143c9a9124a1ac212bc6bb0f9509462648a30844b05040e9421f935224942df828f03b1054622887ce80bf017c4d84147811e136a050c49308e5017e4d785470e6e25cc02f89ab0c4a268c3cf884d014226ac3cf884d034618dc31c89db09e614a43f884c9035a26b40a881e50d7a160c10f81ca814318dc31c89a906d21ed435f84470992192405089730e6e26a435f87b50c92132422386390c6e276c4ad895f0a520da44c685470f7224940a387fd081605442db87f3068a192c3bd40a193521ed44d68431067e115405084e9097d02864d486bf133a028412c41479352249439b86bf0f6a192405f866d0dba058c0a3899d092611c20a8c7fd143e000418d87cf0395028602e8286812f26a449286a080bf017c47888f30ff9017e426805f0a521f8a02fc447041e02bc299854712e6036c28383bd077e18c431287ef1346098c0a889a90d7e025c2a3820f0a66141c1de83bf0c4a268c0a889730fde26ac4d489250d7e1ed42a3820f0a66141c31289a304c618e431b8631077e02bc39b897301b6132405089a30a8e083c2998507077e0ef41eb86790992268c10782630fc626a435f805f00360c5429e847309421d5a02fc9a90d7e1ed421b89a3131a1cdc19b81d7007a03ec0ba85db094a201c0f2866d0dba072c112805f04ae038a050c251014201744c3811704ae1f1c11283b507aa1932050c9a909aa028c37081550fe9025e4d68431086a025c274838102b20c9c4d583d309d5025e4d68431086a26a43da826304a2075c04b805d00ae135405186e10ca6269a04bc9ad063e10c40578987022e07d416b82e904ae048c04b80a901420eec2374381935a10c40e5857900ae1f641c0811687770eec26342518fb2094402e80a3134d054641381508a43016c290482f93521ed42dc482d813a11aa413c1a313551d9e00f8017057a13ac04982090ad116f63d185bc8eb3168441283f7134603344174753869a22e2366c0cd0869153606683d8826704cc2a646a7889a0e0a2f0c82d0bc217aa2e4c0cd066e0f42212c98d131e1d644d84147924a0f1c3b089730d7e04ac0a38165084a241a0c6c5eb031a24cc2e44677946e1c844cc440f8e76103a339c0cf05a21eac2a78bdd0d4e2f22329c1e30ce508ce4d1862504650ebe4d983af14fa21da323c369136507b639e87bb03d918fe1f3856c88af16fc53086b088470be42a5820487e32db45b581290d261d2a1d4c10901e60ce21cbcd4f113e35421bec9a900b61d9a12fccf7135a17fc301896f0e29092626581610492026c2844197862a075a0c5c39704bd04760c483b881ff047407f40eb8f7e2192039c9b100e6089c1798b3f1356269c1658193053901ce113818b135a10c40cb89b305e62cfc3d582cb0f420334039857513922f9c5ee82df00b626c43a98407141a139c1dc8219042608542bc837d06460fc441380b101d501ce11382f3167e03340c589ad086226a416f805b038626c411389ad1352016c1798b3f0f4203341658753141a1d9c1d483b900e6108a1d4c9a9033e0ea2211c2150af1070e1798b3f10a9062e0cb89b3044e0bcc59f863f11be26c40c58753131e04644d7418b844e0bcc59f8647032e26cc21189b1069a26ac46f863f0f560b2c4d382430082062c36682f3167e26ac3238423069a237c31f81c30b46237c32941c388ae04644d7418b89a227245f38bdd0316161c0e184b9131e04644d74457936213441798b3f0596263c4c680cd032627ac466844105ca19da211c42312cd065e11389b110c626ac4d384571362269c1798b3f05961e7c0cb829c8ca71efc32944579362115c1a189aa88af26c444785471362115c0c984b6911f13444d5488d935a10c402d832309ce0d241be48658b46237c32948638a8e1d4e11382f3167e1eac3d080cd07b21c164d48bdd0aea1d3a381c7a50f42306462b86b5928a23922bdc6c9187225dc616416793e215ea0aec16702ba16ea2f8c88d0be115f615d857c8c031d4c2b043d3867e0e1a06ac7050d6a038406a8703067224941e9430596ae268c38083048bff17fc30089331a05215e492888e86270bcc1894855823a029c08d474f97ce272222ec45d1b751d0e4d188c50c3e2852085c7430e9e042a3aec10305e62d5c32bc619168116b63ad875d09a90d7e1a185ac81ef1ed432b402d81ee0d7c016485192c2268a41ac4e9120120c638689a6905f0af4156478d8f161e34458449f935e211c24f4813918a20d23ebcc39189d1ace42089988b231acc2c847d1931a2082381c6d30e0519de1c78901096e13a422689730d7e19da15fc721057d1ec646188bf07f51c764d78175109a22da08cc84d0231169e2ba89a6826704cc2d341e783ce1c744d345038a5201a2152c9a705470584014429d934e058449d409f813e26c4224844b1089027e152829d013e2634281409f819a268c151834d054a0a7406d89af118a20844598851013d0a8e15182a50ed626aa3cbc8410a4d142628489aa8f2701a40da476b90c626c222ac33f0c9626a427384548ccf0cfc47c43b789920eda332c1750949140618785008ca3212c0e583350a630c3c4c9435d8a620d720aac155134d08de2a382368c93))) (q (ReplayFast.packedGroup 6 0xcbc2ab8315061e1a44277853f007a05d420e8427059a00940f181cb0ef219ec03882b304aa136a12ec4310d9a01ac39b859481fb26ac1c5825c80d726ac3b382bd0412282c035832f04b900964d182bd0412023407e8569004a249c253456189d21dda2a8c9af0aa21fc44d44551841e027c2a88243134d157e107809f0aa2090c4d34551832615f22a7c9af10a61c4220bc5290b8627dc340417b862a0d8a0bbc9af02fe05dc4af841682ef05ec0bb85b08a7f069c026453d887e137c19f8a3481fb268c15e80fc841f26cc10781d08a6314744ca404f823e013a290c43f08dd049e4e0812708e9118647e8461129d0bce17989c9123a228c189450792e618fa27dc6cf11160e24279c26908a113364e487450205131e02d84d486fb26a416f837c893f14a424f44a58ae21bba23ec313136d11b634a868688af235c42c888888ab187c44a4451985a26da099c34d067e26b446b8132888726f4130847c886b11c4511846c8207040c4e4891d11462742212c1fb17ce24743828bcb13a101e62f28078881f346448f440b9a3224aa202cd190c09100e68b892a87eb1c5c2ff43d78e2e34121eac7150bfd0eee38a8d0485eb313417a4389989a265a168c2d118490e061688c2680170b4400540cf819e30921a0c0cf00150936126855e867b09342b04327849a308a179c2f30aa10c16179854e8207040c2a842e9899a13a425f428f851e26c2085c10b13610b6632989b08527272c4d8427793221992136c3410ca1095e00984428487263443942278da61eb43cd879883ff23cc12b40eb8c3203aa0b3c99102cd07b622b89a883bf0cf429841dd8cce26c20e8c5af1365070e10c8a0e83431ce413b403381b20d140d3803282f3214c20741138bea1cd431d4105889a0412085c19f0c7903a6670807280f316cc03c40b583c621ba03cc6b504d901ce03989b1134e010446c407380f201cc07480b50ce60e2448140e9819e153c1798b4102062d5c1688bdd17be042c07489b313f626c2085c0cf0a9e040c5ab88df05e62d041c489b305ce26ba074c6170da6237c0f6873f0b3d02d6067854f05e62d040818b5705a22f740ff89b313f626c203cc073001602d460c807303860c0c2fe8c5701d230640e1830318ae26c403985fd00f2044c4d98179057a044c4d984250e4a0bac4d98963135d03a661682d9021626c205acc250b660c0c2fe894518ae02d462b89b103a22d5c4fd89a90da6215a05ac9b11366263415e80e91366263415e8b570c62237c066871d03fe2d04179854f044e1c145e48193135e037445280b503be1d1a074c1030a9e089c44989ef0e0a2f24439819f008213440748b4103ba068446f81290e3a26bc06e80b502c2077c0dc41ff91be18c44c68a190db21b6c29f83c50e62191420241d19362040c2a781d083f7040c2a7410b83fe27ec4d9898d021607ea0ffc7050a9e040c4d486d310ae2d5a0fdc79d044e27bc5e486d301d2267a0bcc84d135d044e0cf82bd0a8e027c0bc407993521b4c08989a900f2196c4c68c2710e607fa089c9b30226215c4d4411396ae044c3758103184e271c0fd41ff860a07ee611855c8387306403982e903f6070c0ff8079136107fe4d989b10225070e4d88406822727ec375870517921eaa03cc7250f3a263403c810b044e27bc5e480e901ed042e392879d02060bcc3ae8b5716821edc14988df0db21b6c1e285d50a7d01e63ce89a90e0a1b4c4cf875d0a9d01ce4d681c3013e01e43d580cf001601cc0e180790f56033c4d681ff064e269c08582431362151c4fd89a90e0a196c1748c270bfa0b642bd8c2d034a044a121c1c3064e26b404f80790f56033c5ab8103044e0ba461385fd0aba0b646118c2d0a42271a039cc19184a16cc2fe8945044e040c179875d16ae2d040398243019e3064612894503a226c2121c9b3131a1cdc12982430e0a185c0ca82df13620cfc1dd42439366263412982bd04861b8414e42ef985a15943eb41d193f626a45ee870517ce269c17786eb185a30e2089c2170a661e7c19a84fa821726c40e189b3131a0c9c4d3879d0e4a26b41e989a9033e016c16f84e703a20e041ea81130f6e1a3436d83d7078a17d408582ea87af26cc1c0898d0e4a19ac42f83ea822726b44d884e705be016c19f81c3013e10c408943d58e4a02ec36c86a904ed0e0631c863707020da439643d3931a0f3e3ce872501ee0ec41c0c7c5131a1cdc4b987fd00be23c42b6432783861c9419383af135d0c9e4d681ff064e0cfc4d84327936222d43cf84f284bb0c542ab41c380f21eac0678c57060607ec20389b080f326b403c833f136101e65e580790a9e033c00581c304ba26b40e189b10fe226ba12ec9a90e0a309c2d985fd05b225142ae8c2d1832308c12e898d0cb621cc182425d813e26c44d98bc90326151c246825d079d0ba60058c270b650b666138c390d9107765ab87010341070e03c854f019e002c5e48bcb135a07fc62b830303f616cc61387051362062410482c305b20ac406881e30e9101e65e482c3008226b406682e91362134403c89ad05d20e044d989b10eba03341798b411796070c4c68870838726a416f83ba80f30c9c1688bdd05be016c27384310386129c0ee832f03be280403c81b8877726b44d4805b0862070c256438192322f22193cc57060603340fd82db07e9) (q (ReplayFast.packedGroup 6 0x26b45ee89a912da1a24114438f93620e3c0c983450686278212bc213090e095a2cfc59f061a16d232ec52f0679196e39d83e70cab1fa41b48653924a088a328c5d30a7907ce6cf8da30b3e1bb42a4853d03e6108a326cd611b3e33d427f8d331a861e146d186ed0a7e0be429e8dcb0a91192e4d486bf124a168c3df80a28c8b279c2cd80a28c7f0da44f3463b92ea24943f686bf06d2241a31cc4fb11161e5442089528c6f26a42cd87188c6b30642c586b305ad18866168c35111620cc27d4153860a054a30dc9b312ea23fa1adc9630e5625cc1ad46178a7a108a306c4ff135516be2a885ae8727211c1c9460b837e0e0a302c18712d90e4e4bd83928bff03ec41f87c88beb151c33745ef819a0ee22eec5dd05e517a62a0868e87271fb446b83928bcb26c44fd45b78c12251c18085b68b6b15442da45af8b5e08122f0c609128e16ca2eec7450e9d176e34785b68bab14f417c41f383e618742c183f91b59174e3c285491b461bb22becda30af9174667083d48b7f15c46a184c10abe16de30a885d0aa224842dac2051b8616ba2d9c4c110ba185449085511b860be42d7c5490a790c36186861a8b3f0c346da4583900a186a2bec8051b6915ee6a48d5a8ae3351c305455f9a8e356a2aac5e50bd10d061a085b28017002c2d945519be6155229fcdf30ba514f66f985d08a0f26344d9448f8daa1d621e9c3d31365115628389b285a7111c1694257801e095a217c84f08a9107e29e89b0849b0c9c12643af832a1a9a0d0c0bb03410cb60ca8654864f0bcc1934087810e072a190c4330c1108ce4d188c504650c5e19089af12c60c5c226884d0fc50c864d88317088e26ca18bc9af062e1cbc1d789b113f626c418b8547063a268c31287d0862f24bc4d8418b887e14dc190848f031506466d68d3f032217342178da31b621bb42a481f305f2107c1968dbf0c4236ec6de8513062d14ce34385ee8a1f2d041bf44c7938236fa205c6e50e42131a201cd3f080501ae674806a880718d40358d46872f34fc3058d471a5a103a035c40300d6102a167c50f072e0b3a28fcb6d0d322daa28dc42f1b7636f46aa8513922e128c00144f196da2dac42086990a810b3e38782ce876b145427883b489ff33ac67f85e089e3145447544eb98861dfc62044db8042007c0bb40c38182030c0c340e181be03840c34017802e00640bb44cd99c2103a263c8cb027504ce3f68132895719240ec418d831a34ca244cbe70999110e343851f03b110962f5840a882f1b94297440f99d201c21f9c9bb0d9d01c61eb807087a70da42bb43c58ace1bea078c0ef01e215a21ddc4ff0a410d6e4268958867330b439586ca863f2734399840e85ff09a4445417b935613240bd42d98bc226aa169c44d0edd0b1e6758cf70bc633fc699840b1a9218341808d591ab60ae62b18d3f1a85063e4d88013001e063c16c42b1869a10dc4584175869a05d445942ad85de30644a242a399d20eea115c05d098d08a618989b70b1633d44d6896d07e20b4a050cceb0aa5017e4d680b9017a02fc50e83c50142017c4c689db059a21ac4d740a1935626b405080bf017202f450e831b0002151c264819f0546111c2a3822b045221ba151c68b02a22112130c33506b902861518261135223c44b980a113550a96172820e81431afc4d689250fd2241c18d84530a2a0b1c05042a3935a02e405e80bf143909864d489ad0fd223c4492822284ab132c17f422392e60fca047c08f1421022606b82150111083e1588a0d0559062e2708488830f16d44d58567135905de28989aa82db27d4035840482a70bcc3828bca829715d44e889b6827326ac4d182c90082135c01640f797ba1092038c9cd081e01ae4998cfe809b269c15d82a2804b01c450682891356132403582a500e2283404f89ab067e01ac02683910036006400b84c90a8e26bc4f8854b14260a7c14b82890a8615143f889a90da600944d780710fe226a42a38243136500964d18255007a13bc2ab86310f7605d420e830f059a00940f181cb0cf6056436085c500ba129c27484d9105e0984221870d02710356057823c80d726ac264833f00e2151c4d789f10a96284c4d9829f044601ac4d18167086203dc03889af13e2152c03589a30862151c4d98a1313560cfc264822302321f444628167053e0a5c1448a0d0a86151404f87830f0e1e3c29e814b135e268c462833f0fe226a406a805d0572266c32e83d31251035606a83390e12054c04d85dd02d9052e4d3897902c206bc4aa88510296026c2b489290316001418f899b09e201744d48713067103de175859501ee083c4dc84ab02ed03de4d387f10f4203dc4d44177870e13aa0b6c8cb1251054e38587070e7e26bc4d188c506b621440c3858507da0da40b681770a36054c37743d3813620e2035c0710a96151c4d989af13e2284c4d5833f099201ac39b859484471e44312859500d6268a107c1610996105c44e407180e2083c10c8223075e26ba12ec0570571083e038820f09b60974009844b034a05a44d483d305b2269a12ec20f0e5e09741d789ae89b7136c4d189af0fe2157c4d444db802200343e9407180e226ba12ec4470a6625fa12ac4310d9901c62a889a3041e26344d5833f099209744d584c9067e083c426855113461d9c15e898d0412027c31880710e6e083a038c5951416) (ReplayFast.packedGroup 6 0xb944a644f396ae34fc6d68d2d135e367c59f84cd126215c423b82290b660b5c6dd8dbd0252210442141ef83de0fea278c44713521efc35f89730992243c22c84b78b3a0da44ce44ab888e069c0d289dc893f26a412189a2831f269c026891912e6269c026818f136226bc33a84b30326112442289650a1a26344f080391355124e04d865f0a11121e51b884105090bb610482db05d911f64ad87e086bb103c4c5835c881b0b9411543c997ba0f244d4413d8c121e14260813c85eb30640a98c2117ba26a44d38bcb06261882062cc19167e0c4c4db80c51345017e670898b19d236b469f8d9f00bd013602689b305ea151c4d842f5809a26cc10b81d1136103ae60c8b3f02a630846168c3517ba26a407589a284af306459f8153184230d418280cf128a268c4e782f504ae18021f8c16509550f9667a89ad11ca1b0c26689cd111613ac1d5404d935e26b44d1888700990f364e784f305e90f264d38bc90aea11f202fc4031a66350c02f43a18c1a34ca1aecd330b6d0bc64d4859b0d7e0a1c14781950f810a3e4d489250d7e028a0d0c5d70bed013602689b0827b368c2cf40eb851e188202fc4c110ba248430e85b30aa236ec6de82f90946245c29e80030ba501364d789ad1352268c42688c5009a017c2a58547059a187c311866480bf017c2658193135226b40268925135e21344d1813d0b4627641a684c50f7e192c07589730d7e25e4188895c827b358402f84cb0576064c4d489ad009a24946d689af167e0c1460c80cf02a6315c03c894511ca1744696843319ea30845ee89a316ae08dc2f382090d7e372c0d085e713521afc4b98213042a08644d689ab10de0cec2248845027906865e586f10626188449884cd045201140d0425b9a9e354420689c2845333ac67f82d903f334cc28d405f935a269c325805e83cb07fc2cc83c880bf26b44d489a3134e209402689af118a213432d805f0a9616d202fcd2d167e0c1460c80cf02a6251462b88e5184226a44d3857517ba2f2418984fb099a01e42e88433134626b44d7804d124a209435f81a11a7e15c45ab8dad1b3e33d44d584770602358442e89210c3a07e428a8217088e372c02f8195034e06940f689dd185a26dc31a84ff03223384114405f934626b44d7804d134e372c60c8c571a5a2f2459f8153184226a42ba8bdd062613ec5ab89ab19ea0c14067894511ca133449288250d7e068469f847703f2017c22382170a2a367c6d68d6110ba248403c85d1086615c418084c9118a12dc1a6834505e227741f281e502a2096c40c42f19b5a18746b08b5718322cfc0a98c21135215d462b8bdd062613ec6cf8d2d135e33d46708ce9045233fc1f8819084b7074c18d89390a9d07e66d68b3f060a033c0a9894511ca133403c85d10866268c4d689a9124a209435f81a11a7e15c46cf83011ac22174490861d0aea2f746e585b31b7636f42518915122e14bc00182d70c9906861e583cc827b26a44928415098a0b9416d8644809b26bc4d188c5109a26b409e804d04b6186446f89e51171013609e823716ae05842658193087e26bc4d18b3f060a3064067815318ae01e44a288e50ba234b42198cf5135a30845ee89a913560bc46e5838f1ac2152c2a185450cce0e7c616804d18322cfc0a98c21027a064c4d189ad135e26ac1c7854b0cce0e7c6168c35118a213416686230c3e35846e584cb087e0584178823716ae0c140678c5700f2251447285d11a5a10cc67a8bdd135215d431c8931099a07e44d189af135a06844d541f99a7e33846748cff06ba34cc2018d4303e628cc1b48d510b82219c20c404d979625e402686f1062607e44a98621099a13fc699894703e6173c670848686bb2d5c60c85eb0742005c0618998851f1e5444582578a3e1aca09ec9af134e095c4d188c50c32190c4d688df04b626a42d1843f109a1efc0bc89ab0992066422c8925126e04f20f9c85d1b3e18243c2830103e5095e4d489a7135a268c41289af118a21344d584c9124a25cc35f82570a96151c166861f06d228cc2e087e90636241c249852084af268c4d689af134e26ac6b08bdd183233d462b8d2d179226a42ba8b3f02a6308418984fb060a033c4a288e5099a01e42e88433034234fc23b885d1b3e15c426084c91b962d5c21f835d087e035c12b84c9034a0a3a12bc86f04ae0e0a1aec49f1a66350c278835d03e513c66b08d2d135e26b43c28a211a9e354420685cd114e1d2c4d78d511a9e229c4d489a711421bbc35f89ad124a3064278859b03da15ac0ca87c089e32d5c4d489a70aea2f2462b8cf517ba2cfc2a0884105ae33844b6449f99ea30641f88cff19c233a2147c77906760c3c14741a1935224942648825087e23141e5863b06d2124c290831b143a1b4439c81a10d4607b40b18353093e10d223bcb57167e268c347855f1a8634cc27884fe86bb145410b835d077a0efc3bc87f508ee0e0a278c4f105ad146e6cf8d3f080615c46a1885d098216cc28d81f2830f17c40c343f199ea0fc44d6466781b60464539882087e313fc2f583f105ad199632a8a328b6b151c166861f07d5096e2a588df05cd08a659f8313185a30644db8cf5134608a427586c5030e25b4062c25b018a18d21d0ccf519c2054c6108c35111633a467f89ad17ba26a42f583a107e21e52243cbdd090e1bd4114448799ea))))) (q (q (q (ReplayFast.packedGroup 6 0x74a062c57509f6090c62b40ab815211ba04ec6d3032a1052044c6230155019e6a181f2800f26c4003892e8013111c4d38255030a027426581610a2a085c0c982bb0f25001e4d5804d0c5e26a40c789af1362268c003806700121134478891b125a25041a681a106d21a144d584c90eee13a42ce40099352268c0c78067135e001c2b18d2d1362013460c8b3f02f2358449688c5048618641a68dcb18ae190c4d58009060a033c0a980790c962514472825f086633dc4d487bf0d7e25c46d685751b3e30845ee89ab19c2159c26486c3029a2734242899d087620d42f08bc91a660c4c27d898a80e31184237406793521afc0c7804d00e2019c49e8943135e001c42489b1134626ac19f84c9121e230446283cb04fa0da4311874d066203cc2dd841b11061bbc20881810a5901c66d689af18322cfc0a98c2101d6315c4d4818f0aea2f744d88067046e2f2418984fb1a5a0c14067894511ca01e41fa84331b3e2d5c0988c2d018a001c35f87cb19d60f5c163856300e2178c69989470d4a173c18c89210c3a25c402689ab067e111c6e5876b034e06940b58d610f0a368c21883351b621bb402f8089098e073a0b5c447067e243c48488fb077a0c3c192413180ce26c402689ab067e085c223851509561daa075c49f031d019e03389aa8157187c1b440a5871203ac1e4406796ae26bc00385631b5a26a40c785751a5a26c46cf804d18322cfc0a98c21060a033c4a28bdd13460cfc26486bf04860f2c62b807911ca029422684b311820da425f8dcb17920114274831319ee097c27c84fb086613346b080ab1ac234b459f83051832033c0a989a3031e26a41218c5700f225144728007135e0f2c0528369008a097c2198563184215d45ee804d09662f2418984fb099a26c419f84c911821afc22684bf09d213e426281a51b9636b4033898b1a65019e6cf833f0992230403385e1108a149c218832300a20e440fa40ab985a03142f18d33128e17840f985270876173c3628486814b26bc00389a30796063c4d482430d7e23144d884c9009a0cfc4b880a5029a02ac4d489b1031e001c02689af1346358460c8b3f02a630840528c2d186a34b418280cf0486315c03c894511ca1afc3e5825f086633dc5ab89710ac636b42ba8d9f17ba064c5e483c9018a0e242f184cd1a66251c6e585e103e636ec6de85cf122a128448b84310a5e017c4a982848157120c11187eb0156036406b81e30ed502ae20a82e5026204ac05586de829b1a1419681438fd6088a052c9a3031e26a4121820905b602946b089a3135e063c0038dcb13521afc3e58d2d167e0c1460c80cf02a625141218c5711ca30842ba8bdd13620bb45e4831309f6133403c825f08661324026833f16ae25c42b180d901ae24240f1830f097e11bc274862d122a1adc297851713e6178c699894703e61a942e740a5854e06546b089a3135e063c0038dcb1a5a2cfc1828c19019e054c4d4824318ae01e44a288e50d7e1f2c12f84330ac630842ba8bdd13620bb45e4831309f61334026833f1b5a019c4c58d3280cf0b6c1048d9f0bc210c406a8a2d135236ec4e0852704ca029443e806709fe083427282e902c6116c12540ab919a0f9c2c2814280bf0cfc0a64007831e26bc4d8804d1346231405581790c32190c00389ab00130cfc27840079356063c05589af1346231430c86430c9605e44d487bf1ac2372c35f8973109a01344d8849f18ae306459f833f0992001c6968305019e054c03c894511ca097c2198cf71a7e26a42ba89af18422f740c98bc9062613ec26689310ae2017a003c63d0972120c31680090622028c4ce85970d0a07640b9891102d6242c0d988b9000e26141ca414d80a20e441e140ab935601345ab8d611b9626a435f8973135e268c462884d167e0c1460c80cf02a625144d8818f093e315c47280791a7e15d46968d9f18422f7419f84c9029a14542238237042e18ac487876b08b22f240d381a509560c4c19a826d185a13ec40b81e101ae02ac06283f5013633ac21980710ae213040be894306d2188c3a6819b01e61ab4107417d9a7e36b469689af1b3e23ec0be881f07ee043a0beccf70bc611dc42e89210c3a1a940c8414d9362013419f843116ae35846e589a90d7e25cc59f83051832033c0a98945135e063c24f8c5711ca01e469f85751a5a30845ee851b13621324026833f086235846e589a90d7e25cc4d789a3118a213459f83051832033c0a98945031e127c62b88e500f215d46968c2117ba06540c98bc9062613ec1fa843309e633dc49288250d62196c0be844d06d212fc0f0861f029e10bc3a1837b0ef20b340588879061e26244c2869b0d3a11bc0a684610dde207c2dd417d9a5a2cfc1828c19019e054c4a2804d136226bc0c7849f18ae239403c8c21135215d45ee819317920c4c27d83f5086606545ab8d611b9634fc6d68d9f134605f46968b3f060a033c0a9894511ca01e41fa84331b5a26a42ba89af17ba268c28f81ed05ae33dc67585e3099a24c40fc417d845226a435f897311f605f4412865b101e207c40e836b0a1a14142dd895b12be26240f781d8845333dc26689310ae211dc11485b30f2e0b5a28dc76b0c7a120c224844b11f6211420a82e505b6028c616805d103e30d44cd8cf704be18e42668931086615c402f44ff93521afc384812b0b76) (ReplayFast.packedGroup 6 0x1b0c4d789f5109a15dc173847d0a1a10c427e8c5711c223541c3895f12a620ec69689cd014a222c27d833906261d6c3aa805b0cbe2f7c14183fb044616f4467410f8c3226cc4b988e50e06315c12988c90db61b6442f85388213001c4d689ab00c626cc07989a30052186446d8119135d03ce43f81dd033e26c2031c9ad1356018c00340ed9116102460c84fb11160386362840a81ab17ac16c84db01c20afc29540c598322d5c0818c21186a2cfc062888b071200144a98841067900a6014892f1361018e4d8833f00c503160818c21167e268c61a888b071213ac32e4047842e145406b80d9108a067442580470cf501d62a383d880c726c427384470be9017e2858769022100e601c82bb13621d242258449108a1abc08e404782b201d421a4029935a26ac003802913620cfc26484e7033e12e43bb854b0a8a150c226844b0892017c2188845033e26b427384c9067e0b7c02d88f700c61084197827102be01f42348355135e213450387c3008d017e29488e7083100a60148547136100a600389ad135626c419f8a1a800f001c01489b30a8e26c2014c00700be00a44d18619131e237c08c89ae814b367c69f8571098236b46708ce91316100c699885d02d616fa014c9b11356013420f80a5134e001c4c789a300be18644d782e7123623146b0804d135200a450682bb131e268c30c829f004a0f1c39b86590b2a0922014cc571b9626ac4d384d7057605840038a0d035e25543088ce1167e0c1460c8069019e054c4a285fd009a159c67b86031a5a10cc014854717ba2f2c1898c211352239436189cd01aa13ec17a84a90412007c2498928814b268c02689ab1352090c62b841f1362372c6d6805f134618644d78007131e0b9c47088d5118a190c0528d9f1ac201344d5856719c22cfc1828c1900d2033c0a989450bfa33dc30188e50d8627d448d8d3f135215d469689cd0ae2130430a8a0d0a8e13244108c2117ba154406a820509f614f41898549179219a432f8dc302c21d0c284892110ba1a3c6a78d51114221a437783a901d902964d1843b068e1e8c3d3824480bf017c4d8406b8e6e26a43da89e880d3033c1a040678bd22172032c9ab09920cfc18a838b06cd017e4d1805f000e189414f82970512013404f8a0d132226a401284310fba08f403287370f6a21c43b08595134e170c4d78781118a1a64124405f9356013420f805f000e26bc4f889a3118a315c506854b0a8e2d5c4d480670892112c6e5884500d60e7c4d38bc900d204c2035c0071b96017c4d789f11346231459f83051832033c0a98945068233842fe8c5711ca0f546b0854b0a8e2d5c4d480a500d233a403583d702da0354696406780ce02bc16d89af000e28342a589ab0992013419f89a309760314333810e818b01344d5856700be019c6968b3f060a30640678153128a315c4728ce119ee1b0c4e683410bfa0f542198269135e001c6b08543141a152c2a284c9067e151c5ab8dcb0976136406a888b018a04bc13389a7179204c2062cc19167e054c6108bdd1352268c3ca824d018a2f2a06acdad1a7e33846cf8ce91316100c6998d430b7e096c0f940679352017c00389af13e2268c4628c570a96151c0348dcb1b3e001c6b08ce1167e0c1460c80cf02a625144728b57014a0d042fe83d519d20f5c0b68397098236b469f854b00d6262c201885d124218742a882050a7a15246e18dbb1b7a128c48b8d2d0006019a034c2cd0c46187c33240679a66019a02fc9ab009a107c0268431135e158c00389a3118a2cfc1828c19019e054c4a2834119c217f462b88e507aa35842a18a0d0a9615142a38d9f18422f744d48dad00be082416d80690892112c6e588450ee234b41cf825d01aa083c21989a71792078c15a85750626078409384fb03ca0d72034c05f009a26bc00389f10a9626ac264833f0a8e268c2b08971118a26a41e586bf0afe050c311874d08360464079810911fa234426a85bb0b5a1ebc0d582eb12b6257c4df405f92e236b40268431135e158c00389f11346231459f83051832033c0a98945068233842fe8c5711ca0f546b0854b135613242a38b571b3e26a405283cb0d7e33a40f283d702da262c035815d089a1124225810510f6017c6e588450a5234b469985b71b7636f422e845f00d105764d480070a96268c4d788c50796079435f897113e2358462b89ab0992013419f85470ac215fc0a186230e9a106c08c80f3021223f4468825902ba1ebc6e58b57014a262c6968d331b3e2cfc1828c19019e054c4a2834119c217f447283d519d20f5c0b6856300d6182426089a90d7e25c46d689a302e616dc3528dbb048a27543f3895f09f220020a1c369028628ca0b9cd9f128e173c42e87851242368c30e86ed0b5d05ae6a1814d924236ec6de861d0946245c2a880030ca2081209ecce90d1e33fc42e85eb138a04f2035cb57185a095c67b86c3014a01aa098cd2d167e0c1460c80cf02a62514472807904be10cc69f8cf7135215d40038d610a96151c4d78dad1b3e30845ee89a30626031426689310ae204c4260852b16da2dac28f88410d2610ec2a085da826334fc69689af1b5a367c67585e31a66100c2df8d431b7636f428981f280d311a4421850b0ed201a413f811480d7262c03540bb81761ce41f540a598322cfc0a98c21185a30d405240eb8286)) (q (ReplayFast.packedGroup 6 0x258c4d8819f062e13240e18973145206bc442863d11da0d141a186af10521df40e2867a836726c415e819f09c206cc1a28343019a1abc1dc41c7928e0ae42bd40d99b5a26c421d84dd01b1070e2268a2883670edc4d8416d869a22c20b5c9b102da15f46d683f902d506be4d9884d041503ce0b982f316ae27645a040d98d1e0362034c4c90ac21672026c4470ed5001e003804d136626bc4b98069135a268c4b1872b118a029407080f3134d066e15d81930bcd05a62268776829b1de422041379242160c0b440f381e604da06bc8c5109a0b32034c04d136601a44d48973000e0c5c39589b105be26ac2648007033e26cc4d189af0c26258c426831b06d624d426280d7068a0d0c35740d98c2a0532034c007135e01344d989a3118a213406c887f00d103664d189af009a066c412813681af105411d82af01ae036411f81e308d504de4d789b312c628a409b8368833726ac4d884c9134e1bfc0c982bb02c206bc4aa82330bce278411a850082c704c46a1868f09821e1418c80db8afa036a0a6c14d10ba058c211416b861a05a60b4816b0c2d036e0cd80db07f236b20b6c5c70c3a05340b6820483571e140cd40db861a036a0cdc5c70c3a053417c816d8a7a05b46cf86d682c7066c29e40db829a05a42ea404d9362151c4d78217134626ac02689ad027a26c419f84c9088e14540e8884d000e009c3b5846b02a2069c3bc8241066a205a026c04d01b626bc4d8804d03a2058c18b800682c721344d188c5136226ac2648a1b068a0d0c135800702a214d206dc9ab043a086c149404d835626bc10b89a3118a26a44d589b10992111c0e882430d7e058c2c4828705e2065406d84d30ce201320b1c9b103a226ac26484470a2a21344d188c5000e177c3d281110a6a258c395817f08d6058c22141ab935e085c4d389b103a226c44d18887046d06864458677032106764d6805113fd066e490816880170b44005419982e60e020c8c3f305fe11441c4418f8fca11820c6c3df13510286050818c827b113c1de81de825b04b4474813c826f268c4d788c50bbe213c2d5817f13461e942ef8729026e1aac3b98750826f268c462861f026e1d0a0c5ccf50741039e07389d8831333840c640c187e60f3205dc3bd060d018e0608062816f26cc05b80ba830b02e405e865482fb0c142ee815282e703dc0fd848882db3714501416b9b8614fa0b4cdc31405057667583d6829b372c2a8414393ea15c209ec4050ae104c62198570825f27d4303412d880a1822094c9bb0ab9043e08789a880cb0194277412793fa001a08ec30b0ba1046647280790ba103ce07989a2821b04345ab40d58d0a0352088c72b0ee60b12087c1ed0b220762079c5850ce103b6383870b094903ae11a823108d501a603482cc81c326cc0448a2881bf0b3c2ad87af0b71017e26d805e81ab1aa427240c586d203aa05ac90b0b2102964d9884d12c6160444284b281230c9c61a406381be1cac03140758be61dd4127406981120d6a031c6bf0f7e14ca023c4d909861dda014c40901c1001e003892f1361001e4d189af008e001c01488df05ce018c4d8888710fe1124225884507b1018e023802911be26ac00389a3135e0b9c462884d136221fc0cc8572808f011c4d18029110e26ba023c9a3000e00a44d5804700d20aec0c4806305be26bc462884d059a188c30f81c307d501a615d818900c60e7433389ae80c70b7c43f82af055626c4109821501b202d202fc01704ea1e22029c1590426164a023c9b1000e067c16f89a3005226bc42688c51792011c16680db082a150c2a280750c3e188c6b089ab0992372c59f8305183201a46708c570606033c179894511ca0f546cf80890f860ee415a805307f203b404884e1087e106467a8ce9097602ec361816d069a287469682a10636219c69f85211aa202941d2848a80a7001c4d18029136226bc42688c51792011c16680db033e0b7c20a85430a8a01d46e58c571a5a2cfc1828c1900d2338418180cf17920bcc4a288e507aa10cc6d6884d134600a446282cd011211f430f86231ac2269c5ab8d9f0cca02ec0ea8bdf0b3228744af8313054222ec3f9886700a634fc1cb88dd1aa233a420780630d1e130441d8d3310ba248430e8551040a14f42a48dc31b761264096852b0aa60352023c007136221344d188c51ac2067c4d584c91b962cfc1828c1900d2338462b8303019e0bcc4a288e507aa0b7c014887f01e60f640fe8cf501b6035c06c8d2d03c610cc33f84bd10de0c741a1875302b2084c0b48593102610dc1578c2d0d8225cc0e481bb038e0b2c0628bdf17e213cc28a89431272043c023805f08ca0c6c2b788810969014e59f8052821f13242a381510525014e029812918322cfc5e482f31842269c27d810f01be102a087cc19167e2f241798c21134e268c029841709f502465e48c5716ae001c59f80c500a630b44208537015e08240c58090821334fc3474029935a26ac20f802881db26c421f87fe814b133409e403989920eea014c9b1135600a400389ad135e1fc401c40639b3e15c42608d430b7e15ec42e814c80a730645e482f31842269c12682fb01d900a64d689ab0ace33dc59f83051832033c5e482f3128a01a44d380631366268c014800701e6042467085fd0c0635844b98c211362372c19f84c909ce014c3bb844d021e) (q (ReplayFast.packedGroup 6 0x40608189a917ba15d40fe40ff819a03fa075c0cf128a1f5c512874e810f1abc04340e990fe26342a640c1840a03dc0a988af16ae0b9c5a040299832273c01483cc80ff30640fd80cf01ee25145ee89a9134e2f242ba89d1018100fe4d382c913560104268815500fe00fc0d840e185ca1ed410740838106051a044c0891365037e17282db0ec1036e4d382c90082193a06ac30f0b1903165ee814b1351030e46382cc816b0b5409040a1936a02844b789a080ef080c03b407580ea1dda023c0471361013602689b0814b26c44d581c51352082c001898d079e269c02088d8812326c405d84c908a6151c06682bd11521e7c1da8779144e1dac437834f02a101d627481ec800726ac00189a7058626c40c9829c80c734b44e689af025a26840a181c90ac60b82022c3bd061e0d7a001c003038a26a43df89af0bb2082c395884d12c626c44d584c9008a0cfc20f89730d7e018c49a88ef08b2083425b4045800607144d487bf135a168c1474027924a144200bccf50d8634b44d784cd0dce005a001c9af0006009c05289a6804f26c42038c57038a26a42ba8b5701ee2f740cc89af000602945e489d10252239404889ab083e367c2b180cd1a5a03a46b08c2d008a15940e88cf704be222c498831f0642130403a89ab004e000a03ac1c5135226ac4d884c9083e082c4d7884d12c625c439588ef041a15945ab8c2d03a2222c696857501ee2f740cc8bc913a204a44728931063e01d435f8dad0ac6159c0668d610862073c09b885d128e268467086e68123000c4d78091134e02961058963043a21fc0ef40919362101c4d58003083e36b44d884c91b3e07144d48575012210c42b38bdd16ae06640668701041626bc426896318ae03a46b08c2d05de159439581c30d7e25cc51488e5035e08340528935118226144c480df1792074444583f5057a030c05a8467168223142ef853502fe16ac07685b905ca03ac10740b593521afc69f8d2d135e05744e68131002e07244da885d19ee02d434740c393521afc21881cf03f20b943244091800626ac013c9b1027a01c2001c9b11356000c4d3819305860a72001c9b1080e07144d48575135e009c2b18003135a2f745ab81990e02082c42689631a5a26c462b89ab01d2358461682ef0aca1cac4ba88e5126a17441c78bc903a2222c2668321012226bc013820b0e5621344b189b112ea24d40018905034e069406140918c3603145a08467012103164d7884d12c6184c3d28825118a177c1e5811102e20d5c06a81d28187085c39589af109a258c4ba89350a2a0982048cd9f098226bc395861b109a258c4d88975126a01d42b18cf51a5a062c4a3885d01b623d43c28ce10b2218142e740279362101c4d58027134e26c4268804102c21db2013c091038a26ac10580e918ae2f745ab819905de23942e88c2d1a7e000c06687011ac2367c4d485750e5615944d689af109a258c69689b118ae2f744b983b1145224d447888f5071e0bc42c88bc903a213744458a17099a1304347885d01b61e146a1818b08ce2d0441280e106ee23d44d48925099210fc4d7884d12c623142ef802702fe11bc0878479075d02464d889ab000602ec038c547120a1e7c3bc4003936226bc06689ad0006101c022c7ed041601144b881c5135207fc492884d12c626c44d5872b0d7e03143298935076617e422b844d09920b9408083530df204cc4d3845903d9000e4d88407041607cc4c4898510fe07144d489ad124a03344d78963136226ac39586bf030a25cc0388a29089a23cc2648157135626bc105872b00e2258c5148d9f01d2315c0e28bdd16ae066417788e50ba225cc4d486bf185a07cc43f89ad124a03346968d6100062d043098111104a104c1b4814f05e20762001c1c5135215d42b28d3f1b5a33d44d680cd0e022d5c62b8bdd0122222c2668931026213040618bc908ce26d40c580171a8636ec6de857b0946245c42e80030355055e4d38157058601040c9882305fa05bc2c381e10c6e074c330846d0665030e0e289a90d7e24944d882c303260bf40b781d50eea028c2cd80d880e307cc43f80cd041626ac06189a7038a26c406681f310fe26ac10589a90e5625cc35f81dd135a111c03840c39362064c16e80c283e726c420389ab041607144d489af043a269c4d680cd109a258c4d8872b0d7e25cc1ad81af126a07742268071899207144d486bf124a033410b82f1120a1e7c0f981d90ef21f941878070843b03344d8820b13561cac1ad81af089a030a10dc0570bf5052e4d38bc90295083649287f90ac1082e49789b0815b0efc05641ef823e07ba102c15301ee2d045ab88c507b507be01e83911291048e02e85a3024621e205ac9a9016a07ba01fc33b007d02ee1a180ba8187151c2924017802e030c0a141fd93a206420fcc9c100a2047c071409196ae03dc5ee89a906fe02420facd9f07f20722048c0910e4e163a0f9c1c5135219f415e82a480cf137c1948220802f04b469f81430392005c03341ef93520b3c41b84dc81bf1f6420687b2816b02d406f41e593521ebc1fe41439a7e10940a181c910ba157c69689a483bf24640e1867483bb192417283ac83ab1dcc15e82fc83a303dc5ee89a9134e2f242ba89d10b1d073e4d4889908761ecc3ec870905ca252a0e4c9b1098204da0e2c5e5136626bc42689ab0e56) (ReplayFast.packedGroup 6 0x1364d68399099e0d62024c9a90fe20b7c4d68013110e0b344d588c70992042c452829f0056020c0cb404583de075c3fd828d0105010e4c680030aee1134004884d02fe010c001857711e202dc3fe87f1135a2824166886d0225010e4d486d3090226ac03483d2801301ac39b8003131a002405e80b907a500261a6898d0b2a221c4268045013e001c15e89ab06860d1445286af0012000c47989730ad900263fe82b102ea289c026800903c2023440a8049008611140e9821112ae017434b89a880d720f44d6404d8d5e132405281cb03c6056421a8083105a075a022c98d069a037404a4003800626c2004c2bd011a034407a4003800627ec0034003809a25cc2a389a9000e01140018217057a002403586bf010a22b40ab810f0e761d8c324813f0236001c0228071027a26aa08dc9ad0de60a1c492821f13ce1f94209893d11fa052428c410f808a001c038804d0006002410b8547010a0af44d48157115a01ac04889ad027a26aa048c9a90d7e25cc2478287124a196c31f4085800e0332035c091135d01164d5804d13521ed439b8447000e25cc2a384c901760af428a810f042e027c03581270566069c0d286bf078e083419a864909aa02c40b2812b0d8e02140ec805d0ef20014022833707c6046a087c1950da60a72069c7bd073102b65e48bdd1352269c11c82431681013600389ab019a26bc0268547002a00441de885a809b02b42a38779009a04a2056c0d1015902ee0528006812326ac00380cd0a8e1e7c05d877900e20136026848c80d726bc026c2db009a26b444389a3014a21341408291052a151c10b844709921dac28a829d07060d141a184e905be26a4369879f012221bc087806b024e054404d893d06360c541a8833701a5024604889a2809b0cfc1488547009904be00e8019061e00e2094c2bd029904764d389a90aea2f243d5870517ba04040c88b570cae0c4a079c11f0fbd034e27688c50df9013e2658161105a1a02009c0cd009d002e4d58007057a002c43f8bf101e626c4497829d131a15d400989a9023a001c07982bd053a15d44d4800b136224bc4c6834501a504760f1838310de06ec0294013800e002c43f801302a503ce4d88193033e169c4d440d3800e002c43f8bf101a626040de841481d30adc4d940d981d226ca005c007001626c2063c06d0a0613f2005c00b135215d44d3819305760a744d540999b3e05aa005c00b136101b64d9821912e61432005c9af000e031c04c86e3134e01b44fd89b310060af40cf80cd01b20ee410c8973126a257c4ad80f305ce002c45289aa8017036462b8a3702421b8c4d38721080e26644518c1905a230b43eb88e500160c2c0638bf100da27ec4d98099100625cc066819f057a0ee410c893512be256c07982e7168205f4341888b07ea367c0828d6117e6079c4e081ab135633846d687ff0251031e04c8d610a8a150c37189a700da27ec4d9880302420af40cf85750e42228c60c82d1146e2d5c16f80cd02e6251406c8c57080e0ee403c88e5185a084c10a899912e61a0c082888b1b3e0fd4063801f0816270408e89ab19c21ffc0d98dad0726005a08ec9ad00b615e421884ac818f2fc45f981f103ee1bd451b813b066e024c3148401014e10ac063827513790366066809900da27ec40182bd0fe226b40b3812f028e05c400f844d01320a7c37189a700da27ec4d987f1135a061c40182bd12be256c08e89ab029e23cc2648315069a03620b8c13b114a26aa0a3c17f136504be401813281b309dc015409993f626cc15e819f05be03342a681990565025641e89ac80db05c404a806d13f502564d98217088e21d2036c19f01b201b43f8815c80db26b406686e3134e048415e80d9025e051c4af895b02e22fc40a7880710120d3442689ab099206bc44383ed00da04ec18a80990aae02a404a8473089a0b4c2b6897d07dd06be10781bf02d211520a7c84d019a1fcc41d814f073106ae21f84e1109a067c4d584c9036618c42ac414781b221340cf817f02b904be06c884d033e04740bf815c823b0af40cf8bf117e61b8c4d387230e3e257c4ad84cf135a1fc42f740d9909a067c4b9810501b2139c31389aa81e72fcc5f888e10961036651b81210dc6269c39082091332228c60c82d1185a1f5c38f8bf117e61c8c0cc8c5711ca086442689731b3e0bdc4ad895f020a085410981e709ba002c37a89ad19ea047426781ab05360a2c6b080f3069a08044d58ce10eee0eac0d986c3038217ec3578309027607a406c82c1028d036669f812f098203644e68d2c81e73584451812118320b443eb8c5711ca367c37189a70e422f245f98bf103ce1bd451b80f30d06222c4d58ce105461b9c1d581b31b5a149c03141ab833e21bc4d54199909a25cc08282150426067c14f886f135505c629481990432085c4d9884d02e106660cc81870a2a26ca0ccc19f02b9061e15e819f17e206642a384f5030d0666426852902fd061e04f89ab0c160aca0bfc73702e325cc17b415d857a17ba0abc1950da60aa20aac87f08921bda0a9c00d002a278a0a7c2e50f1a083a0a5c393043d051e4bd884707261a7a03ac45900e9020e041815f086904ce4d98973119104664a28118825333d436189ad135e26cc373801700c625c43f68186824302940034111935633842b380730c05043e35787db0395)))) (q (q (ReplayFast.packedGroup 6 0x41405c80f501e2019c2ab806f1b5a0c3c09a8d9f010e033e23a89ad0862159c67b840904f2222c48686e707c2050a05cc007014a0af40934095934e2f243d5870517ba26a40048c57014a306461680b9019e034c5a08b57104a02540e9400388fe000c0fa409f9352027c2d0828e8177001c15e810e80c310bc03485ca80bf001c05282bd074a056c26d817700be14c419b80608067004c01940ab816226a435f82590456025e331811680ab21fc0048193026d00fe003811f019a26b4218805101e610e4058804c806701a40a94031800e00c419b89ab000e069c2fd81070012001c06682bd003e1054107887f0a8612542648315004900c600381a703b626bc06682bd0e3626ac0d18031068a17ec0198037135226b402e804f007e006c0eb883f01ae001c4d48013057a0a3c04487c301c100fe0038013057a02f404f815102a6113401f81d7107e187c06b404f800e26a415e887f02de0a3a008c02d02820132007c0070022003c00682df00a900fe4d584c902f60c54055402b800e0af410981a50551009600980bd010a11ba00fc007019a15141718414802700ac4d74009827e26bc0158133029a001c4d889af005605e409f89ab089a02ec00484cb02ce03b40258129011a004c06d4009800e009405d817902c20b244d889af0056007c4d4813f017a053409980b70a7603b402287fd012e18cc0c98811007e000c004403f83c200fa012c007017605e40b082c91362132c4d7802b003e26a409f8025017a0534099853b01da1134319804f0326004c0da4025804a26b20bcc9a7002626ba0bac0070a86039e29181b6803f26ac00389b1035a26bc3f880e68037007c00d83150071009601289b08063001c0d3803082e706242668120826f04dc4f040138006004a0b1c00302c5024600180911365031e00180c68133000c04c40bd800602f206fc00301be26ca060c003018226ca06cc00301b1018e001806281af000c06b89b282e3000c0e440ff800603fa0a1c003028502de00180b68113000c04440af800602ba056c0030159027e001809e82db000c31d89b2812b000c04a408580060212099c003026505ae0018a3280e3000c038416780060baa0b2c00311090566001841881d3000c074415380060faa035c00300d50546001850c80d3000c034404d80060132024c003009101160018044829f000c32340438006010a01ec0030079053600183c0805b000c016402b800600aa0a4c0030b01051e001856c8053000c01440178006005a09fc0030a0d04f600182f68277086410487628273143c4d14131935a33dc0984135885204d421e413786920552098c9ab19c20f12096c7050f56066c5e4403b80a207bc01d883080cf019c4d64003800626c2090c1c7135d033e0908c19019d034e06989a681fb26ac26480fc801300244d8412b884a04b2094c1610592225c24d4127865e09c44914077831a16e42dd82e5130500ee01d811f00ed049601080190ec61d9410c827a823704c447483208227017414740e79362000c4d680091361033e5e489a705e60c4c06740bf82b210d205cc807017202fc4d4857517ba04040c88b570626039c5a0410f934e064c14e40cf8d060682063c0cf014a031a036c21700d9042e25e887f02da12ea082c5ff1345021e27b808681ff04dc4d840838106001a07ac2bd01fd03b628a85951365034622680d0816b0af405a4035857a00d206ec215102d0286050818a81a72f2408040d189d212fa052c0a5000d004e00989b2801300244d940cf909a26ca05ec973136502be0c289b2815b194c4d9409f8cb626ca04ac1791365021608289b28007000c4974071943a26ca035c3b3136501a624089b2809b0fa44d9404987ce26ca022c8f11365010e4a089b2807b1ce44d9402d8e7626ca015c84d136500a64c489b2802f26144d940139362010c00480251359002600986310006001c05280430ece0824004884d013e263415e89ab0992030c30788870fee20241f6859504c600b401e8691062a00ac2268576802726ac0218013004a26b2009c84d008602bc022892500261b4c04f898d002e1cfc3c8873d0f0e1f5421b886104b1005e5ab801301ee002c0018007014a30645ee888716820dfc1f981fb019e25140148341061633841ea8d61008a034c264870100861d9c1048009109a027c4c682bd0b2a0bac6cf826312be012416680c3044e22fc5138139048a075c0568315007200ac6d682d300ca005a024c003131a2134175895f12b6010c1048007014a165413180af008a034c49280130da6027c3c586bf07fe0a6426a870b0f620fec02e84cf0fe617241e8880d000a049407685a88027010c004898d0fe2004c4d64045808600244c689a90fe226b4009c003000e0b6c05287670412213415e87370aee02dc2ca844d11e21ff400982cd13561a44463825080870024426809f0006001c052898d057a1cdc2bb80b70b2a113447887fd00860124021898d000615dc4788009109a02dc3fe844d0e6e165404f8007014a0af412180450fe226b416689ab118e132408588a502d20a7c01581cd0106277a022c243078e02c439b898d000615dc4788009109a02dc3fe82270d7e1ed4369804302fe257c4ad844d0b2a25cc04f8007057a26ac26488a50ac2096409585b907e20174386870b000a013405284310089) (q (ReplayFast.packedGroup 6 0x132401789af0012000415e80cd135202ec0ab802b01c200ec020800300220cec00d81e10121004600383150aae02a42374003800e00ec4d580bb1352033415e800101c200bc0ab86f30756338401f8cf5135e002462b80a518322f74168812d055a2394361819b066e008c08e86e7084a1324020802b0232014c69689a1024204ac6b0885d009626a4004801300060c6c05b848f002201c202fc007084e039a029c007019a004c15e834d0676023407c8619105610dc08980c8805f001c4d580bb007626a406682bd0002038443f89af141a150c01784af00be0cdc011804b0082002410782e305aa1324009828f0c9602dc02e85a100ca001c245847b00a610ac064833a80cb11bc18d834f00e2187c082405f800e02ec4d480cd057a038402084c9002602f418a801b013e012c35f8925051e042c324846f0b36206c230402f800e26bc4d580bb007626a406682bd0002038443f8041099200bc18a8557015211ba017c007135e26ac05d803b1352033415e800101c221fc020854300260cdc011802f0636012c032805f005a00f44d4882500e1017e07c81050136231c4698007019a0af44d5830f0062002402f820e80cb001c4d580bb007626a406682bd0002038443f89af066e008c025803100120104017830f041e150c00980bd02ca14a402f861f017a004c028814680bf001c19b80cd057a03e4082808d083a072c35c80be80a326a414785a1029d012e4d48013015e027c147804d016e16841124041817a113421f809f02a100be00389ab0992155c06689af007621fc19b8023135202ec009802f104a187c0b58007135613244d4803b0176155c23780cd00120af4000820f05c60b542a180e1015e122c05983a303ae029c091828e805f001c4d789ab0012315c0528c1917ba0b4443f803b019a0cdc01180c1055a2394616868319c201cc01f8cf5057a000410782e305aa150c02f8603141a35845a088a9020a075c20e83a7005e34b4139874707ca222c1e4811b0dce162c4d0896d02e61ea442e832b0131008e0038013057a035c06181048003001c01d89af006226ac26480cd00260af405e82190426085435781e306760c3c000887f02ca01b4012889d045e25ac04480d6800300044d584c90426085419d80310d5e078c10c803b135202ec05e8459124a01d40208051000e26bc4d58ce1017600c401d803f0432084c10a86af03c60cec00089a90992116403a830f124a1bcc011807319ea0eac3018d61014a30645ee82d10012315c61683f91a5a019444e804b045a2f2462087ab0fae1c1434183e51116046c37389a10242217400140659b3e35845ee800918ae004c0528c19017a30b409e877702aa11fc5e487ab01d6239436180630dce034c04a851116ad014635f8649031e0fc2001c0030eed0106264830f08dd008e05e89a9000a1afc1f84001800e26ac2648213042a0cec01886af061e155c0f18001066e02a42374001800e00c44d584c90426085419d86af061e155c0f18001015211ba000c007135613241098215067600c4357830f0aae010421b89a90f7e29841728001007e00ec4d780bb019a0af4071805d0046075c0f4883f118a014400986d1013a24fc3af4051924a16ec2d286ee8083001c4d487bf05ca26ac2648213042a0cec01886af061e155c0f180cd0082008c0288007042626ac01886af061e085419d84c90aae078c19b80a908dd014608a8051015211ba028c0a703ad01060038031135626a42648213042a0cec357830f0aae078c0668439066e02a4237403f800e00ec4d489ab099200c406682bd067e03f419b803f01c21abc187855706de0dd421c403f800e00fc22689ab067e03f419b803b135202ec26480cd083e1ddc04f837b06f2192c3e6804c807f001c01d89a9006226ac05d80cd057a00fc003833f0992085435781e3061e0dcc3bb403f81c2107c4d480ad103e0a3a01dc007006226ac05d84c9135a0cfc07e83370076085435781e3061e01bc2ab403b800e26ac4d6833f01fa26a44d780090176132406682bd01c2083c171807710fe28342a180b9008201940eb803b00a2113435f8045041a16e436a8685009201a401f4051800e26b44d5833f01fa26bc03b887f141a002406682bd041e0b8c2a180b9008201940eb805100ce26a2037c0071352033405e877709d20db41b886bf087204ec05180b1012d019e4d680bd08621afc1e14065800e13244d6833f0aae002406682bd041e0b8c16a89a901c2029405d80bd012615a413c880b09b2129c02e86bf02d2171423180c68083001c4d584c9135a0cfc4d78009019a0af410782e300ee150c05c8d2d05aa03f419b8cf7022235840528c1917ba0b4462b80bb185a01940828361081203c402087d700de2f2447287ab02621c1408d868311161ba4090885d0656001c4d589ad067e03f403381351b5a11d46cf80fe80ef001c01889ab0012033415e820f05c60b544d6833f01fa0cdc67b81111ac2029460c8bdd05a2315c05d84c919c230b4015812d0d060ab447286c3010e001c6708cf7006226ac0048c57014a30645ee82d1017604b415688e50d8630b434180cd057a26a40ab802b041e0b8c16a89ad067e03f419b81111ac2132420e89d3084e02e403383631b5a0c3c35f8d9f0396023406e8569019e075c0ce803b09d201da043c17500ca) (ReplayFast.packedGroup 5 0x864109858d002221bc187880b10fe150c14586af00da081c4de81db006e068c0a7842b01f601844d44005800e00044d8800502be000c0668013057a02f451e844903c600d43bc89ab0bf6068c02e89a9051e013c04280e08007001c05282bd042a000a002c007014a00040af8009136226b400d82bd001621fc00280070002002406689b1001621fc01589ad011a15e44d580071362086c264890903c60352002c081011e091c00284351355002e00380a50002057c4d889ad00361afc0078013057a02f400587bf024a198c41e89ab043602ec26480a30ac2021400181e28017001c052800102be26c44d6801b0d7e10c40668013057a02f400580850896112404080e1011a04940f185790ef202c402b80cb01ca045a005c0070012315c05280010bda30b460c800f16ae03dc341888b02be26c415e8023011e022c012800716ae2f740528c19057a002c61689b7018a04e4265819301de06e2012c58b014a00042488dad135e30b460c85ed0aaa003c5ee82d10fae002462b88e50616097c6968cf7099a046c6cf8019003a27040508121060203fc6b0885c804700040af84351355008626480d4801f001c00089b1135a006c00480210032033400980a5057a02f416f819f0a9a139c06c888d00b6083c03e801f0a860214357821902be11c40ed834b00b200cc261800f12d20394471401b93520df416f819f00b601ec1cd4017800e00244d880cd00260af405e82df033e036410780850ffd0046003826f016900160038215043203340f181a701be1052001c08d010100064d88007135e033400982bd017a00c44d584c9001200040cf82df01b215340ae8a3900da021410c8343061e05940128557113a02a4117833712d61ffc4d680890045000600389af1356002462b80bb19c203340528c19057a02f44d48bdd05a2358401d803f19ea0004070802f02ae066c09686f3055a04641d588e50d860044373801b000e338401f8cf5135e26ac018803b005e033415e8001135202ec0ab8009014a066c00886e718ae30645ee82d1025a046407086f30756000c0028337002e00a4264805f055a30b4341802b041e358421f8027000e26ac01d802f001202ec06682f0804f34b41f289a1004e001c69689a9019a0af407081570de6137400988c5104a367c0b186bf124a34fc0f2806b11ae052c1a9816d028a060c0c081a90c8216c2013c10501f2107404686b903960c3c237401b9b5a027c04886bf05e219246cf806b0876050a008c9a90012315c0528c1901a602540138b56800b001c00480bb1352033415e80e102ae001400d89a9017a027c35f892505e20fc2001c0071356))) (q (ReplayFast.packedGroup 4 0x1d044de842d015500360038005135a26c410d805505aa000c28e852305c60e34000841f1b5a005c00c801d1382367c19f85670012315c6b08c2d014a306400085ed0aaa2f7416887d711ca0c2c12f8cf7126226c44d6801b00c626d42c580c5021a019a005c0071362002406682bd041e0b54001851d0a4600144d682e3071a000400d80e10d7e005c26480bb067e14a400980bd02b204f42268045005a011c10680490d0a1d044de880b045616742168a05022e0f741c24005935e000c29489b1002602f405d8005000e000c05289b11a5a02ec294800918ae000400e801903d603340098c19057a02f40ca819f141a064c4d48bdd0c960bc45e489250d7e0b445ab84dd0202040c03f80791ac20fd4266811b0016078410a80e1091e01440488149007200f418d8070801726c40d384c90002006400e89c11b3e1de40f1812f061e36b42378171094621741b28108800b001400380030a5200240668013057a003400a81e1042a28e4074815d05ca01440ac4005800a086447789b1002602f410c8213126a21ba002c0070012057400389a9000614a44d880cd00260af405e80e901c2056409e802d00a1000e4d88001000600140058779004226aa005c9ab000e00244d8801f000a029400089af02be000c06684350106132424b849d0116) (q (ReplayFast.packedGroup 2 0xc29489b1002602f400289ad04360cfc28e85230176132400b800104321abc0a488ef061e05a402384e30e8201bc2ab40018016001c4d88009019a0af410782e305aa000400289ad0036038400b84c90176029400185230a3a0cfc62b85ed183230b443f8157025a1a0c445800d089a03440218047009a) (ReplayFast.packedGroup 0 0x26c400080070012101a000c9ab000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008001000008000000000000000000020049000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008001000008000000000000000000020049000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008001000008000000000000000000020049000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 84, 87, 90, 101, 183, 204, 219, 228, 231, 234] 0x49008001000008000000000000000000020049000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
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
