import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca19422825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14227c4e89b)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6a054)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12d82a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c738c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122814)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe3fa)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xee1a433863) (leaf 0x133836))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1021f43683d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x85)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a8b3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x420740c815)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdfdb836e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc4581300)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12e8ac)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11a804)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4778d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd8daa248)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb9d6c236)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394568a5)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3a4728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc9d8c240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf63ea)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdedb624c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x109159) (leaf 0xf85e925a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1a433827) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4781f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2022043e861) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba13425845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11d88a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf45e1258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x101dfc260)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba372)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10a13f) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb5d64234)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x110a1f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x107607262)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f89b)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120810)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10c15f) (leaf 0xfe5f525e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12681c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x73066)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd0d9a244)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff3fc)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x142854))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61bc3686b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba354668c5)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f80e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef25c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422744a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbbd702de)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a432849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1622bc568ab)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcad8e240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xda1341680d)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdf5b736c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235462895)) (.fork (leaf 0xee1bc33847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x108a0f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xced96242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21c434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be35c4f897)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc758723e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xeddd4254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2544681d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16626c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c4e89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x15222414809)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x115195) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235464859)) (.fork (leaf 0xd618c2582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122894)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff260)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0xd219c31827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbd5732e4)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x7)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d432855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x121812)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc4d82302)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfadee25c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb4561234)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16228448889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd95ab248)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21c434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc578a7)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d2394718c5)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xff5f725e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c59873)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdf5b724c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x20220430841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c678c7)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xce595242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd260)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfbdf03de)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161fb)) (.fork (leaf 0x13625449883) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xed5d3254)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e434839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10760740c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d4568a5)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfedf625e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xf7de825a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb155b2b4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e00260)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b81f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf3de0258)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668c5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x13e2744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe0dba24c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11f88e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb5563234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744681d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12581a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe45c1380)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da394718c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcb58f240)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf825e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb824c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e82c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c668cb)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcf597242)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe260)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1962ac45883) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758730c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13625c49883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee5d5254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7618e8b9088ab0c745c7444f863a2e32226c31d1715112618e8b8886430c845b9444186422dc221fc32116dd10ee1908b6c88730c845b5441f80162d8a20dc34b16150fee1a58b0887eb0d2c58343f386962c121e6c16315d10cae1958ad887970cac56b432f865e2b2a1a8c32f15910c6e55d835106362ab21e4c35115510f1e4c8878a878b265433e43c1932216820a2c98f02890b9e173878913450e7643b8a6110f50e564a3859b0e090e4e183846e8723229c43a438f8d9228d4363438d892626921c3c6cb0cda1aaa1c2c0070e821cdc3b643838c7a18fc4da406d80da0b221c0cc7f000232021bcc813102a26d21bbc99b0d5a1aac3ea83390a9e00fc4cb419d833a1ab21a7c33b00620d0a199c99b0d5628bc354432395c22b8c043c59d010e2682190cb6705e22da218ecb85170e055e0ab89a486332dd44f68b76862b2e845d1817d82fa1a6c4cd430197260bd45ca40bd817a267a17fcb5316a22c944f38b2681d72cec0708b3c8017002c5a68b3b167a0594005831f06962d340758afb16162c74005834b02c62d340758b4f16662cd45928b2716322c241bb8af882cb2c3c4f28b1081d72cf459d8af113b62bca005c37901d60d2c586831f15fe0ccc577832b15be0594180831506320c7417f800b1c7238dc537400b801629f217fc2ff15150c761908a9486330c74551431586322aca180c301158505961918ad081d70d2c18f816306560cbc5908b23161e2c445858afb15fa2bc45798aeb15b22b2c075831b062a2aac5568aa71536059454c40eb95762ad455b80eb069d0de61a5831f02c62cdc59c8b25164e0d4c58e8b0b15fa0dde5748ae113aa2b8a1a9cb27164a2c3c4f08b1086a30d4454b82d515310d4618a8a9a869f18744cc434b96020bcc581431f82c60ccc576416386960d3c18f831b062a2af455f8ab715562ab45538a9b02c62a621a7c32f15990d2e1958ada86670ccc1978323159d0cce1958adc865f2b140018ac686572b4c1778ad486470c0418f8ac086030c641808ab086330c7418c8aa0863b0c8418e8a9286430c841918e371c6a29b2191c00b14f50c8617f8a88863f0c0418d8aae86030c641808a9e86330c7418c8a90863b0c7418f8e351c6629aa18fc00b14f10c7617f8a8686370c0418a8a9c86030c641808a8e86330c6418d8e331c6229a218dc00b14ed0c6617f8a84862b0c045468315063238bc7168a648633002c539431585fe2a02180c301062a38c47178a66862b002c53a430195060bfe4c98a7e8017263c5384009801228b400542fd801228ac00542fb801228a400542f98012289c00542f7801228740054007801228340054005800a271400342f5800a270c00342f3800a27040034003800a26fc0034001800226f400142f1800226ec00142ef800226e400142d5800226dc00142cf932a26444d842cd9326263c4d742cb932226544d642c9931e264c4d542c78016263400442c5930a002a161c98300150b064bf800a857f25f400542bd92d2002a15dc90b00150ae6484800a856f230400542b3917e002a152c8bd00150a563d5800684f31ea400342778f4e001a139c7a5000d09be3d1800684db1e84003426b8f3e001a134c79d000d099e3cd800684cb1e64003425f8eea000a12ec7730005096e3b7800284af1dac00542538ed2002a128c7670015093e3498006849b1a4400342478d1e001a122c689000d090e3438006844b1a1400342018d06001a0ffc681000d07f632f800283f3197400141f78cb6000a0fac659000507be32b800283db195400141e38ca2000a0ecc5cd000d073e2e58006839b172400341cb8b8e001a0e3c5c5000d070e2e180068383170400341bf8b7e001a0dec5bd000d06ee2dd8006836f160c00141af8b02000a0d6c57b000506ae2bb8006835315d400341a78ae6001a0cdc571000d06662b78006832f15b400341958ad6001a0c9c569000d06462b3800682e31594003416d8a7e000a0b4c53d0005059e29c800282cb14dc00141638a6a000a0b0c0070a6600120afc0070a6200120aec0070a5e00120adc0070a5a00120acc0070a5600120a8c0070a5200120a7c0030a4e00020a5c0030a4a000209dc0030a46000209cc0030a420002098c0030a3e0002096c0030a3a0002094c0090a36002a093c0090a32002a092c5110011048e27e8008824313ec004410d89460022079c4a1001103c624f800881df0f2c00440e787920022072c3c70011033e17f8004816f0bec00240ad85ee0012055c2f50009029e1788004814b0bbc00240a3859e0002050c2cd0001027e1658000813b0b1c000409b82d2001204cc1630009025e0b08004812b057c002409382ba0012048c15b000901b6093800080d704840004069814e0012033c0a500090196051800480c70284002405f813e001202ec09d0009016e04d800480b302640024057812e001202ac0950009014e035800080a3019c000404980c60002022c05f0009010e02e8004806f016c002403180b20012017c057000900ae02a8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10120a0c427134903ae16a8540817f05040a1899a80170c6440a8301063a0cac5c1832107f60f340058163063e0d2c5b18b5116ca2c3c1a980eb16222c3c5a98b5115c22b8c05f85e5132d03ae5748afd01d62c445878b5316a22bc457980df0c222662075cb0b15f22c2458f8b3301d62d221e6c3cd1632107c17f8b2e87f7107c17f83fb16662d2c0058b64902b0c545d6431997822efc40a8baf06322ec240ac32b16fe11542408441862a2eaa195c441102a0fd45a5832b07f62cd240acb6107ea2d1459d8b3d16be2d4c4f48b5087eb0cac5988b2f06a60cbe18d8b1486570c6c1e68b1a86370fd440a881906560cbc409831a90330c8c57348158f562bda409cab50ac62ada404cc71000e31ca3ffccab000a32b23fdccb90f7a32ea2e2cd71115a35ba245c48b0b8a268c6e888ff1ba5122e4cd8dd10916374a2e2cdd108fa374a266c4cd1bfa13446fd44cd934617146fe84cd1bf517162e289a88fd7386c17e8e1c8837388c0048e2487f70f3458f841b0f560c7c57d43cd87f61fac19183cc8fd71eac57c432395c20c8c4cb808315c50c5618a899e8fab32743cb8c9e8f8722344cb47bf85961ee443a47ad93460f4429c47ab95e2023c57947a996a22d4c3258647059d1e9e6748cfd19fe33bc6788ce31432336a3d2c2cf05e60b323d1c78510611e862a486ac8f3f268c135826511bd1e7640187988f371654382444b9b6a112c6db479990120b3a13cc9a304f209b447145d38ba615142a0478b8b1e161230ac6150a3d1c3e0ab808f0e1e08aa3c4c9a507a610dc21347839b6a10f46db41ab8d8608040d582ce8eeb268c4728a5911cd1dce4cc81c1039e1882100c6bf04021b0a3b8c36d06c60b323b7c7570cf21afa384c14d0e110e4e4d3849307251336266876b89a2268a25cc4b913511a9e353899a82fb05f44cf44d1928a13444d447699332188c0de87678c5e0b3a3acc239047608fc166835f0eb226ca3b0c343069e268c2068405019e0264166475d88ea11fc4d9475b934e120c0bb84668c1b18344cb44d789ae08fc10d475988ea0d841a141d583aa01ba3a9c23b03a604bc10f4731934611ec1ed84048e5710cc21a82cc85830acc12982c113691c7605980b505911c6e1f883ef05911c664d0878711120c0e4a0871282470014091812106051c5e4d0882d14b220ba0dec9990c4606f430f4715894e0cf2389c82913411c3626483d9097d1c2e47089a28adb21042b688388e1308ec1194707845608c40488703847a0b3237fc08101a51bf64318867059d1b5e36b89b48df708644e9821c88fb11f44d346f9934e11b450b846684ff267c157816f04fd1bd625984ad04551af668a881b1a2d1ae6326864f13691ade3da82ca8b8b37ec6fe85c512922682358c6c714661b1234ec85d10ae0b3a34dc4df0715194e45886528d272f6c5f84691984e0904614468f908228f441d40f981f22662346c9a707c6124c340468b90622682344c3d90ac91a1e4208a3f107d1a162ec887c8b0f161c2a9427d84fa267a341c6670cc1194e3af86528d0311944d3467d9bca0be46f346599126196233dca0504f915b60e0856c8ce71ec443e40fb81f626622dbc2cf0f0620c2047c08f0b6e266232fcd111a4d19766bd82f71af9195e70386568cb7286c25d46598baa1ec443e45bd8b7a384232bc5bd1c1d19562ea86088ca725c44c4465193361ac435b86ac8c7f0f4c2f6460f8c1e189230ec99f04fe280c13d460f9466189a122c99b0d4e0914352460b8ba21612300c793107d17be4ad89b48bdb26a427785648b9b266c36586630d59172e36686d11369171e17c85c68b9336d421b8db68b8f11cc217848d095117166fd84e11bf9170e48384648b831fdc51a87f48b7f21644da45bd9c160bec70645a18b4226622ddc493134916e636886cb0ae214dc16745a18c3e2904310459d8de61bc416545838f2a0b2a2c0c5d90c0d15fe3d8853e8afb229c41f457b933e07ac13d45778d7e29343604575839e0b3a2b9c99b0d4a2934351457192ae25744da456f8f2a1fb22b2c9a903ae15922b6c295059d15ae3f78a5d0fd915a63c3894111c1159e13f899e8a2b14544d04565899612ea13dc27b133d154e37985d90b0914fe453887e89ff0bec27f4143828619cc4d14285933e0abc142453d850a267a184c309060a0b2229dc2cf0a421e4c3fa4085810a167c4d0453993461014206809908660b32285c30d0a1514de41c8269107914d617886ed0cca1982299c9a90dda14c64a3892e8a5f265c147807501ad14b64cf828f03be0a02295c1d1050914a64b7893f12022602293c7410e8e26d2292c9311351148e4cb8081051e035a290c7ff0ff60b3a28fc60b132d14761f184ef0969146e45088a91369144642385108a33222c44189b48a2b1404416851190960b3a287c60f132d143636189a507c6125c23744fd89f613f4285c30b05911426046822a81ff03f407f82cc8a0f2824382450592aa251c25d4503846a27cc1184501934220a4137882c89fb265c27d83b305920b5c19d44fb932e0ecc03b80d289f313bc4d244f1932e0ecc04280d2895f0dc41b782c8894f0d541ad82cc894b38ac71d43818702322a251c381191112861c08c86893f0e04642449d8702320a180c301173d12061808b9c88c30c045cd445d86022e6222cc301172d)) (q (ReplayFast.packedGroup 6 0x5941958b8092e70d445de496d86a22eea20dce17083516f670485bc899b37e4266496b9bee1332456cdf5115925a66f988ac8917373c24548139b9a122a32ecdc91025128e6e384a2894335b4250449f9ad6127a2e2cd690cba17146ba465d8cba36024b1cd2d12ab34644a5cd07129333cc418ccdd0fff1f54664445d99361172227cc99089d113664b844c8ff7324c21d47d5893a1fec3ff8c910faa32823ffc7ff195d1fee3fd8cbc870331841c043f398be0fca1e5cc5d0795202662c83c8893b251424e880918ae20c46334809901231d24a2cc41127f30ac49dcc15126b2ffc499cbef125f2f6422ccbc508930c545d9443996ae0c8a18ac7eb062a11642248b7916aa10e218ac31517491fae59f867d96262ca2022caa70089129655280448837129420d87eb1c41106e20d8e28894b129433e87eb1c3d19f620d8e26891719f46f1848b1bb119f633e8dec9027204c6f0848b1bad204e33e8dea8947128c6ef848b1ba9128e33e8de8894312842e28d78894319746c2449f893e17146bb449f8cba360a230c4610b8a35ca230c65d1afd117622e84610faa32a2230c7ff196d11763fd8cc4889f113c22e87d5194d11763ff8cb4889f1fec661444d889a113c3ea8ca4889f1ffc659444d8ff6330221dc43b089a1f54651444d8ffe32c221dc7fb197d0e061c0843b106231ba21dc80918f90fce25183f3106231b21f9c80918f50f2e25083cb106231aa1e5c80918f10f2624f83c9106231a21e4c80918ed0d461a8846102ca2df42274351862a2ea2191c32308ba113421d8b7a86470c545d3404587e6011419183cb06a20f24409454f8a9e00fc4cb43e987d2269242fcddb092e3772416c8c70cd61bb433046d79aca358c36b8d63076a359236bc88f134111be42488450dae1442234c4ef134901b64d3899f08d211bc0c6806c83ab0bbc04681d48b27267c0bd831e87770ecc4d083bb1059161617785930b091e864d0885f0f451e2e177807500dd04ae17883d7026a04aa341c99b0d9e1e822e8c2ef0ba21e2a2e9c2d50ba5194e178868280130024329490d85de182a2a9c2ef0aa50e1e1c3899a861f0c3c1c84763855a1d8a45bc99f051e14aa43bc9a912862314497451d8a3a26a2304c6d5038a2d4c5a8863b0c6a21c408a899688cb11944d3450f932e182451b850e850321dc522887e8347267c13e89f7050106864cd81a113d6068a3b6c75f0012241445b898881530bcc05444bb897626a225ac4b5135112f625e89a88847108c4d24007800e1db2356c6ad13350e2e1c589a08eef00043bb42f985f22432471c8e3134524c617d896c8a270bf428940d781ae265a303c607132d181630289968b9f0bcc2e7482f905e2682415c82b13410b4600082d0925b20b44d04579800615e2461c2f71185101620289a2923f0bc40954389871226821e7c2f7079d1a5617a869492170bbc03740d181a2265a069c0d3132d035606a899681b303644cb490985aa00b2206c40d1345100e20189a2881310244d14407880e268a205c40b1345240621289a4885b10b44d2442b88562692214c429134905ae17a816a89530be425448e98342266a030c00300c106960d2899a88db11b44d3446788ce269a235c46b134d239e23489a6878b055c1e2466185e21982472c46f134d238647289a291bf239c4d146a98d52266a351c6a313351aae355899a8d4b1a944cd48d991d2268a46ac2fd1301234e49889a8919f24b44d448cd91be268a465c9351351232649989a8918324bc4d440f581ea266225bc4b713511eae140899e85070a0c4cf46258c4a2662314c2ef0b09189e31489988c3f187c4cc46238c4e2662310c6211331145e3118998887f002428b432f934623f4268870a82cb10fc0b28b5b16ba2d4c5a882ff0f5605945ad82ff16a22d4c5ae863513322cf45a08b2b065e2c3c05e8b108f57265c082899916762d04595832f07eb2c3c2f18b1082cb1eac1fa8b3d167605941fa8b3b11921eac460832f165a2c4c1f9804506460f2c1a8881307922a944e58aa691930fd459d87ab132e2c9c59588c1065d05965928b2b02ca0cba460cb0f01622c4245fc1d105520a1a34ecd3f0d3a35020cfc19f13350c4e1888313059122f643a8a5f10f522ee5ea86d317ad15a62b489a2916b22bc3d887f491630f7416447b38012145a07bc0f71331150616a87b30abe1502432c6cf059d218643088651369204e4098ab887eb0fd45a244cd899a3802456c4cd1bfd1eae1fa8b4686470c8c57240458f562bd201dc03b008a0cf23acc23d04760b3416f8759068522a610d89ef043d228609e809b0439227e677835d19e11ca661387291851225e4d3847b092e0f4423648799a7e21346a040ad867602b419e48718db60724431c2cf109f0014166483198ca0ab46314829986a30dc6138c291836282c609482799de2004678481f932e034c4ee80d0892f125c4d2481b8686272419f4819846608ac21580590e5520564d383e70bcb1254232459f927e24ec4da446588da285423244278a3221ea20fc9a305c6137c20243fb909221144da43cd93460b7c219840886a7166c2cf80db932e036c4e480d6869708e41194321933e05ec1468282855b267c156431f933e0a4c13e431d83e607c416443198b6a187a180c17b04f9058e1cf884d1341050e4d183d908f2) (ReplayFast.packedGroup 6 0x177c2f082ca95c3259c3cf856d1199259e1378265108112f64b0896709792b7e13b82671081064e0c981a70c412b764cb83ad023e035a56dc6250322187a527c26b149d0b9e4d082e715b3166c3894a37946e1a2a56bc27704da20aa56ac999059e155c3b4490d8b5e2432569c99f030e0abc30e4ad1933623f4338857288fb11f44d14acf85da0b42566c9990b6a168231bc6390c6e26d2546c1bb15192b2e4d3817b08f6119a564c6cb0cee0e3a563c4970fe12b1627784be9587266c365866d070e28c43564a7b933e0a9c53d4ac1837e07343104a778d960b3a0e0c83914ee21040e082ce957f1b343614779811e08aa396c9610b6a20e20e1c7790eed06ee0e181bb0c410c8e6d58db88637309c3968c2885ff0c6c17f8322957b00fc2a680d29577333c67146e397aa1b8c5eb4ab98cda2ade3a28394956b36d447b8db69567035c01580d283732f540dc8bd6956329a4206446f88de230c4da4aaf8ac222cc4f38aad909616ac41e4aab9b3236aa554c44109012a9e5ea86db17ad2a965fe8c0495472a3c35f4aa1899612fa397cc270e5e30a237ecd3f0dfa35020ecc1c1037624b20e3c1d9038e24b254fc68b03961c4a54ec7e512060fec42041e783ce07a41644a9b83b607741644a998fe2296c3f94a979a2e347a54acbd50daa2f5a549c9a51b4e17244dc8dad1b7a29aa548c4f7134929a62188a688e4f21040e0883885170a5c14589b28cc7198c33047218e421c9a547c56113312a363b9892c95171b2c36486c102fa170a544c253057e26d2042c0850b36034a543cb5316a2045408d82cc950b19841654a83859e14443c988428e4f1c9c4da4a819a6e352a53fcd4b1ab529f664682e5191d29ee0c3827a94f3124c4724171832e05c43104a778f26210413b87f694e729cc288883c8af70aa42bd4a758a420b3c3c987f694e728fc2d68a3a94e31a940cc86aa94df3674536cdad1b79058e0b182cc94d7270432e85bd12d2110432b848084ff09fc4cf4a69885e26ca13fc29304fd299e39282ce94cb06ec51d4a5f8d2e1a641654a5d980a306a52cc9a7092a285a527c295107d15d64cc85b5107a14dc2ba8624948f1e4c1674a33933222cc5194a4580020b2a51dc511059e1e4c4204a33933216d42b0861e945b16343144a2b8c4e28f428b45b79342145428885990b6d28a64cc862d0b561892513c9a903be133c25b4a2193421e1c4a98712891f123c4d34a1f8b6218a250ec9971136153450dc9970b361d143034a17934e061c340448f830e12643404473891e11cc472476b933e0a2c15187aa89c7138c3b54a13934216644ea4a0d901e202c4da4799932e18b42ca851e8e7f268c241899b0ce223fc46f42e585ce0b944d047378e6e1cec39e8a0c8e6f1cdc39e873f0e761e644da4a0d901a0b3a504c483007a0cea4f8c22f13e208c2503c11b01a9280e15e89b493f7125c24987ec93f31e14466411d823e04744d94615932e163c30a890c93ef16a4316862a93db05dc16449eb8ef61e3c3bb49e992061b4436149e78fda1fc413381aa93cb151c07543d587ae0f5416449e1855a023c30f49dd867a28441a049db934216444a989d593421e1c44849d1932e165c316851e84e7237c139870a939b1dfc3bb44d189a2132446449cb92862302043c087132d22c61ed88b08dff265c14d86fe8807268c09f848905c6107c50f840287db0fb41f582c89393132425f44e18f9a1f4438544d189a213844d149c793360a6c099819e938b231446382ca938723144bcc7950eed0ed644783b5134122464d088890e2514a623c89a707a20e4a17ec89105fa1d1c2944977932e045403e80d692e7365c6d444619b16359c23049639a8635524aacd1b1a69252e68d8d2e929333d468449458792337a49fcccb19bd20266658ce48ff720243fd493b985a310a49acc2d189124ce22c8c16925f300460b48b998023072224c44917e1012e0258bcc90e32ed45e6483180962f1a3ffcbb5178d1fae3ea89631a891f563d289551a611e963d2894b1a391e9624e89491a15127621d883119ed10ee1e487ff19c10f263d283c90876127464a47a58faa33321e4c78d0792251462d478d8cfe24fc622467f8cfa24ec617467d88b224d460c445988b224cc60145b98d9a1b3c2dc4459889224bc5f94449862a11645ee4315809611245e4404b88720c545db402d801e003416a804b061200b2037c2ef016601dc0f4806e86c70db4403881106c61e92305c6d5038a21c22d3c58d05de1bbc2d8860a8b0f0bbc2d385868b4722e42d144cd92f219fa1e1c9770f190ea61e183a886370c6c4b9432386362d0419187eb16b110e618d84390cfa2d0a245c48b0999204e40984cc92d7122c4b549c1902625aa4dfcdb31b8526f66d88dc2937736cc6e049b99b6237024dbcd911b4526c66c88da0935f357c25049ad9a7635424d5cd3d1a9d267669d8d4e932b344469449939a26349a4c8cceb1a01263e6768d00931b33b4681498b88ba335a1c0cc4f070126266288380930f309461c4985984630e24c1cc25187526065fc8c0c92ff2fec607400b80162fa24bec00b17cd25ce5a08438863725cc18d8b1692e72c4c596441b9c2a106a240ce130835115670a8e188883384c70c416582ca2f421a8c165179d002e0b2800b17a50cae1a88bb882cb25cc220848108aa))) (q (q (ReplayFast.packedGroup 6 0xb225e8c88d10f52f3e05c80bb05912f3636b89b09793331c6674bc7974e0dac4d94bc5862a112434981b917852c6658c887913412dfe164809d1156273e5bf833a81f7223443d40f7933203dc4e780fa9783015402c821a977f265c03d80da977b351c5ddcb471aae17125dcc8ed1b6d2ede03180690435017602e806504352ed6010801905521c1a5d9c9970a3e28bc3064a778d9e29da412c4951349208e41188250e152eb612682ce9723023c5c84b199a7e0e946a041078042007c5a98b51150e041c4cb8b211331253e58c865c917b229c45e48d5929e23525d5cd3714ff29fc24f436b99de0dac6784ba98f021dda122c2450a412e9e678836719dd28666778a1919e1258e4b184608d6f1edc35b4ba58ee22e8e45785610fe12d364cc88af0c3d17760828647132d02c605885dd16220bfc59e8b3b164202bc59284388163265c59380b116222d325c7c5d90b1a1ba45c74ba194d2044c08c872a973f266c2a6874b0d492e7610b805f04392e6e60d8c308443137c04082209733265c5938b4c972f1974537cb4514dd2e56457899894870e44521853e972721fc521887495b3251c56c470395b226821dec23b0e050d5e1ab83bc972302a411e40ab884602ac21546c78d9619dc36344f39c0a13cc7014b8f8b6618a2182c36f05ae0c145674b87831a00341868033170d1eb6019833a85c3268c26f82e10f592e3614189df04f52e2e45588bc9713074426b460f8c1e26625c3c2c90e3a2422397c55f0d321514075431b86361cbc1674b85888626ca2a0c6990a812e0e1da889315f12e0634c85d28e77309c39d8c288f7f1efc43a4a0f867e283c19e44ff909a13fa38ac4790e291d6623c8758806300c402180d0815b0ebc4d9403b815a00ec1664b7f876a21ea5becb451b3929264cd817714910f3e0408718877b11d43ae8149075e0ef41e74b7b86860cfc2a783b50c0d2de62cb82ce96ef269424a842a96eb11144d24b7395be17025b8c0bf11992dbe4b0893696db0b8416648d985ee26d2043c8d91345020e04180869493266c2418b6c93bb2bac00182cc8eb3277401c875891b3238c52488d896db00f40cf4715860e1c525b5c2250d892da64d182e30ec12d9e1c888a70f7f1eec3df47b5918a1ed24ecc23313b208ba4e6c13708091ed63da89cc96cb00e4474c3b311d12d8e01c82cc95cb268c16589c515c902c605885e313312d8666d8cf919f6209c663893e96bf177c50f4b5d9522232255fc0d300ba03520e4c755157d07165ea8bd7038a072416647678c5a1d9a474c2e308f20cea04ac19f012a23a204bc217012e086a5adc2dd06852d662b085168293040408189b2825f04bc0a4891e96af266c23c89a30ce223fc3524b5591fe0c1c4734625855a0aa43124b4f934611e420f46698cce19a44d184cb02852d3617f843915ce2cea5a5c55d13c92be619c8a15068129ae17a82ce85cf26844a382e68ffb240c3fe8a98937f268451b882a894b12946d789bf163229aa549c4a5152526be2528a6a9027129440946d78dae26ba230caf90dae1182251c4a50945171636b85c492db217c4b647fb94fa1fea1e4c85f14fa01141e48ce4889b29f4226467f90be011433f8c48889f29f4227498b94fa262a1a8c85f06a10cae42f832a8097011442f804a82cb217c0b247a5808a29f442f87a51a5d10ee42f8a7d008a10ea4a2c04510be29f44a2493390be0114499467d90be011433e47d5808a29f442f87d4893b011442f8a7d093a3422418c04510be20c23c6c85f008a1e325a4c04510be19fc621444990be0114224431590be011418a443990be011421c42ff90be011417f445990be011422c8c1c9303002c4c0497f801625fa4e0c4a51381122e252848a92d712944b5465d894a19724dbcaf9136d26c657c89b0893f1b5c24f44a18dae35842504b4795f236325a2caf91b1d2d0e0a9891e834b267c15488b6830b177c43a402f833e00bc0d24181830206141644b41934a05541194b3f87a2269259cc18b031a0b2259ac69118691da64cc815b0aaa1da239ec99b0d0615243678b348e771cf439d82ce94ab20ac52a892c966f266c3568b3594921a9a599ccef06c633c2598c03301a52b664468ad8965f0ab43ab8230965b309c12c8c2896570d6c01c834096532584591c5ad1075068e4cf828f03452c865a9863516a12c7e05f8671043d2c764e2897d05952c6e4cf8187054e0a0a58ccdbf1b4e36aa58bc99b0a8a1d143524b159b6a2bac6db4b13933e0aa405787aa961b011442f831511761a4a585c48302f62c262338a2311cd2c1e1da887c8a7b267c149817b0a790d5e1ab835913652c16453888096070204041871293a7265c06a89d301b115462a8854301d52c064d3848302e611aa57fc07b047a087a570c99b0d521b3c57082ce8dff265c01e83b30dfd2bf6153853c95ef111c4d2497d934625043c0870a8017217c4be8afd17862bec57b800a95fb0d440054afb83722eba57cc9a71b0e0fa46c4485f96ea02fc5bb44a590be269a022caf9008a153c2524af993361294020804495ef0cac0b24af58bbe16bc3144af380ae015406b447182f6124c2384af18bc2156c4f24aef91762ec2576c49308452bae47b88f5059d0eb61d683b7136509fe4cf80af04fd2ba62f0855b01d52b9e5a9810516a12b963bf870a95c7) (ReplayFast.packedGroup 6 0xb2c60a89b70bb2163c4d1829d0e2e2ecc30381970a2131462d8861e989f0ab41414b7996f214524dfc9a1108e26fa624c23300b21bd237cc9a7090605ec37c45d18b6216cc2e88bb7132d2bb657689a4988b1b2c3544c43826204ec34b86670cf22a12620c8c70ca52ed60458bb49877028405189a514b2267a61cc8a70ce530de11f823913652f964cf80af17c930be0ab8a849857080c4ec4c25847605344ec4c19811e2f9a5f2c99f055214b25f1c6ed0dde0b2a5edc66d0e461b2c34a40fd932e03f45df40ad877202b25dbc23d00f62f6a306c9970c1a28bc4e8490998aa0a746294165921205944ff8bca82cb05945f149ff97aa2f5c4ff8bc2950b27145424b8d8b2e14525c2c63b0c820b3a5c0c1b703ee0b2a5aec1d307ce2d0a10aca0104292d5e156861c968f265c1478abe85d30ba41684b4588f20b6419d4a7987c629e252bc9a311c6295c46f46898d1226a25a0c58f0c512cfe16683bd00fe2c7602e8bb7178202a20dccbb101f2266c5ef8be103722f0c3ff467b855a0aa454786c28acf267c33d856696172684447892c8af715ec4cf4afd933e0a3454d827c95e32eec567c8791a8d2b364cf828f0e3a09f22dfc8510b7d29ae4cd86cb0cde1aaa52ac081042d26fe3c289be8c1b265c2cb862d0c19275e4cc88b31599087610e89d7043d294e45588749417137428949b7933e09f44f18282930f25044db4983930e260c6138c29183e304c5054a379346250c3854a03851e077c14349f983d62c4a4dbc9a91182294c46549b1933e061c57e490793322cec1fa82fe8d3f06a40ca86228cd7268c36886cd0d3e1b2c28c82cf11de27e215dc9a913461bb433589430a4a1c2c47182bb1405206640c89a48daf1b5c48344a18942241a226c4a113610f2e1e5844c86a30d445f1490982ca2f92483cb45136d21c65a28d9e88bb17146a18d58889f113c53e845d19b11d2e2278cd48bc7113c66945c58b8a2d1a24fcd5d093d06762a7819c8baf02f42eb8998854302f42f18998853b0a744cd82a10e96265a3e1c25b13850fb600a83ec8ed3267c1478a9b0f551cfe58e89a28b6716445af455389de2d722a0c48316ad14a64b08a91168113f634c8af0897b05643b44425934e241c59f88e488432c2c4d343eb88f21cfa188c311159d0c161f58304878f156c5c043c1900e1dc44088a6a874b151c2a043a19b6a36dc3c18b8487332e344cf437f94aa26821bec26d134209dc51b8ad6814f269405380cf08490dee29489a686eb020c1e0426385ca0f1a07cc96d10e103d62c785b30aa501be44685d510f501a64cc80f913c603d202dc8a700b5019e4d1894104e5018e4a388c880b70dfc1d283990742018c034805b00ce0bcc0e88263176e12f41ba837f06f60df44d382a90556266421082a913320a8c15582710bc613f44d387bd00de142c50a8c2f183113f661288890f6221f2210c90b01ae166c44685d510fa1ef413e818d0f86251c4848420897b07441bf8263134e0df41d2806300d2016c1ba8c370d0e1e5c25e85b5133213f43d58c39015e02f43de8c2a98730a0c59c8c1705a130de0e8806900b630ca484c909106530964d3875d0a263092617c3e7134930964d988e7021a0d0a51fc3e507ce0b22484c8b113461e1413e817b08b6266c5f7817d0e8a29dc59b4421934e09f459c82d10f2e210434389a505462a4411784210eba239227ec0b91215098e1ba805b00d2018c1d2837f134e074461284bd06fa098c6208a3f017602e461c87c30f721eec61788410f2e269428185b312120bc45e784fd05a128fe4858c330d0e28fc3cb87951876269461b84fd05a20b22619c503134912f625e8c329883269c3de8c39121630dc2854c3b831a09ea61cc9df017a30ae6158996985f25846174c37831609ea612c26305511f0e4d4871b096d04964d384670d02049424689b289fb0fa41f283d107c60b244d189a905aa25042ce88d284c707444d3837f074a0e641d0806300d2016c1ba84fd097a30cc131890b107a2694548822f02a6142c4d2826105460aac61287c29867140c4d24c2f8a062692612c9a714461d7447344fd89fa26642da81d107320e84034805b185e016c03483a10732074427e89990b6a269c6198289134a140c51184f5184930ce4d3823105560a8c130875d11ce288c4d24c2f8f86140c4d24c2d9352251c3768524984b09843ae88e68f870aac151826108ce1a0409280f1136513f64cc81d1134e0e641d0806300d2016c1ba87bd185a16d44d3818b05e21ef42d88a15060e30943ca89a505960f9c2f0850310fa1f0c4d382ab051612344d3846d0316269c16a846d04c205f40bd827115d2266c2a785450a8e13f2616c50b00df01bc48589970bc630ae446887c984b15844d387ed134a241c1f3846498471c6c16844bd97e220f425e89a8983b25044d44c19934e144c23689b3091a269225ec4bd07c6269260bc3e5134930564d3850b182311e42334acf87ca2b3a606cd5b093d300e2b086be92130b2c12f8840809b01344844c0185220a244d94bff815e02f45e8899687db0fb45674bfb8a9e151406c4bf38abe279a5f8c96110792fbe2a6854f06752fa636786c497cf0aa42814ab19346144c5584bdd834e064436446638cea198a562c1eb15892f6e0ef8bd9851e086a5e9c0d913be03421efc3df07c2)) (q (ReplayFast.packedGroup 6 0x1d843b882cd076a0ee41d787ef00060e743c9891d134a2ab451d8491083229dc1008a690cf61d5c1a540938dde024a090c7bb0242203c5d14129933e12cc1478b12812724a43768b668123267c1b789a100be0e9405180a1013e027461d89cf114e269c25684ab0966024423388e502fa125c40d8093025226844a0899f114e24a448e892712de25c4279828f162626642b081c90b62162c5af85d1107a161411d877105160fec40e82170d8a23e417c80bf02ae1e24385458b8b6216cc2c28bd8825321ec4458129051e2c4a094c8a7134226642b081c90b620a2c30f860f0d8a1d7c0ab8141025223b447c880f05f1024e4cf84b30122024c1478b1285171b3c2d888a713421b2c368851112fe20fc2c5828a89e7267c2d98c5c874b222461c4093934e028c05088e5092e30ec233817d06de26844a0805f0002027c4e788a7095a12cc4cc856103920e9447c88fb024228d427988fb11f215840e48941114e2344049887b110615c45568937147607bc5f444f3918e04a436784f30d9e055c3578141037a2bac55882ce89e7194c4918426874b30ec4cc8561134e028c05088e5092e119c0bd817d00be000404f809d06de273c45384f3104219bc36586a90d8a00fc33a82cb074a1eec5838b44904315840e488a7134228d4333809310f622f44458883007e1aa436786d10a2225fc2b88a65107913ce61d89990ac2269c05180a111ca125c233817b02fa0dbc4d0894100be000404f809d139e229c25684b309e619bc36586a90d8a00fc12188bd124e1dd2279ca35118e199c2b4870b09e6049c3338999128224a448e8c41155a2b8451d870f032e183a279cc3b134e028c05088e5092e158400b801106de273c233817d0392017c45389a1002a2dfc43d803f10421aa436786d112fd109e5568a3a8253158445386c30d8a19ec3af870f07f620f44ab891d084d04862b081c9114e1b2c10086c5055a1d5c3af81570cea1bd41fd8b67011e247441e40938ac21dbc25684b3125224746208aad1476055c4d280030d9e050433d8c490e5502464cf805f0002028c050809f06de30ec4e789a7095a26842428479025202bc0488c3b133e000405180a1013e0dbc25984ad134e02744e7805f090a11e42418129015e26642b089df175e364c4d089411176229c25585b10c3e183c6d382ad0eae1d7c3aa839908ae108c216809311da36dc09086710cde02fc5fe8bb71666085c04180c7018a1c641a08cc7094e336c279412191be2334493892b10f62084314409194be266423c84851282267c45384ad096623dc4cc8941133e12b425584b30262231c33388df148e023c2da85ab02420e6438782310dea115c4168091176e27742164a47918e26642b0899f0c3e0ab41cc8457084610b40ab8093105a194c5db8923155a277247bcb67146a249c33788df024e23dc1cc8457085928d64538b67059624743dd8aad0aa228ea476c8a7134223b447b88f3146a109c4b78382946b16c445389a10a2225fc41f858b148d0a2e3c98a76825326844cf852d024f250445382ad055226642b0861f037a16c452f812102621eec5b38551123a249c51d8a8b0cde090c3ba412194be0ab416589c50cce09cc53b838f0cf6055c24b842280bf000405180a1013e0dbc61d89cf134e12cc4d0805f090a11e409084b3095a055c21184570542267c147827c824328d42ef899f051e2664589405f934a269c05180a111ca125c61d846702fa0a8400084b300be06dc4cf8aa30bc226641478b1280bf04841d78129024e269c05180a111ca124424b8c3b08ce05f41508001013e02741b789cf114e12b425584b305161eac58982ad1332158457185d50392080436189e90aee1dbc0ab81f50282017c36789990252049c4d0894112fe020c0dd80db14ee2bac5d08ab080bf268c5d080db01aa00e429c8af300bd28d64d189410542229c63181310d2e231c333865304e6248c551852d146a2f9415689990d922ab453b4c6395c6267c4cc828f16252a8e16581ef0a5a2f941568aa280bf017c1174ab18f0a021a145c28f133d048605180a111ca269c246849114f2125c61d846702fa000404f836f139e12b42598ab1133e318c4cf89a112820a844538c411886055c33a814118ca267c4ec8b1302420a2a632c9990ac2072414787ab055a19ec4f486cf12fe14440dd89e714ee21ac3d14c6395c626641478b1298c3156436786c29563028c05088e5134e1234248809d095612cc55884ab013a028c20689a3014223944d38491054212cc1dc8a690ed52ac620689a308620a844cf828b0f562ac415149cf934e266c241846702f6267a45ec8bd139d2de65bc89a0971b1b2c4d086cf171a29da62fc005059d27765ba89dc92ff268428888ab12821454415888b11061e142b88aad059d13ce4848c3b17860d442598beb17ee25fc1958bcb17be2fd46058983180a308441489891b8a3414279836f134221e46958d151aa6304c3488c1b186231341f9844f1322197c4ce8bcd1372178c6738cfd1a1e348c69b8d4b181a2df46d68dbd0cba122c2de8aa90cae22b42518db91b5636645dd8d471a66347c6868cf919c6333c1e58c3f188d31761478b131331316e4d28aed0926024c2164c59920e1ffa62bc845118531564d1814308f2026604c840c98a726844cb888d002e000400a869702fa) (ReplayFast.packedGroup 6 0xbcc57549e1829a08ec38489e1045d2ece01c80d0975b0b9440d4b998ac206f44f34935926a0f2a5cbc1570d7d2e3616684a705a60d025bfc489033d0fa609b83e896f726644578b588137026c1664b678b5e2b1a48bc787122d018e03189a8968304fc1f44b359432336a414c9a51c0613dc7024259984220a212ac25904aa0b32588c9a1111a24b2587cbeb03c22fb24f7cc13183e2cd20f0c1e1133d102620689ef08112bce1de88a88f1336ac6a3878895c321a4345497f9a9625fa56ccb7d1b592b1e3dc87bb05952ac6020833a8f5b0ecc3d649ed933e0aa45e787aa868b0ecc1a2414393460b8c0a1417f82fe27b2552c93f154724ec3b14715859a00e438a454f93460b8c55140418a9e01044cd416790fa059c3034aa389921032537c2e306850d1601c834494cb176c3dd872e94a322c459c8466949b252c4b14a47984e09246144287855205ec14980af050d28d65a98b510c8a190c4da4a33890a239a518c7770595277605e80ed01be2cf45a88314887302f44cc8b3b16420c5211ac3bd04690fd605e8439173102f65878b1107ea02f44cc49cf980e306c0904993915e1fe24c4c5e319cd25fe6068b96843304f410c443988720bfc5908b3c928b22c447249179342222434544fd8f6e13f2205c9a309be11ec09f84f31162102a437c86f10e6187a48ac9a708f20f64472490f82f623de24188e691db052408e8516917b020c040882a91030d8c2e04821806a266c2a78b36867f267c146899f03be0c02021c2e505c61d92015c02b00860cfa1e6c9a305be0f344f7840c903b33bc3b88cf0901f0f2c6188c468ff733bc1e08cf0896712cc13e478997763662295c99f051a14aa357c6af119d1d9656c89a0826b04d4202412b82a604aa2e2c9090b8a217c53e80450fd635621e5c90907951d8e48487fa87e724241f94761921226221c0c909070110ee484843a8deb24244a2449d92121272372c9610dd6233a357ca51119519a62ea88931101196627188ca8ca311e44d345eb89262b1a2f4c8af13cd17464cf81df051e26da2c5c8af0cb116164d4894711a5157e6678ce90f4e263468789931a46267469b8bcd1a9626e46068a6f135d14c629889a889e704fc1468a9b00f2085a256c9a3027a10d42054419986a20a43948aa487d3137c10b43c396ea2bdc166437d87d2269a145c55917d1098e24284790ee9095e4d3848302f6119a128c99f1636277c53d424f8f762fca0cecbd50dca2f5a093c793108e1a1a092ccef102233c2090c6911861043e6c98d9881df121423c88cc81cf2bdc4ee40e594e22eb435540a38bd617a459b409f94661d5c4cc409d898e144a049c7bb0abe1fb2048c55910221fba034c9a714f227d4346405f9876269c25684ab0966005c1b789a1013a027c05080a30002005445389cf00be265c446899f00d226844cb888d133e269c282859b0e8a24b42808b8d012617542ec85db1332297c1658be30cca26941ca850708421a0c3558511090a19d439188e5105a02444ec40939096265c3a2859b0a0a2234453899f134e0e945e88a1b01262ecc48e892712de25c42a48a3b0cda0e542838723049e095c4d283eb07f6119c4728b7b1206203c17c817d0cf623e4048823280d301a44cf84b3054217542ec85db1332297c16580e5053a1eac15440e5934e19a42ea89990542268444688a7133e12b425584b301ca245c49189290de215fc2bd82a902f61eac34189a501ce1b2c5c6815f1475039e14889a713421aac35684850a9e17a45f788e5067e24b4077848d0922300461b812909fd03964d38669133e26844d284210d0603944a089bf188219d45bc40e5933e269c33489a5084212ac25989a11346050c23c842506f62394206848d092210c420c80e50d06267c42588470a2229dc2e686750d5606745188bef071e0cfc07782ad02410396072890f122a20f4330808f0cf20aa437a40e58d06268449685e90b2e1ab42e68b8d14761e4c1be89210fde19443304069874a2f4443e891312522474493896f12e21eec131817d149a297c2e184670d02305407a858f168212144d18bb3125a2d7c047812713321c3c118828318a6269411f824104720a7433784910d2a181c09288eb0a9e043c1fd82510d82158c03480e701ca0d02131c99f1342265c44688a7134e12b42598585133e268444688a7134e12b42598743145e098c3a1829d133e269c25684ab096626843348661134a055c33a86790842108c14582830e1e1bd422b883d0a6e2f0428883fb171a000c19988f90a71098e16580f50b1e2d04389892d0a022d7c1fd8b8d120619ec190870f071e1b143b185590eca14541e182630cde13ca2c2c58b133e26844cb888d01ea163c5a08bb30e2624b42808b5f0c0e065c5c689990a2a0aa4190870f071e09443b183fb0eca0f0c2c282628b170b2c3348661134a19d421086830a2a165c51d458591f229aa279c8f90d510a2e15682a9097a28a451d412988322762090cc010f55024620c840c80bf005c1b789a100be0e9400080a30142027461d89cf134e12b425584b3002a267c04889a3028611e460a842511ca206c206817d0252266414589990ac20d2445384ad0966081c04985b302421dbc4d28419045e2784119412196ce0b2c51a896f02410a2e2b083a5134611e440d840d019e0d2462a88a7176e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c08e8b5098e313946384b878f3a2e1a1a5c2a30695329664e8be5024a24fc39d8aa293af26642b0875713ad327e6718a9d193a34dc6524c7b9922128c6dc8dbb0b92364c4b94c4d97fa301445c8ca6988734e46a546579b72195a5f0cbfd0cfa2a8c3484b878c92230a51cca39105d0d96425883e86bf30dc1b2835e940305740a88b788c17182c5ea49958f1236e23e1cdb501ce36da36acbd50daa2f5a350c4af140119ae2aa86c283331a840cc866a89e7005400684f284bf097c3e146f1829e1bc462147618022003c5c3444f8ec2113a1c0c381089d262e3b0898a8b7b0e044c544558b7a1152220c5bd0881127624e8994978312746924a9d893a348a1a8c351178105960b28bc087e731341f94a6797c2299a1abc47f06ad1fa648287e915391436242850c94a329444d34c75995a26a2639c1d3193d317662e8996989731d44cd4b8198f6268253ccc7313510a1e0f58286921f243c4d349f994f2269a4c3c9f9133d0fb600883ec9277261c4d4474d854e19ea170c021003a0b82331c29d0e9905e634b8662828b02fc0a2416982d22e02016c17900591d8e49d876292ff34dc4bf4c47982627bc4e784a59896311c1f984a4997f079465ec075042d32ee5a98b51181e2a1a46acd4b1a5634da0eac29d1739022603c81d480e70224039489d913a23525a4cb490ec532e603f80a888a311446da4a019a56280265bc1d7040a08ca02cc22b00b208ca65acc31126929fe69c8a7e915b22b44e7435f86be0ef251ecd2b1a6519fe4cc815b14790f2e33f83ca996717642ed82ca9963267c14681df050532be34988b8927724cc348893a995b2f8c2c249098cba128c4844cab8b62183a0dcc1b914cd2f9667d8be4915b32a4618410b96a6042c5a846098d2618245eb434d96a62d441a68a8691472a3443681bc8caf122c25185bd115a115432b841a805b02ec01646c19106228c43f4191834e06443604ca98e52304a304cbb10c12266a4b4c9690ec5303e0028b848e6f309c39b8c28849712f41674249984e30a439d824b0492213a5b0c8711b59202e677880b19e125a664a893a920f33bc678812512d1181e607860684ff241c1fa827f16490c7e4cf871d063d28665f28a1916c1047e5a9811f16a114ae154852a994f1a446184b7f933600f45bf41b383662f0a08bc1171741182634980bd0c122f52652cd4b1a3e303469984a1177a043a651cc4b07e532864368a8c97bf36d41e18db693c330944f0417597be299a095c17502552d6e1aa8b5a993f04cc5a1460b8c162f5a57ac59115e9327667c8be4869b0bd45c2434986920d3440d435f86be30da64dc7ff0d2532664448280894b178c1e584a4992f347c6994af58dd22bd20d2c99f015e0692500cd15094908b6500822c88a311446db48db8d26301a389c8dd11b61c4a64ac693125d324e2518c91915a195a552caa51291323e49f87fb129132366688ce2972f2e5c1174c8b925e2a8a644cd33190f33e45f28d1e8c4f266431681d90c4d321612a80050635320e5ea8bd7038a0bcc36a4c819a662ef263fcc47079531f63498c07183501ce039890a94db26a45f18530935f136c4d943df87be2a823c6c78d0ec5114e4dc8b7d14da26ba228c45108a60b3263dc78712822a7a63ccdb918ef36d45db8db698eb1b2c33786a88abb157407549cd829203da04ec29f0772027245fc0af051e22fa4a8c9a3099627324a6c951129a26d2639c4e718e3130c25d4c6f927e2522636c26904ca1a2a635c6e70dd20b2a19dc5cb0d59031e06380c5067531a6613824b1851319e2d5862098cb1f5443c896298c7022c166478f826e247a0e1c78f038528366778a0d19e131762a4862f0a1d3156065833a8cc319e433044098812268a213c8b3084d314e4cd86cb0cda1ab2591c84b164531264cd86cf0a921a9a5f9cbc317e530ee457887c981f065c28f4bf98f3a230a5f9c83117e52fde28885970e2d25e63c0897897eb267c0e88b1a9213122c456890897e71a4c57780bc921b163c4864bed8f0a1d9a5b5c9bf16f11b5636a86db059d091e1238b6a97d704cc5ae4be98f02270a5e2ca9109de232a12acc2704aa30a251ec767097a155451e8626961f06440d386c295530bcc167416b829a05aa0e3c501038e0b3a37ac6f512911dbe2b0876e952734846994a7d8f021c0a4b4c807059d2016453887c80572d44083802b05991c8639287230e42201416749098b7a195c554485f92d2195a414c88d0fd717542e2c8ab10f9157e455806e894b3414414855e821f20a443884a51526043a05ecb0f017a2f12230cd05161e02f42e240459a0a02f4587890908c229f4022885f0fd63552586cb0f017a2c324d7c829135d2526682894887932c3c05e8909079119fe05e8b0f0cfd265668289948cbf341432f404b817a012a3d2cd05017a2c3c48487a48deb02f458786f4926702f458789328cfb02f4587867c8fab341458780bd12121f52418c0bd10611e3605e8b0f0f192d2605e8b0f1691112605e8b0f08910c5605e831485ff02f417f4693961e1a4a22ccb0f017a11624c0cb0f1301002e587800b17f2303a2dec8290b79195e414865697cb34146864bc1961e2fda533cb0f17e912766828d0e819f0d0c1a780cf077900d63918a66805b00d4016443b961e341405e843b12922cd424e4bb78786) (ReplayFast.packedGroup 6 0x3402638c8fd14492fce156875704652c3604785b5045d28de6b48b32903f0cc440f422d845a08aa512ca371345201e64e8ca5100e33ba44dcbbb0d6f33246a445ad933e079c12844b98b5a212c4b08a2517e112de4d484b7097118a644d854d11fa1f5a0dac9a707ce1a02027c2b5009e06d22d2c4ef0d6d16262c485a50c5128461fa8bf2817b2c3405e899a880f268c2568a11080d2ac62488a6889ef13dc4d24a9182be05745738b23133127f64cc85d51156183a456c30715610d461a88bd502ca0cac5d88baf13fa2f5a1d3c9a1109a0e9a35bca9113511a4e35b88ac87970f2c349450f8a1e266a51cca39134111666ab899e8893112422c4b0188922c02485cd27134105ce0b981b886130c244d341e583ca242a203c4071345280663889a8922f057c500465b922e268225ac9a90cb612d2309c7490c25058e0b18d3e9a0f341c0dc4d6b803a00640e24d698046007c0e241b182ae06c436249c7807a271a6b3c03f01a5225e44b89a48913268c09f8489083d27d64d3868113ea23921a7c479069d326e23c88e486070b9416b83031341127e24f8d471a9221e468b894a94a30d7417c4499934e11e4528417392da269c6838c9b175e2f2c5e1849902e535965ee82ce9ac7259c16742f585ea1a726b0c66f06652fce5f98a549abf29dc1c74a919522154c53188ce9abb2ce43404d5b8f7a34ea16dc29d0f5506064d184df13460b6c0c0442d934a10b44f984289ab30a745fa4215827e137c10a8b4082c7350458c81629743353c072456b8f2615ac3f788070685045e4cc8767059e16ac31141119742045c088872a90a321444614d578552079c13d4d55915e21d26a8c61f020a18aa6a7c9a30ce2250c1394d45938a26a26a1c94311a5060e4d3818307e21192611cc23059129be23c8a6e9a7b0ef4047850284d309a413b87ee91ff1ef45ca447d91fe11f269dc9a7090a119a64dc175117606e2258c17d08cd0c7e1f783f109620c7a52acbc313362ebc45d8c9a90b70a3c26781df14a9214e6a08d3f0e821d1c3d2c85310b626d2022c7a512c60114610c8791a2d0ba616982e88a73268c16682df0a712c0622c8c7e8adf229c3434369914e15ba1b0cd4917750d7e11d823d06be0d841b482cc946f19c451b4135934611ec09a89a293b3250c4e289368e6330bc4ec4309892a2c020c0c9a3027e1cc2026c2c9061206040264419980a27bc610841893cb265c2cd888d0a3d22b61658ae313c905ae16683bd02d511661fa896d179605d46038459115a1a4a69ac89b0b2d0f2e33e83ca9693304c5a44843916616ac4214d1187c6269a485c00d095e01e4485483d915620f20e2c1c51176266a679ccf3134d07ee10681fb136d167e2cf8d109a63267c14781d1162534be5fe8c130d22322a349c3f512da2f2c0ba87ff0d2631345fe867d0d2224d2238c48308e134b62a58b368c0b265c44d854d0c09101e09e8435080d34a64d48941138a2302527c8890d6e0a0204cc0990809227632f899c8c2723ec44e44e783ae139c11f82308c232d4c59186130c22293a693cab517ee2c52692c4ef0975348e6248a6b059d208636988209a3b2d4c3218b509a371b3c35441ff83fe1aa268cc48511c915a647e86710ad123de1de88f705992dde4d188fd0cce231c2b44901877a046461b40b7934a05545bb40a5816e0292284c2b50a111c5611d823d0e290296052890099132eec6448d46853326cc61b8299043512964c584a49a2722bc5638874864726946d385c90645344649889b4947316dc2888a3898e30f8c6384d0f9b8a1972287c5490a1e069c59b4bb9977236d258ec17103261aa247bc07b163915462a882ca8e171214385417382e623da686c8390d1e21345c84d0b82aa08aa5cdcc05173631fa684cb1f0e15027623f809c9a0f03e445d817489531d7425442af815e0aba682c8ff11c9280e11d813d0df50abe0c382af1405340e1ec88e4986330c41f947258e4a1e6a680c1e30e1533ee57b8b3299eb0fd467a4497892e269a67cccfd09391ca6551872917c133de4138cc699eb03e40ba47d78f0e1f5a679c3d9182933b62c981f103e63392390c8030e4133ae0a886fc99cb269c285825692932eec49f8d471292255241ec5b5107933863de842099bf347c5e38c9c99bb176c4e24cd995362b32547c99f051a2a6c4db4891951e2d32374c0af0dd11826001825488ab266459d86088837115420d477d8efa224252dc3fb107720f452d883a99af22345ca4ca9854202bc04f43cb926a32a41e54cd58ac206f2669c77303760dfa33fc1590cfd33066a3849e99631d2c6734c3b839e183a54cc3af186d29d62908a750ab22a625f5c4c7198120ce5a986b916a1165e2cb884b106505de0bb8bea8dd30a8437449e3933e05ec19f89e319612e562ea8c3a8dd32e5443e44819336269c4cf817b09060cfc240803d138e1c74059850b07de095a240c99b134e267c19f817b1962278c4cc8cd3132e175c4468c3a8883110424046e78dce1ba45634b6793322d9c5a64cd38f7a266c4cf842113492c8e5a98b8516a1289652d8b228b9f16642d685ce896f289425b4ccd85fe1ffa665ccfd15393326695894a98f7366c6d58dbf0cba122c2208c7b09013316571809e993f339c67e849d133a327a661c4cf0102086a660c4c3029132b65518808994f)) (q (ReplayFast.packedGroup 6 0x177c2d78890863326644558318921b1bcc486469b934201e434d4673915e19ca2ddc9a706fa16ec4fa47c18f821f1c3f84b31932e02041d9828f166132ae65589989aa326940a684350281135e04084d69a9725842ce88ce94973184525828a9a5f0a743d54089817202222eecb5316a2041c2ee87fa9a4b19e429a4cdd8bb23372471c37d07a2238a673c2a909260efc27a87b2896b0f8c25a4cc385be0b3264fc2ad16f5322e2b0875715111e2e54d878a990b15542bc4a318ac228c2142c16f05090c0e16c8303134527de3ab89f698ff05ec2b3431d863a164a4fbc561115e27da627cbc31176273a626c4191945093612682430d89311e0e88241046530d623e83929087212c4214c1f811e15f25ffc48d092226ca5edc8af03092846508892e946728cc4d342f585ea058a5cbc99b0a8a2cda3d2c7a51a7d263e4d282eb086610b24c6c98d131e2cd46734b5996b226625b8c3f50ffd2a262da8a31916618aa417c2e5105d11ae4d3848308d504860908c7e93e3077c4cf49cf979605d2478c5d5164d23ae18582d08cb3020410d8cc30cb1204601887ad80722be23d3c4df14051e4618687ac8ef70b3c290881114dd1b9e4f88b96837f06fc0e6860e8dbb265c6a880d6879f020c1e743d387a62b1232ac9970ece1952324c2a3055626ca05bc0b7085a05040ab85588acb074414787aa8ab3125c60143cd879a0ef228ec8a70f2a20e2287c7910ef628c2252c88d10091206367857887e7307c61a427f91d623c44da418f82163212092c7550ebe26d2087c67717b502c65088c8a8053267c4d289a9134e0f8c01480a1935207ac25a4029935226944d383e30dba12044cf8029134e014c59c80a1135209fc005817b133622ec0c38bc3175e0cac5e581751816260c0588a55180e096461f8ca3089e0a846a989a1134a0f8c43c8d2b031e34546e28da71be214746c98cfb114e331c2f1810f134226a44d3899f0052062c0c68cfb198e229c28e8d93090209fc005817b133622ec0c38bc3175e0cac5e581751816260c0588a55180e096461f8ca3089e0a846a988791a56063c68a8dc51b4e37c40578bff132e223440283f3132e328c2f1844f133622ec5e18baf06562f2c0ba8da70d9e1564092850f0a92263c3a28c4d18fe12946678db51b6e2ee464f88f319b61f843ec86c30af20b143248a8887e7242c1f98c47189a049c4a986710dce00d42cd87450e09043e4cc8b3b013e15846098c47139e36d46db8ab518fe23d457b8b23199e2ccc3d3898f093a2a7464f899d1a6e336c5e68d4b09263034682810f1776351c6998d1f193a202469787630ce2159459346dd934617b22b2c3330d9e045a18cc9990eae0c6228ec9a9134a269c1f184ef0ac912064cf89a70052269413a851c8053268467d89a9133e077c4d4827f0016269c4d283e30052119c241899b11761b7424a8bc3175e0cac5e581751816260c6088d931346331c4d088791a56124c66d8d151b8a37c461f848113322cec459856105fe295460382590542027c60989cf16e226a413f89a7134a0f8c4cf802908ce120c4cd88bb0dba12545e18baf06562f2c0ba8c0b1a2a124c66d8d2b134221e46638c111346364c2408b3b05fe29544cc8561116630fc00589830b7a37146d38df1053a277c4cb85d713ae13bc62e84bb09c626fc08b8ab51aa6311a5b8cc4f16e133ee15083a496e331fc66785bd1946178c66d8ce7131a369c6a982a1094a327c0de81251629120661f89a904fe002c60589830b7a26944d383e3133e37146d38df1136e02bc5928d5307ea295460382591946178c673898d090231fc2528ccf1b6a36dc55a8cfb193d12064d48c4d04223492014c9a7134a1b742498495092e26844d4899f0f7a00a41508805114e22344cb830b015e277c18e899905061584156861f037a279c1b485b114be120236ec9a9134e26941f184648db32f545eb86d90dba26d21c4c38913452aa60ce8aa894171fec64e478d97fa1a443c64a0981661c7428582d71411243e44588830b9523861da887a87630c1c48743978762282a1c4c0bf16e2298c47042dd872e0b741c447f7912630e20cac1950fed14de2da88ab0a6d360e05f81330d4936064cd854d0d452a5e43c8a96896b26a427784b49aff34fc1cd8d4086830d541a04b7f87ca2f3a49ac9330d2224d2515ca2b13311e963d28d40805f04fc0174a47933604fc5bf484f948e213c39d4d7d822a01f40684c55876631526bdc4f712c212ea608cc11134d35e63cb842c968704dc5a14d7791fa23326bacac7114e1fb26b9c17d0d0106a60de851703520b3a330ca5f0cc1201e2898aa28feb338c64e880719e1144e634851286830b741a042b98fda0ae43fa4d71934a1234217842c94831ee41b449c7938e266a44bc9a702f6225a50ec9990ac21dca302c997143a1d142cd8a410c09340e4d384791a0535be4cd854d15a1144e39d8003148e0b321f9c3f30bc631fc28945cf806a14442e782ce84ff05941a8832b12da2f0c13f8bae8627269c18986808df7075c37d44ed935213b44d481eb09752aa63718aa9038935b64cc856111661d5c2da86208d430c7425f45139aa61a8214bc2970a25355e16587951461349e34e800302c519a645787b10cd1340628887930add332666489a899df1bc41654cc9938a250c4604ca583ea) (ReplayFast.packedGroup 6 0x2f2e5e58d8c9bd3304c6f44e05806a3812706c9a312a61e040434e0b91b633f2704cd2712c5381e68b8cca9c0b1e6c1674e03993a2f02269c4d3081937de5998df68dc31b8434e4ded996237b2700cd3f074635026ffcccf1921372666389891b92379c6674de991b637a26fec8db195d30ce0478c329a17202421f46e18dc21e92427c84f089132466058dc8909f213c40745e5934e0f8c2f244a3992237142514c63876a21fa3d7c7af18c528de4978aa3198e31bc51b843a856b0ad46854dfb93461cac4ff46278a02189c1674df9978633d44188a669bef144c5524c1f8a22307a4b4cc130d2225a26facda91b3137ce6a98c0c9bdb227c6654deb8d222e6a6f4cc1b1bcf1a444074bbb97fa36ca35bc6b7177526ce27584e5136537960c6899e9a5b266c47e8a6b14ee34b4167498f934a124c4c74c09999e30226bbcd771345378e459872c9bc32dc464a8aa319b631bc2ee843a9bbf2c3441f438191260e026eec8fd15c9376e6688808821304243ae4dd9855a1eaa567c08d16711a8626486a08d6f2b3c35b4dd789ca130c24d4dd5876a21f2412c37d08ca20944d349cb925e3254083860a83bb272c4d44073817207740394c638efe270a11acc630469374e6da88f31b6d374667c8dc70939373e07c8c4f17610f564d182c907aa04dc20f4dcd94ee028a1b9c8bb199a325210ccd3f02c60dcc11d821899eb2f0c67a4dcb955232526e4cccb153a371e59a8ce2805f266c146802e9b3f0d546cf4dc3853a09f23f5c8930fd5326e1e88493060e326a533c8db15de0fd24d7c0bf0ce2268c26481428eb30d7c3ac43cd847a1cac1e644d589aa26ba4ffc9a307a2102207cc0f902ea299c4ff8b709b832bdc6d44db3995e203c3484da99776349c6a34d9d865636b44b68baf16762c9414d82849b2f266459d8b21106136360ba8afb05fd35be1f282ed15d9355e4d2849308590d962d583649a9726844a9882a926312bc692486190c229da42ccbd313dd2156498885910aa0b3a692c4ef03ae12fa683c8b3107134063a28d6e99ff2dc464a47218e4200d253ac8a714e933f66098691183630c217fc2ff02ea299c4ff8ccc99eb36b45e58a67189e2ec46664ce993362ebc45d8cf498e30fd446d88bb176106964c081a4989b22e45e9898313de3132025cdad00952a7667f8a9c978333fc5e0449d99fe12724c6ccfd17811d2e3a5898c98171d2c67445e38bc62632604c5e319d10d461a88c08980f0d44605400b86a2002a0b2c16518112f4e0b28c0a9173059400540bd817a22e2497c0bd125d0fd605e8c0681f30fd407c496d87ea25b217fc2ff01f124d6242849711c9143e28782ca8893112449a4b439a9626a2330cc6b0cc120464088996960b2b1c6ab43cb88920f2a52ac6971a4927de2ea89f6850b0a144cf43b18762269a2b2c565133d16262ef85888ab312542ac41d383a62d0a3ffc1611a011f4e63889a28fa3052c694477d97a6265a357c6af13511a962aa8a2a8b771f4c3e886a488ab268427e877d05950e063d88b0485270df452c89a483732f2c427817482e7267c0b941a5930606920b9c9a71a622cec17f8d071a6226640b988af02de331c3d88561134e06e459d82ff016a02cc14987cd0fa21f0424b89a5147e11946c6817b144a266a149c7b10dd105ce4d38d3116760bfc4b68165060e05cc6cb8c3f0702328c6d4829308422692149c99f03a234c41288b3b05fe29520dcc9a706fa34c459d82ff12da05940dc8307187e16ec247817314aa36720dcc16f198e34c44cc858b164e2cec17f896d02ca30fc0dc8d31133222bc0b78cc70f6215844d3837d09fa26941498d31133222bc2b0837d16760bfc0b78cc70f62269c6c686e91a0d0a4e4d186711286231446388fd138a2b8c5f185890ce61f1c3e988b50bd61e7c2328a7702fa05ec35441b993362ec40dc82931b2e0e046518da908aa1ffc5e18be49b631f043394d079a0e31fe1498c7e9b1b269c23c816f198e1f1c3e085eb112e10942368d07061a0c2c13880b303ce36326d1c30d0616079a683cc3f12da05945d78d071b2e0e046518da914aa0a9c0c388b69b3b36a46cb8c4d99460e0229ec8b118290696626838082df05bc61f85bc82df05bc5d8832b02ca266c6cb81b905fe2cec4cf80af0552074429e89a682df267c6ce816512da0bfc1a88b3b17860cac5d7816f034936766ce8da3187e16f26cecd9d187e16f26d6c2ff12d936a66058c0704b1368e4cf8d97134e07441478d3113322cec17f896d189e15844d882a106313686609869107e5213e6348d6b033a213a6cfc2df10353676609800b0d2226126cbc00b1816260a4c7c9a507a2263a5a4caa113451ca633e872894072d4c3228b5083cb004c0f2431180be0c424a8c1d7140507060ca81c087c30f844a847298e522d22567c955159d36460eb8aa09b1f008400c828f077a01ec0e888a8800f1d0c0034d8d96720e626c5c03f007a1a9225ac4b5135136262da88ab1071088609e83bd04412f5e3488aa28d6f345c4aa86b6832b06543f64a758f6229d25eac37d08c91b6e5ea8bd71ad61b6c63b4a199432327241dc4f710753576150827a97cb2fd44d3466185961994330493f934e357225fc4cf09370f8c25f443f993a2f9459a893e877f0efc24d843e9b0f269c0c6868c9b0b0bb459c45af9332))) (q (q (ReplayFast.packedGroup 6 0x354c4d188bb1342345c592896d17fa05946e78c3f034a10646518e4b0cbe137c6ca8cdb180a2f0c2e48403175e2dc46d98e27199e338c07989a30b9237142eb8d950eae155c6d38d2b195d03ce4b48c291a3e369c739402f932e08642eb899f0fee331c4d18479117626841718d17164a25b45fe81651b9e30fc20c8ca309be336c6028bc3133202e405d88b109122d3c2068099175e04dc5b8850b1b6623947138ccf19c6269407989a308f226846d3899f1b8a354c68b8b2512da2ff40b28dcf187e069420c8ca31c96197c26f8d950b920b8421884911ce62cfc64340259346137c4cd847b027e06040bd828d09e600bc0cf80251162102c54d840511422e745b641ff8d9607fc3624b3f83a22e9c70e8c01167d086610c89a699bf2ef41b08b19191e252a657c9851a2e39cc6d78d1f1502327470e82f4843326844d184df0432100c4d24219934a265c4cd8bc3164a2ebc5b88d1712da2ff40b28dcf083222e460288bb195e1a44618844f1c96197c61f8db31c4e354c4d1847913420f4420f8137017e17244cf8d9519b6371410c89971b8a229c6a98d1717862c945d78b7117fa373c602899b117632bc4b6816508321a446188c3f1b66389c4cf81d11172113c725865f1342336c2a687b10b16266459e82a90c3a1eac16d817d031a2e7c35689310f921b2c2e087931b4e1ea47398be11c6108666638ccf19c639dc6e289a308f226841e8841f026e0b8c2e4899f03a2137c6ca8d1713ae0aa430e87ab031a0a2414889310432268c4ff84310b92365468b8da70922337c739421991ca142c0448d2b1b4e26147398daf1a3e2a0464e8e1d043139de4b48c291a3e39dc18689311b4e39ca73bcdc5134617246ca8b091b4e06344988e728b0f161c165431b8cee15da0c7caa3031e0c6c29b8b3c9ceb042c022418f97fa2a8c0c787289ce734ac4c28d33135a36ba6e7c96d1b9d39c660684a110e22d844e08dbd13761102330ca650cc11b9637289a89cdf26a44b088c89cdb26a44b085849cd7301c4f74e498b162cf2723cda7134a268c6ca85c91a9939166588e589ad3217c220497f935632745e689b91a3e27046218e448dc734ac6b486e31666349c723446199b634ac4bf445d88ba11846b581629c8f332c723497f999e389c67189851c922f3468f89b9193a270470e8e2108360bd44bf4e6995c6294a723c99d1c8d391620d8c0d1c8939564e08e548ef313dc3bc4e67822210aa726c9ab177a2f346cc89bd1b5636fc7264e658bf62dea5dfc9bd18f51316262829687fb10041fe465795b236f432e89ab177a2f346cc88711b56195a5b1c9d3177e2d8a731cc6f12a9398649388c7118a2b8c43a4afb95f603e2479c8f30a4d06e6609885903720fca4cacc7705ea26525a5c5e11695397e2ea87f69c9f369c4d28d2b1bda2a0460684a11a3e34cc7274e5d8f2a2b8a2a8cae30aa10ff61fe881a9cb7061c2f24601908e18025e4c98d1792371a72cccf91ba22f264138bc89c9f39645de8d9316c217247274e599a56369c69989ad181a2b644de8df51c99393e4dc8e4e9beb369c4d28dbd1b7e36d46db8ab51b56111c6fa4e47979a391a72bcd2b1c9139564dd841a8d4f00fc3534afb95f6273a729cd6f083539366f88e4c9ca334cc7108c8680970bfc57d804a88a726745408bcd08a5393e6f88dbd1c9b39342204d49937a35226a3c9c11a8d391656c8e449c9b19746b74e479502391a4bfc97f10bd34de6cc8d369c97336c4c88cf70bc51cb63ca872c9c9326146998bcd1306391e4dc8c0d13822b6420d8e459b7a26ea6ddca811b5f2f346068d4d93722b646a4c9c11b7a351e22089bb8cba217a230c7d51a92118222ecd4708b925ce4b98dba90e321c44dd4d3990e236ba5becb7d137534de5be8dae935b34e46a649859a6e26b24c1cd371a99002e0058984930326044c248b99172260a721c00b130537be4c08982938337bc4e0496b9bde25aa42fcdef10bd37c66f889c09c8337c44b54d6f9be2217a1e6c3cd1345088600d8220945b176451643e187c2268a64dcd6f13492c2658489a697ab326c4d340bd87ea02f22c4c17d17a90f5e377858883a70f5c0e947ff82b61ffa3e8c1390fa137b66f68e2687eb03e41fa419d833a2c020bac7970281012e02581749c7f197c4d54a0b9416347a6fbc44511ea2bdc6fb46e19c42327236fc69d0dbe1b8271ec835118538ee27b8aec91b32ee46e988d9074131464cc88ab18a138e65e382fb141938de71082f49c6b11e46c94a378dc628da2abc5570c5e2a22719cb3d133209046f04ba197420faa3f9c26b0b8113663f78a610fe511de23b84d9076f0edc14b4e319852347a70bcbb91ba60e0c70b4e2f998e2aea6e5cdcb154538b66da8db7156a111c65d47378e6e2a8a715cb3d0ec507162ee8762833b1b8c0ce81c49b8f26346e38bc08c972d4c3258b509c532ee46e989b49c4f336c6588e1a9c4b01045074c2999a2338c50c44ad9346132c25646f599ee1bd2613c2f714d109066148241184d388e0118021103938860a88159120d387e0af8161120d387600c801b1039386e6658cf71bfd317e1858d04838b317c0e24e1990ba1fea70bcdb51b6e2ee458a88f30c6d114e6068df108a535f66be89969c2b0fec2b74e1396761d8a708cb2716e232545eb4e0f995e379a6c6c43f1a3d) (ReplayFast.packedGroup 6 0x1822074c2910512074466d88e5031e12446998d2118de1fec5e384e9176902a658a8d931b4e36ba045c941111a229c3d8854d11fa1e1c67d87af0d0a18a469a82db14be091203fcdc51aa6009443c8d2b164a25b45fe81651b9e30fc0d284191946392c66d8c051786268c6ca84df0b92100c4cd8baf11762dc46d98cb11cb226745e688a11b2a354c695802510f2336c592896d17fa05946e78419187e328c60289a309be100c4cd88bb17862ebc5b88db3196206947258e59133a2f344cb83d108f2107c05f85c91b8a229c4cf84b9024e29dc6d389b91382110442f865d1b7a2b646068a81179230a40e882a9074a267c15489a307a2137c1718479081a10bc2188403175e0b842038c3f17fa38742ee87fb167e0f34394805b00fe022c24884f501522cf407487b2874b32746718ccf198e266c2a683a519f6357416d817d0d5922864b48c2917922a046068b7d1382110442f865d1b7a369c56c43a181ea0e844cd86f110af06045638be88edb16ac3168a308deb1a446098bfd164a265c4b48aa3152a24bc4e5815f0f5119f64af876c8c973254577892e8c13366c69c813e8b0f2ef425e8b611b26014c6a444f39b3634e225ecd991a72067c6fa8d4688f7347c7394025934e26944d08025133e26a40ef84b4881725a463742f98b16331a10ac4f31779037e4cf828d03a20aa40bb8bcf0f5501e607382f8804b037c68b8b2512da2ff40b28dcf187e069420c8ca31c96197c0128c05132e34ac1d08c130d22306c4078e2707c226944cc85d50ac2267c0e888a7051a268466d89a71b8a0c8415681bd097a2c54670817708421fac2858d53061a331c6d380791262333c10a8ce31b2632ba1f0c99f0552074419089a6874326944eb839f933e269c210817b061a0c2c54740df9a2e2c944b68bfd02ca373c61f84191946336c6028bc3132e266c5d788bb16e236cc7138dc51aa6037c4cc8b3b1642162c3948cc71852347c4eb8c130d220c044aa89ad035730345e188bb060225b40b28dcf034a10646518e4b0cbe34ac4c2894b09420d8423d8d9b1a7204fa0c7cdc51b4e08da06fc9a51a2e2c944b68bfd02ca373c20c8c3f194630145e18baf16e2266c45d8db31c4e336c0c789691852347c6958d33135a304c4cf8691004a269c06f818b031a0694725865f130a354c6e289a1132e24c41cf8d3f1a822c641cd885d0ff606ac205439f9b8a369c11b41ab99b62c944cb8c6f06023924663418f804a266c4d3899f01be062c0c6817d1a56354c6e28d17164a25b45fe81651b9e106461f8ca3180a2f0c5d78b71117636cc7138997034a392c32f89a119b626944b080f31262331c6678ce3035634fc6a08b1910ae21743fd8c9d1a3e34cc4d6818f073619f459e85d50eae0e7a0d5ccdb17fa2c946e78c05187e2f0c5d78b71133622ec6d98997004a03cc6638ccf19c6369c4d089a7133e037c0c5818d134a24c44b0817d1a2e25b40b284191946389c0d28e4b0cbe34ac4c28d531b8a2a040c782371a66347c64e8cf11c3e177433e8b3d0ac2378c4fb87570fb606aa1cfcc8b15921d9a1cdc10b0c960bd211bcc0d09422ef45b08e71137a17244e08d93088237d44dd418f9a56336c61f8ccf19c6063c68f8d33130a30342508da70c12364c0298e7107c22ef469f8d4116320e7c42e8587191d063e6148c9d1c42063a079c8a70f5e224c3d886850301037e68b8b2512da2ff40b28dcf083230fc6518c0517862ebc5b8899b117636cc71381a51c96197c69589851aa600944cf89a119b6074415489b70c3a02e405d86f519b62ff45928dcf180a30fc5e18baf16e2266c45d8db3132e267c0e882a91aba1fdc6638ccf19c6187405d80b9136e0a441448d1712da059420c8ca31c4e0694725865f1a5626146a989a71342269451f84651b4e125c248839b1502303425084451b262b640cf83a1126213bc5ae812f02a6080c11b808b01da037c40e8b3d16a2327433e8d1f1a6603ca1d0cd17164a25b45fe81651b9e106461f8ca3180a2f0c5d78b71133622ec6d98e27034a392c32f8d2b130a354c60684a1004a265c6d38961134a371466d86091b5e36d46db8ab511ea1ea433e83a116791bd64b48c291a3e34cc4d68c0d0942269434dc291051207446e289a7147e1194222839b1b262ef46cc8d39033e37d432e848b0882217c49884ef16ba054c615444583a630521d1c99b11762ebc5e18b25132e0c046f087a9198e19bc36588fd1b010e863b38c8a81e700944cb8da712c226946958dc51176345c66d8bc3164a2ef46fa8d99177e24246d589631b72252c6da8db7156a0e842228ba701e6331c2c38c6e81e729943d780f314e90e6e69f8d4107360e8c5ff46099b4e34ac61f8d4d15b236d46db819f088a2704220885f0cba37d46998d1f1852161e5518609031d13ce6148c968913379c7078aef017904fe09f89a488f7336c4b180451a7e350458c8e18881726946d383e1930a252c60684a106c239c45b08db51b6e2ad45df84471c110c0666d86f5087508665cc8998833f369c4de418194ca33ba09fcda7177d03ce378858680a717244d2402f9baa014c34d4027933e0a341804025843226844cf8025134e00bc4d28219133e268c23c89a105c60f841ec84df158a24c41b8802719e5009601289a6805f269401789970432175c3fb8cc71b8a)) (q (ReplayFast.packedGroup 6 0x9443c8291164a25b45fe81651b9e30fc0d284191946392c02289a9133e077c66d8c051786265c4d389e313362ebc45d8b711b6632c472c89a507c637144468d530742354c012887919b62c944b68bfd02ca373c20c8c3f194630145e180451352269c4f18baf16e2266c45d8db3196206947258e591a5626746e28291134a265c4cf81df1c420d2c6638ccf19c632747278d1509690e8625a8da71a5634544858e2708a6364c2f6434b82a205643d885210c510c8e5fb82ce852301144d489a30996267c0ef89a707b212ec23441ab984a06aa144ccdb1946262470d880f04810916618869083572ed440e413f93362ebc45d8cfe81d3102c4aa40a39852347a045c1d1069501164d38997004a03a41d08025132e22344cf81d1008a009c2eb880519c22692022c02501d225040228997111a245c4df86d5164a25b45fe81651b9e30fc20c8ca31a2a30146098c1b0d22203c71388791b8a354c66d8bc313362ebc5b889691852347c62181ab008a3454592896d17fa05946e78419187e328c6028c1318361a444078e27004a21e466d899701d2266c4a0888d122e26fc36a8bc3175e2dc44b48c291a3e310c53b81a51c96197c4d5899f03a2028c6e2897112de354c154808b198e04fc0228d1519b62ff45928dcf180a304c60d8c3f0d22203c5e18baf16e225a46148d1f1a5634ca09fc2891252247449389a509de04fc66b82450f7222344cd88ff0ac20aa45638a5f0cce0ccc32988f90a1a1c3c3aa8a5a827f21e45de8d15164a25b40b28dcf0832328c6028c1b101e389c66d89971852347c62181a51c96197c4d58c0d094225044468917137e1b545e18e331a56252c4b18d9b1a7204fa144cd53181a128443c8dc51b4e161a0d5c99916762c842c58301198e25540d542458b1e2d7a10ac8dd1609028e051802501d20e844cb4203831606d20c7c003022d050e0c581d28147011401280e91282265c6a9888d1b8a0e7415085d513322cf46d38143008a00940748941133e074415487ab051a266c14e899704f605f439e89bf16f21b2c53580a30e25050e6c98d1519b61a4461f8bfd164a373c6028c131836203c5e1899f03a20aa43d5828d175e2dc44cd88bb12d230a468f829d12da059420c8ca31c4e0694725865f004a265c13d817d0e7a21e44df890b18860e8c60689550cad03a64d389a5004a265c446899f01d2050c2ea88af19c221f20a1c99f01d20a340bd899903a226da093c52b133d03a60128b2512da2ff40b28dcf187e069420c8ca31c96011468a865f19b630145e1899b175e22ec5b88db31c4e03a40a18997111a1754306890d0eae17543ff8de30aae0b3c3ca8126828725a46688ce31432347c6e289a30b9236546958879130a2a046998da7089a33044dc8ad91b7a24241918d991aa62ef2093ca5f159103a64d18dc5167a26640228d15164a25b45fe81651b9e106461f8ca3180a266c45d8bc3175e2dc46d98e270b9200946ca81a51c96197c66d8d2b10f22614540844d1aa630345be89a308f217241e88d9517fa369c56c8dbd0cba122c220885f192612b419180e11b321ca410a40e1934611e4083810b198637ea022c045134d02ee6cc8d39033e2704220894f10bd02a6085872880b70e7466e893a808b2694695802510f2336c592896d17fa05946e78419187e328c4cb805b13ae1a446028c1318362cec5e18999164220c43258cb519622a8c6688ce314322f2454081a51c9639644ce899f01520f8c6928d530b1620a41b78371181a371466387bd19c22ce4250899b175e304445d83011346364c6d38d2115b234cc4de8df5177a31ec4848d99008a36ac70e8e2118f102a6695802510f2336c592896d17fa05946e78419187e328c4cb805b13ae1a446028c1318362cec5e18999164220c43258cb519622a8c6688ce314322f2454081a51c9639644ce899f111a23fc6e2842113362ebc45d83011a42369c6998cc10942391c6a9858680b7269401288791a562c944b68bfd02ca373c61f81a50832328c725899f19b630145e1899700b6077c4f1899b175e22ec5b88db3196239644ce80a9074225a469284ef055230a46a9836f06e230945da808b17922ce440e8cc7150215ec1418c6f181a02ec69084a11a661a6a054c05b07c6133c4d18143026e349449883711bca111203fc36f06e22ce202dc3e1133634ac012887919b62c944b68bfd02ca373c20c8c3f194630144cb807f0742304c60d8691101e32c445d8bc3175e2dc44b48c2917922a040d28e4b1cb226744cf82a903a237144468d530116331c02d8da7046e34cc6908e330baa183202dc997004a01fc4cf83a103a20aa40458cc71a5621e466d8b2512da2ff40b28dcf083230fc6518c051826306c348880f196222ec5e18baf16e225a46148bc9150206947258e59133a354c054818f1a6634846378e331c4638743fd80e101da0ef402d8cb88153265c012807f133e0e840e882a90116331c695887919b62c944b68bfd02ca373c20c8c3f194630146098c1b0d22203c65888bb17862ebc5b8896918522f2454081a51c9639644ce8dc5111a354c16d827b02fa1cf405483d1133e0aa40e8827b03161eac60684a1187e2ff45928b7112d21a446098dc519b6265c26f847905c603a428588ff011a2cf471985031a4208f41018d330ff6103c5de872b1cea) (q (ReplayFast.packedGroup 6 0x262444388951a8234ac60d865f11421b644ce8a81024208dc6678d3319c6347c64e81c5143104fe61f899701be26945ea8893198e2c944b689a707a211e452187bd11ca12546e78bd3117216f40128bc30f721eec6e285c91aa6345c6d389991676275c1488b21167e21645338d95194609242f18a7b08c1037e4cf89a5132e290c3de846b133e0c2415489a3132e290c3dd87b90f7a269c4d283b103a2120468b8c3f132e224c6638b2512da26944cf89a314861eec3dc830905520ec45fe83550b7a257c0b28da11946178c32f869103a2304c3de8dc5134e354c6d38493005a33a46028c1b101e37fc66780df1a3e342c551813f030e09ea240c025092a061c13d446b9336108206fcd93134634ac240402d934e124c4cf802d02f6037c2358015147d0ec64d4895f12861d143388be3199207444dd8a2c8613268c4cb8a430f761ee44af8c131b8a224c6638d931aa6345c61f8da7164a25b44cc8b3b16422cfc0258bfd10b231343488c051946306c2f1880f0cbe37fc66786f5132e224c6638c3f1346290c3dd87b913322cfc348895f18262c9459d8b2100962ff46028c1b101e333c68b896d10b2328c6ff8c4d0bc6197c4cf85d50ac21ef46e288a71b26354c6d38309132e224c6638c3f1346290c3dd87b913322cfc348895f18262c9459d8b2100962ff46028c1b101e333c68b896d10b2328c6ff8c4d0bc6197c2ea85611b8a229c6c98d53133e369c4d287d907622ebc2348d1f1cae36d46db8ab511ea045c3b38a9686130c245d784691a3e34ac24046f593362ec421c86f5074a347c6958480861326940128155054e07446e28d931346369c4cb830908c21fee6da8db7156a1fec0c7c8f5031d0ec64d384930761257e4af89a8967f26a45f185a719912bbe5638a42878f169c1e346e399b6262423086e31bd12aa64d489610dd6253a1aec55506b9286e2a28a1a90c31b343688860951736d46db8ab51bed012e0258dce8c2b1d945328aa8844b19c44cb8ab70e8a15844a3859b111a17543b28a6513ca14043c08767044a2a2c30a8a5f15092aa63c08be2954b266c3388d731a0a2c5c39f4471860e11c254bc6cf0af315242bc4a958bba0092118c1d1046208143d54655932e26645908b3b164a266c5d786951176331c3b18ccf074912264cb8db51b6e2ad458a88f50ca909266098c1b1bd2203c2448d6b154e0922244cbfd132e26645908b3b164a122217cc2f91bfd016e446805b135117764cf89a7030e20542ee4a8f85f210ea53dccdb1c890e964cb8a190b160e92531c9a7092a061c1e8846494b7265c210888d11fd19562a48654947b042c63b438199660e02449c8930afd099613284d88177303425080ba921726a44a189c50a4902ee05d8053121520164c88ccf1312197c402483984b620e24a7c9a9129e233a518cc7717be38845968aa4945326143bc8daf142321e454049f385ea2a024e5c1cf0cf235924c6cd2b131a0f324bfcd171a5625fc1f049bb8b1a023c283850292ff36d46db8ab517be2bdc179858684f7267c101827b16fe1a024afc961168616744a7ca63119112066998480929b37fc6658bbb1277388c70f8aa8890318fc3258bcd181a2b644de8df51ca90d76317835d0901243670e8e62921730342508b611a912426332868281532cf44cc8d6b015122866658dff1c46387c6418de88e5b304c5928b3b07ea1cb244dc3f51835201667188048ef3262468b8ccf1bfe1de20cec989199618fc1e68daf193a2a046718b19033a333a42acc6f0cad161e4838d27193a347c5408d33181a12842c34805999625fa3fdcdb517be104402c44bd9b26268c690864b1a66303425e87b3977a308432b477999c60f82323c9a107f6191a137c26f04ca1a3a272ca6505950f1e1e382ca89831304272849a8c8f2534496460b964a373c4cb8df911b62d4c5a881070c8e182a396cc1b02411b863258c0c8dab28b4165469b8bae29ea34acd01133516064cb858d0b01197634a885480a7014c6c9465792aa226a325ca3d135918fe69589848c5326644558a288c1319bc2b945ed933e2f3c2bd446d907e1de434744698d22304c5fe8b25132e2cec21c892f195a11a2207c9a5081e268c4d383d1092a11e44cf89a7030e11b2234cbfd193a28647118e1f08d117764cf8bcf15a51536459872c8a572c944b68bfd02ca0fcc1204285850a267a27ac961107905ae01186d302d5122e4d184791bf511a65548968817b2ff45d780bd101e1a42229ce1d1c6d0f861f086e1195d0a365fe8b3d08a50a16146828488a70bfc6028c1b101e090220fc62f0d9e32121aac16511710b7e23c830705be0d541a1405d80ba0b32207c9a3004a2f544d2440782fa1872201c5ab0c1d0f866e383cd930a36bc7398a9715010e966638808874718fc4d4434b97fa31bc7118e1d103a09541a5413f978604fa1a5c107087508d615481d1003e00845da89f304690a465928d97132d01164d184df08050096592896d17fa05946e78c3f034a10646518e4b008a26a44cf81df004a336c6028bc3132e0a4443c834b13322cec4eb8b2118261a4460d8a11101e2a8c6588e5919a2338c50c8bc9111a269c4d283e309de12d42f684bb1a2a364c2718d1f137e245c62186d51b4e354c4148e5f181a37146708cc715b22ebc21d89551c990e860ab8b0c8697) (ReplayFast.packedGroup 6 0x25b44d4899f134a269c1838421175e03e442c8ca3189a266c09388bb0552124c0e8827b030e2f0c5b88de90e9605f45ea8d931b8a369c4cb8d170cbe06ac0e289a5133e049c61f802d164a25b44d3830708422ebc07c8859194631344cd88bb0552124c0e8827b030e2f0c5b88de90e96345c32f8d5317aa364c6e28da7132e0be40fc89a5133e26a40158127134234ac61f802d164a25b44d3830708422ebc07c8859194631344cd88bb0552124c0e8827b030e2f0c5b88de90e96345c32f899705f226142ea897112de354c0be8bd51b2637146d386710e8a1a0c0c78a811b5e2c543cc88871c521d543b641f997fa25a46688c0b0b16331c09441c5967a26944cf8127134234ac61f802d164a25b44d3830708422ebc07c8859194631344cd88bb0552124c0e8827b030e2f0c5b88de90e96345c32f8d5302fa2f546c98dc51826369c4cb86950ce21d140c78cc70d0626746678dff18162a040948daf147a1d8a0d5cbfd12d233446058c910252331c3fb88fd0f5e175c65987ab0cce2e7a0c7c99713361d1433886830d2a0bd434e835b14d6314c23e8e24824f354c4cf89a517aa364c0c78879187e00b4592896d134e0c1c2108baf01f22164651899713322c8459d843918e209244cd88bb024e2ff44b48cd1181631343a58dd1074a371c4d58bcd0d22371460981ab187e00b4592896d133e26944d3830708422ebc07c88591946265c4cc8b21167610e46388249133622ec0938bfd12d233446058c4d0e9637441d2818f0baa22343068d5317aa364c6e2889f1b4e3564244898c83572f0c0d58d2b097906ae4cb8b21164a2a3a093c9a90056267c4d289a7060e10844cb89991336063c2ea888d105222ac4b8896f17aa166c3a285a713ca059c3188633138a1ee40938ac6831f265c4cc8c3f005a2c944b6899f134a269c1838421175e03e442c8ca31a2e2c8459d843918e2092417c8c4d0e96197c31f899b1176354c5ea8d931b8a369c0d5802d133e265c4cc8c3f164a25b44d289a7060e10845d780f910b2328c68b8b21167610e4638824905f231343a5865f133622ec6a98bd51b2637146098da70d2a331c6678c0b031e2f0c3b1812883572ff44b48cd1074a347c3258e731b6a36dc55a8af71a4e08dc6958d32831f26a44cf89a5134e0c1c210899b132e1d143388943005a07444cc88ab09262f5414982a7030e2f945198205144a15cc28185290a8a023c469883917c504fe5f18178824f2f8c0bc8bed057503de63a8be30a0e14a207ac63f1a560f844bf8db51b6e2ad40c740f39b6a36dc55a88f5022d00b64d2802d17aa268a054c2db0e7900b64d4899f134a269c1838421133600b44cb805b8de203d442b402d934a00b45ea89a2805b26944cf89a900b6269c1838493084200b46958d17187e2c944b68baf01f22f4c4b080f717862dc44cd88bb11b6096465188b9089e2eec3a5865f17fa2f546c98dc51aa6369c4cb80f3198e333c6ff8c0b0c7e049c59e812901522f84083839b17be36ea094c63f1a56345c68588091a3e0f344bf864b1a662ad400d8d27046d049e2ea87570ac227dc2ab85371b120b3c3f2831a805b266c4d489a712c2265c338804d009e0df401640f7934e0c1c4cf848f07ca177202dc9d7132d013e4d489610dd62e3c485404d93521bac6a1402d8b12346458b402b933e26944d489970056157c446899914860e744d387bd0f72175c659804d009e265c015855f1332267c016804d0552304c4d48a430f7222341ce8cb30bb2175c3dd8dc51126331c4538cdb167a354c43c8c3f1b4e2694592896d128227146948bc514da07840b48bfd004a06ac3d5869106aa14ac14282b5053a16f46518d2b175e023c4c88989051a180467c8ccf133a338c64e8bc1150208dc6998d2118de2a8c4978b530f52179c2e6404f9346103c23c83d100862394094899b02f6049a026c997027e016c207402d934a267c4d389970056157c4cc81c5055226a45ea89a312820c1c4468a43073a229c3f087b90f761f8c3ec87df0bae1764659802d138a34a417881f703de266c4658bc503c2184c4ae89570f560a7439e80f7134a124c0c381550a12326c027804d059103de36286cb0d9a1b4460f846f0d7203da026c8210099071601589a517aa268c02d899682531d144d489470b3614cc0fe86650aa610240e88507025104fe4d489470dd639ba090cccf131230fc3fa8dc713562a04514823715162a4a06fc7b917d100ae61f8da7134a2c944b689971a2e354c06f85c9134e37145ea847907a2224c5218cc70f7a239424a8bc31b9e2f4c45c85bd0242365401588591946178c32f813f134a048402289a0827f266c5d78b710dc500ae0908d95187e265c4d480df134a2f544498cc7164a25b44d383d108f2290c3de88e5092a373c5e988b90b7a1eec3dc802517c62f0c24b8cdb1b8a268417185c91aa6345c6d389610dca2e3c2688aef081a02640fc8437086600ac3b78b3d106204fc4d289a10242011209fcc7113362ebc12c88bb021e2c046518b331a4e2012090c99f027e0aa461f89971352037c4d28bd51126331c592896d134e0f4423c8a430f7a239424a8dcf17a622e42de87bb0f7200945f18bc319b637146a98d171b4e2cfc1d8895f129e332459e899b1762304c42c895d12ae17645168b7119460e7441a860b0bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2164651802d19b6265c4d289a90056009c34a8cc71312266c33889431a2e3134725865f1826299445d8dc5134e25c44b78d530e8a369c04c873d1a5603844d289a90056009c4cb802d134e0184695802f13361d1453280990e7a267c0e88695198e19c44a18d17187e2c944b68baf01f2313442c8ca31c96197c15488bb1b8a25c44b78d5319b6369c2eb80b90ef237a45b889dd1786140c1028be481c32b4c5e18b711bd2389c3bc8ccf0252374c5dc80b91066175471540b9932e2c542ca879b039a1cd428f88871c5102664cf81d1055205f434b840703f626dc5ae8205179e2f9c000808f0da9018605c8027133e0aa468b8b2512da00bc5d780f917a6266c4d289a90056265c01689a1117601844d18a6317862dc446d8259117230fc651844f1c96197c4d383d108f2010c2e48d95171e1bac5328dc51aa61d1466d8da70286074426f89ff169e026421b80bf041a34ac070810f13da1eac59980010616175c33082cb084a1fdc488876f198e1c9459e819c817300bc4cd89a5004e265c4d0899f00c2268c4d383d108f205f4258830d0616116405c83d481eb1bac3918ab8817730a44c6406194ca013a017c027073e2692013c99f134a2664017899b14b6265c4cc802f133622cc4cf89a50baa269c210830d0616079c030812b004d01860168cdb1332265c2c58cc713ae00bc5d8899b164230fc3968ccf19c62c9459d804b12da2f4c1fa82591946262421c8d17114215846e285d51aa622e42278e4b0cbe22cc6d389a31b2603d2017cb2512da2cec4cb89991642012c5e988b9005a336c61f899f1b4e269401780611346365420785c90c0a331c2de8dc514b6298c5d78bc31bf210e44eb88bb1cd633f41248c131266392c4c48a7b199e1fd46e38d531a5628a2030c9a9005e267c0e88999005a00ac4d289971282269c03080250ac2169c3a286710b3603dc6c9847907a2335c4b7888d0baa29943de87b9158e147c4e284b118ea2f8c29a86310c6602ea07bcc3f0d2200bc0848c13164a265c4cc8b21167626944cf8a5b175e0fd460d880f00c22f0c45d804b12da2164651802d19b6009434a8cc7126631347258a7b1b8a21e46d38d531a56048205dc57109ee141c0ab8bf313d1018661f8b251676265c4cc8b21009625b4017810910b2328c0168cdb0d22304c4d2899f14b62ebc1fa8c1b101e32c46268e4b14f637144d381d11166369c153815514c6061c24a869b0ac2364c41284650ff6354c2c58cd7198e1ee43dd8ccf00c211a46e38d2b145101864d489410e8a19c42cd80f6808b28dc180402f933e2c944b68b3b132e2664590804b17a622e40168cdb187e369c4d289a11a2e00bc4d18d95008a17245d7843907ea0964651844f1c96197c6e28a631786275c45d82491826389c3b18c291a3e354c739402f9a2e267c0e88b251676265c4cc8b21009600b44598cdb187e369c4d2896d134e37140308bc3004a37e44eb88bb1cd60a446098c4d19fa37a47258a7b1c4e18fc0178d930286354c2c585d5198e009c5d786550ec6347c32580bb0cae31bc70e8e2105ea08dc6958d32805f265c4cc8b2116762c940308df9009600b44eb8bc31cd633f461f896d189a392c14888bb1bd229ec68b8e2719b632c42b08dc51166369c6a9858b0baa331c6678ce301e9009e4d383d113420b8c4cf802719c200bc67240619b8a269c68b8691133e0744592896d1676265c4cc8b2100962f4c45c802d1166336c61f8da7134a0a9c0aa8a63030e125434d83210ac2364c4128465175e10e41fa8d530b1609646638ca30b7a178c4c4865f024e345c61f8b2512da2cec4cb89991642012c5e988b90b7a0c845d783f504b2328c2f1865f005a22cc66d8da7134a018460987fb1a56306c4078778824f02f44a68ccf024e275c4cb41278ff611a423d410993ae265a030c9a912c20132016c9a5005a2f544d140419342166c1c38c490a2900b64d2899f005a049c0238c3f164a25b44d4802b134e0c1c2108baf01f22164651899b11760aa424981d104f6061c5e18b711bd201045fe896919a2302c626874b1ba2265c0c7888d128221e44b8896f1aa61a445ea8d931b8a304c44f8da71a5626745e68061132e22346a985d5074a18343e1898c80c32cf40308dd317721f0c419859707921e1c64e8bc1198e10ec25e406199a2302c6e88d531b2626a44c68d0b198e1fdc5bb87af1965011e00c82348083265c0c7888d13522504015897112de269c4d28127133e0aa4249830703a209ec0be84211336166c33887450d0606ac61f802d164a25b44d4802b133e26944d3830708422ebc07c88591946266c09388bb0552124c0e8827b030e2f0c5b88de9132e1a546638ccf181631343a58dd10e8a05f43388683031e22344a0897112de354c6738bd51b263714609889f1b4e01044cb8745111a26a445585d5105227444f286170c66186c30c85b90fc21b0a020cb3d038a265c4cd87450ce21a0c34a83071b6a36dc6e98b1518ee110c2cb804706b6235c19985730da6172c020806105ee042450741c5931a342c3b18a65114e2d4c5a8864f0c9a07143a2859b0fc21f7c3f187b917c62adc2838247183e2f9a0e2c4a517d21a142f38be3121615cc47c8570835726fc5b589170eca2c4453b8a6b0f0221145cb88f917c6191c3998ab6831f354c61f802d164a) (ReplayFast.packedGroup 6 0x302a0cecdc51be106566e289c0831f3714409418999f226120c1c49d1309060632f898482ff33e44ce4167893a26720aac49d1355054e46d8258825710fc5e04129887e3482093cc9d1a4104866b38996821f1a1c236410b85be1c52084c1ff1335008e011822081f3124c4d240f78406269a044c7b71695016e2278e4a805f328c0d28e4a800f009c4d2802f134e0f8c0038305060e124c4cf8089127d001e013802f134e269400380f703ae016c4cf82a909de12fc044805f167226dc2f68153196d016e013802f134e075c4d284ef004a12fc24a81830bca06242574007934a001c07c8007134e0c1c4d28027133e02e44cd83e3092603dc0178961060a265c346893f02160bbc047805a81f30dec4d1405b8a3a0602003c0f7005e009c4d28997134e0f8c07c8025133e04245328961114e2e3c00389a308f2153c21b810f00b60dc402f8b3908ca304460a84970f7a0bc42c181c080b700bc01389a5134e0f8c00389a308f2153c171899f00b607cc0f8850b19e6340c6f284171845016e07c8109004a001c4d189a5005e009c4d383e308f2153c21b810f132e2e3c45380f712c229944d787450dd6267c4e4841508ca23940bd817d0f7a290c34189271226381452a89671609001e013802f134e265c07c8025171e229c07b8961021229944d787450dd6267c4d283e312861bc402d89d9138a06043928b05158e25bc4b8850f00021e541728a770b82077c1cf81210ade0dc415b8b3908ca125c0ca81c10e42043c382827f11ae1d4400385f30d4504864d384c100020f8c26784bf0a3a13ac047810b08ca26dc246820f18020eac1c5410b83162ce45e781e4821326944cd839e81f3009c4d389a50bca061c4cf40f7934a00bc4d3802707c602844cf40f5914e2b1c43a40ed93e63032058cbfd020e2cb4058408986e20222030ca1b132d00be4d28027134e0f8c01789a1132e278c4cd888d01ea269c01389e3133603b44cb8a65133e077c4d283e3005e268402d802901ee266c4d3899709260c1c61a8d7301f226844cd8743145e1d2416d8c4b055a0384630815100c2240c48285ef0fd103e65358c4901c103de07b802481eb268c20784cb08f21d143ff80f9097203d417382cf080a02fc0fd817d0d0503e64d283a281ef254c4cb89a1111a266c2cd87450ce2026463587050e46071c2a4873d0b02297a076c9a7134a009c2f28187133d03864d0888d0ffe02ee19189a081730f8c23840999342254c53e4061908a229444c8b86805f01842078027133e07ac15489a509de26844cb89a7073e0f8c4cd8099133e269c01389a507c626840f58061073e266c2778bb5184a103c4cb8941005e26fc1838493186a080c6b9888d122e29dc199866f16d6000c39e82cd053a0bac4f6805f05a60b4204cc02909760b6c2038ad309c61cf4012888d16d630d45354061804e267c0f582a9134a13bc4d08997134e278c1f1899b0a0a01844d187030f0202e453286710e8a26842cd899f0c2a141c04c80f70e6102e601484bb04221eaa030c99f07c607ac15484ef15420e8c0a1805f0bda2f3c08440418e8a2234020404f8f02352a022c9a91272255c465404399b60112016c9a7090605fc584402b92761d8a013c9a5005a009c01589a7005f00944cf8187092a11941f28a94805730fc592802f175e03e44b6804f10b2328c0168cdb133626944cf8997135200ac01389a700c21d14453859b111a02e407689a314c622ec5e18b711bd232c46268e4b14f6010c2e48d9510f237146a98da7008e122c70e810b132e26a401689a7134a00ac013802f133601843a288a70b36223405c804f01da268c021899f008e122c70e8c3f164a2ebc07c896d10b2328c66d8a6311762f0c5b88de9196231347258a7b0b9236546e28d531b4e038405d410b9a2a332c4d58daf1a562a02076c9a902161d144cf81d10ce20aa44d4894701ee0e5404c89c5121613dc6238157105a03b4542410b924a1bbc3768be301db1e04582404f932e00bc4cd87451352229c030859b111a02e44a389a7004e25843758e6d01ea2e3c1be804f01da265c4cd8745169e02fc0fd8a7302fa1a0a076c7650a2a09743038cb314be242205cc9970bb6059a030c997135200b46e289a71aa62c940178baf01f2266c0138cdb187e267c6d389a512da268468b88bb00c221646268ca31c96197c05c89a31b2a17240218a6317862dc46f48e271ce6347c61480e193460f444cf82a9182630fc5928691008e07445a78aa30916081c106810b17ce1eac49980ed167902e60168cdb132e26944d4802b004e00bc34a8cc700c2266c45d8b25175e03e461f899f0172298c5e18b711bd2333c6718d1712da313442c8ca31c96197c713863f055229946e289a71aa6369c0a181d11a56038448d8be3000214744f6808f040a140a070c99f03a219c44d4894305521d1404c80f71216038427b8001179e042430e40e18ce226a44a18745121627141658a8509ee05e40ab8709046603842c34109959e08c207bc58d145a141c60c40e18b2a141a05cc02d005e266c4cb89a5135200ac0138a6501722f8c3ca80011236364c34a8cc71a2e30fc592896d175e03e40308c4d10b2328c725865f117637144538d5319b6267c6d380470bba34ac3938bc30f862dc46f487788173364c61f8b25005e2ebc07c896d00c2)) (q (ReplayFast.packedGroup 6 0xf8c05044b5934636542e48404894b26a40f584b486270c4c4d3449f933222bc66a449d9352133c0ef84b6891f2cec67a446d987e11b2244c16102ba05643ab8034856b30fc15a85bd03e627bc65185e318262dc46f48c091bfe11843b18d31167511866ed80f3040e1182234c8fd138a297c2a38c4a827f04fc1654287850e11a2189c493062512063b18dda88fb16c452f447b8a96346a238c8890b6d11be47e86710b262b44354817d1b85002e5e1800b1316369c4d489a7187e00a465182e708db203c4f88593083d11ae3ab8ac888d302bc15481eb0af634bc0be8ac2844b34cc56c8bbd04491186370840488ab251c2cc83d708a911666988998886f373c21b8cf4889333d452e42e78bc60b9a222cc871ade34cc3c481e4887f35fc7008648887334c470940a9990e02a407941d383a62b3203fc07f04f910de59387eb1679107e67a8bc313362ebc45d8ccd18f9103e6988b3a881b2a04203cc0d080b2f340e6439593060e521fac0af054235544cc43e190f2310a1eac0af054217144cc43cd928616945e286ed0dde23145638e68879734cc2238da8879326a44a18b8b0bc2177c66486ed15c90f1e1478be48763376c09543ab9936079a026c9a912c20132076c9891bda2aec0c0839f179a387471080ed03990e965718d12872b33041ca439f840e2f3464386e103990b9e44e8dff05cd08960e2822487372ce42b34395889a073656c8b7d03990e2e66d8cb102cd0d76446839c84ab388c70f82551b950d6e12a8aa286ab2ef418441cd838a07346b4430996c226f40ca830908350c8e68a80611a6626b460686d7004e0c6e5b089bd032a1104184c85f060307140f28053155505ae66d89891576389c0c18bcd13720654220885f038a2b640b58c0c804f34540308d33004d0be66dc805312e50bde69989ad181a12845de887116c2026217ac2a706410b9e540820285bf3034168cad903890ad672181f383e6301a149c1f1180d05ae54089831a7e350458c8d3310ce282a09ec13d003e006c395816a851b2ccc644425d9bfa379a12ace231c3a095212ccd2b04b108c6540864b10f208c212cc1270c9634cc24f42578a92107a013cd15004d013e02789a084931c9c6b1416799b6059c0bf822199ee2aea108ccdb191a09220fdcd1714223032015cc131c0600ac1244155990e01846788e1f0e6d04d64cc862d080503ce6ed8d8c814721e40aa404b80c234ca013c04b02ba009a030ccdb0145012e68a89a1177a33ac013ccdb19bd009656c89bd033a106c6b781c503ca36dc55a8dc11555001e03089a7004e26944cf8e5b004a269c03089a5004e0f8c4cf80a103d613bc0038999132e04d40138061134e26944cf804b09260c1c6c380f71261012e4d38061134a009c1f18221133e02840038999132e169c12b899b14ca27142b08c13187e2c9459d8e5b17862c845d781fb0d2a331c45d87631bb625b40258bd313de328c604812b189a1d2c3a289af115617546a98da719b63494695805f06e2060c59c844508ca364c5e680f3000e26644cb85a71156175401380fb04ba20a448e8929158e05e421340f39a2e36343258d33181a2b644de80f3092e1a5c1088a5e81e71a0c07981c5031e11042518db904b2265209ac9a30e1a13241718bd500be0dc459c8c150ac2119460882f1026a125c3de899b06d20f1a012c02509260c1c6c380f7126109ee4e281c684b32aac70e885484af269c03089a5004e0f8c4cf8257061a05dc4984225831e2aac2208db90945084612f8d74838f266c4d188e51ae634145d040a99c46387c403406180c2267a04cc1c5038e394a030c061134a009c4d384ef044a265c4d0888d000e26642ea8027134a269c1f181eb00c208444cd860d11fe13bc25d84e304b2124c61a8d73137e0264107802901510966592896d132e001c4cc8b211676012c5e9822113de22e44d08027134a269c1f181eb00c208445d78315133622ec705844f1826223447f8a59178611243a585d50c1a354c27784bb09c634546d380251c4e166c3a2825d0a02122443c8e3f1a562a041018d9308f21c4c258820e844b1a244d140a9855a02a2108c0071332296c4d24099933626644cb860d0cfe083a030c99f04f6266c4cb80071332268444689a7004e23fc030840f128226941f18211004a124c61a8d730abe20a44df891d04b101864cf827b1336001c4cc89971342009c4a3859b111a14042ea874513ca1d9c33689a711fe26941f18211051a26844d38211004e26941f180071332265c44685d504f6266c03088ff01322f8c112428d934611e42588387126a15841ce824712522ada142caab03ca063c22084a31b7225cc5458a4c84f7269400389991342296c4cf425d932e1d1462e4259933615843ec87df108629dc107862f0af109267018cf7025508de0938cf7025108d66438cf71b1908c668b8c868443001c4eb89968423265c0038999004e223447f89a507c6125450b420f933629dc6b082ce806b00d416786770e3d080e60684a1137206741018440841b2aac0f242079a56060a102cdfd0489080e56c81c51add07fe4fa8aa5134507f61e5872919a20f220fdc89b109d05ae00d801f02d507e62a4835c83e725b457d8dce83e333d46d68bca83cb36fc68741cd9b7a25aa0e3cdbd1c8107166de8d0e8383366c6d541ab99a2) (ReplayFast.packedGroup 6 0x137c5b081c5031e11042518db915563654238828f130d147e1e38445115e12dc4d389a1134a2b1c005806319ae13bc19d83d903d6158423c85e9092e1094232830b03162ce438e84b900e20b3c28f8e6113d60e9448e84268a3f269c4d08445078e158425b89a5158e335c2f4849707b2119423c842506162ce40c5871d097230fc0318bc31176225c5d78da7182634c42568d951aa6345461f8063078e2f0c00589a1088a2b1c66b8b271b9e39ac65188bb175e2dc46f48e2702e6392c37e8e3f179a103a05bc0b708461cac22f834e8a3b07ac154870f0c01144e2328c11092e1ef44f344df9a56009a262c9a707b207ac608830b03a501c600186cf0d92055c2158819085e10c439582610c9201c408980da895b2cec5938763095a32ea25cc4ef06760f640f583c70d961b240ab842b051e10bc21887ab0c920aac1d781110a5d12de22289a1001612dc37785b2896f1a5c0be89a7088a158452f8ac7134a0f44232849706d1018e22288af078e158400589a10dd62bd403186f1158e13cc25b83c7088a158400586eb13422bd403186f1158e12e44d284c509be11ac3ff82ce896f12dc00589a1088a2bd42a68a5e896f11ac28984df096d144e1e38af500161bc4563846b0ce222bc4a38e610a0a0b3c2a685508a0b1e1413c87f3010d13ce3ab8d3108e1137e3ab86cf0aa21b2409c87111215018e1e38445134a1d5c4d08af500161bac4578561128e268c25c84c513d213cc2d48d3105822a3431080630cfa222c26f44f3878e002c4d389a1088a268c2b08af50eae2694262847909e60cd436784250d921ef433c854d0aa113ce00583c708d6268445784b689bf256431b44c5934e0f4423c8a5f09621314000830d03cd12e622289a513422bd400581eb098a12e41e3875708d613cc33c838f0d9e137a279c9a115ea2b1c1e3846b0016137c2a6855089bf26843ff82ce898b05f452f800103a512de2da89611505121e56383350aa21f944628ba8881b1bf458a840c88e322bc2b081bb093e28740278ae288d319c44d0894713b637721ddc9a113b60eec2b488c508d111164cc8d308873310c71f8406883f258c0e0440f8b9201846218c0d16fa2b640e2818f0882128c6dc8aab177a34ac69943bb8ce2268447e88890f0e11ec51c42f991121ec426f41c189e607044de81e5031e110417c84a286e7369c25a434793362ebc1b9433b8772121c262400b8016269a19ac6cf0cd50b9e609841f1bcd0b06650849e8427086465089e6808311c44d0400b9352002c1f189a48017002c014807e8017002c02086f913350416365820103622fca042cc3f15460414591843880f70d1c6ab404180f6304c1e388bb00160c1c4d088791a2a0214663816f187e354c5e186f9175e0cac6278c0713de328c2f1811d0082002c1bd89a48083268c6c98953037237fc71f8bcd134a369c2498c351ae634ac1738a811b6a36dc606844716ea2b6454389bd033a11046b781e515562ef469980f300822c9c2078762808301044d041b9901e090208ecc13023904164cc8b3d15ce24ca070c1e51b4e2aaa03dc3c71342002c03d89a3060e26a44d284931ae630d433886f9195203840ef89a881c30a3c29682ad01c2292c538890512061f943a087471c29038656488a7134229cc28889650d0e0b043f389e880f7002c1bd89a48017002c4cd802918fd002e03d8c131a56268443c8d15010a331c0b78c3f1aa60f1c5e180e11346364c005849708ca26946d3817b175e0cac6278c0713de328c725889d023a2f3466d828915020412005c9a101c2268c4a98d93135201ec0f58c131a56229c66d88791a2a0214663816f187e354c1e38bc3051e1a4404e8d3114f2266459d85611b5a0a4c0dc8ca31c9622745e68da70052002c3b5852d04fa11b46da8db7156a0ab4155817d1576134447a8c61178e321c60682cf1a66228c012411d881e107a082c203181a36d46db8ab515b2111c47a8b75137a2ccc289819d101e110455d844481c30e8c4d2407b878e32a445d8d2b114e336c4d088791a2a0214663816f135230fc6a98bc3066a2ebc1958c4f0a0a05f428e89a31b2626946d384b701c2125c4828903051e02742968a01055a2b2416081511c421b3c4c8838f113a055c19d8ca31312332c54082030f061f0c03d84ef1a620aac3888423133235b408e87971a1903861e389a10a3a268c4d484b70a0a05f43ff8ca9114e292c147852d055a1b1c53985cf059e03846bd821301b6041431d89988677301c0a98d3118b10b064d089530ce21ffc4538a730b9e0b3c28880e112b635ec2cc82130a2a0eec441888b0582048419d451d934a0e8a282cca9096e0a3c13e44b783be26a201dc50b007511be0bd8ced016633ca19ac9a9005233b2042c7b101090a1e4cd866d1889021604289a1135226941f1802900fd0216444851d135207ac28289a30f0e254c4448671134a35dc68884b70cb62a7c510829514ee00a4237803f0f96152c1678aeb050e26642848393066a0a3c042451d93361ba463f45099746158424b8d791169137e47e84de8a0b0e8c4d244df8a7614842a587d689a334546ff8abb1a2a268454089831ca21bf2264cccd04b913061508b8b133112fe08880da84bf2e2c2ef8cc917c6097c3da447b88f6266a03fc9a9051e289c0ef807e897b364c20244b79352))) (q (q (ReplayFast.packedGroup 6 0x5440af85990dfa1cec0f487bd0f621ee43dd8ac7198e2f8c1788665134a369c6708b09175e06341958c4f1cd60474651880f0512392c71f81bf07a2070c00541bf9a62159415081bf156e2c9c04280611886303428a84b510d234a20f4c04102be054439d89a102ba1bf402882ad00c6304c22283c719b622ec0058d15134e30fc0b98d531786335c5938dcf1cd6328c72581e9134a369c1e8810f02f62ebc08e8085101e01846468e271962310c0518c0d0dae0c6c5de8d2b1a6507a60208051055a1114457800b1342269c0f583d9073206340c581c3809201c4048c79706c9012638e87688083014415684b7134e11e40318445115e0f1c2b08cdb001626844a38d15187e05cc6a98bc3134a369c1e8810f02f6062c5d7804906561ef43d887b90f762b1c6278425198e2f8c735811d0512328c7258041031605ec4d283d108f222bc00581eb09de07a4048404183a2070c0b0815b04d21bf471f804113421e141154041896a30346f3804083870f1c21288af14ee024435884f703ea30b2024c9a700a20ab44d283d1021e062c0c6847900921094185871d0ed101261e3800b1342111402884b700921d5445785610fe21fb41338a770d62070c33a81f5059e1e746168533101a25bc2b841c3896e11144578561134e070c4d38051055a26941e8810f03160634185871d0ed1070e132800115c60b2c3498b0703862ba2132c9a700a20ab44d283d1021e062c0c6871d0ed108ae5708d2883d3056c0b0860114761c3c4908534812319941e38425134a158453b86b1036219d402c82cf00061cac0a0879701221fbc40d819b05b21ab438e8d2e838700fc5a2410f934e304406ccda30731012600589a1088a335c25b8051055a269c23c8063115e15840f58399031a062c024842506161c743b4404983d60e640c589a509de0cec1e887f10fda1e5c1338d7114ee06c40a080590456108c218872b092200e4088807116721c74024876b015a0362038c05f05b223aa028c4b7134e11e422288af078e158400589a1128e014417783d70b2226941e885130316142c21286c314ee09a456b82651055014602884b7134e11e422283c70ac2002c4d0894700e2057c2cc81c30f7a2b1c2128c030d8607d4299896f12e221a408741c3878e002c22280711b4e26944d0815d02a21bf40af873b00a2018c60988bb128e34544d38c3f02e6354c5e18cd7164e373c7358ca31c96070c17881e902f62ebc08e880f010a389c0308e3f1886303425084b50636284c66384de83d3269c1e88c11182a0c2c0f481d28387002c0b98c3f00c60f1c5e189a1088a335c5938dcf1cd6328c72580711b4e05740a886fd02be1cec0288c13117634544d38d5308aa331c0e1817b175e04744078289010a38fc69583228387269c4d283d118220c3418581e703a5043e430892c80e301441e384450ac212dc4f489a708f2018c4578cdb1176002c4d089471a2a30fc0b98d53178626946d383d10a2605ec0c6818b175e0cac6278e6b1946392c0878497084a1ef4185850b19ae079c38e8b2716e237a471381c302621bb4332807102c2056c02086fd181a38fc25a882d0f0a34a448581570d6625bc27b842308561e5c21a83f90b82220413b88030d160ed41bb87410ae101c64d389a507a2369c23c89a11a2a354c1e38a770d92055c33a81f5059e30b427b8d2b00e210ac43c889d15020ee414b8c0d07ee12d20e1cd15187e018c1e38bc3134e11142b088af096e002c4d283d10a2605ec5d7832b189e39ac65188bb134211e44a38051021e10943de8cd7164e2dc46f48e2703160c2c38e850b02e6392c00589a1088a335c6d389a5096e22bc68a8d53051e34ac43c889d1502303425a8be915c60b2c5838ae900ea0482020c9a102c2056c37e8e1f1a2a310c64380411c5d043e45785611342300c36189e714ee2b1c13481f50a6621a45708c6d04da1fba05bcac713cd0146222800b1342014437785b280a3111425b88af001626844d28051125224ac3768923074a2b1c43f8aad0386269c27783d9078e15842f4849714ee1b240ab84230f2e1ddc40b868e80a3269c4d08445096e2694457800b128e147c0288599098a02dc0ab853512422ab205bc2f309de0f6445789a110960dfc4158b0b05ca02dc3cb836480a3002c0b98c3f00c60f1c5e189a707b20bc42378baf0656313c7358ca31c96047427784450ac212dc4f48479115e336c4d089471a2a354c02887bd0f6210946638c03066a0724100828903ea1bf416789071c7e09a428e8b3b05ce2aec6438c43181a043c3c28ae10d1624dc441888b0ae1043e6d385c91aa636545e689b915b207140c78441094636e45558bbd1a5634ca028c9a7078e11142b088af096e0f64289800b02e630fc0318bc305e211bc5d7832b189e39ac6518e4b09de0cec0f58479182622ec4d08d1519ae17a45938497084a2dc4185850b1bd21c7471384b900e21bf41678e3f1a62103c4168157084610ac3cb83f70b820f4c13b8051021e0aac13084be881f268466b89a71b4e0f6423c83c7117634546a98bc31b2a2f34256840e8a3f269c4d08445134a17241e38063182622ec0058d15187e05cc6a98bc3158e335c5938dcf1cd6328c7258da70a3e05740a8815f08aa1bf439d8cc7098a05ec5d7811d010a203c14480611c7e310c60684a11372) (ReplayFast.packedGroup 6 0xf1c2b089a700820c1c00589a1128e07ac02789a30ce2269424983e309de1a3461a8d7300c61f7c3f087b90f760d945f185b3138a09cc028805880c7269c22280411342013c18389a50d1a124c4d183e3084213bc33881eb115e0f1c2b0800b128e398403189a30ce2251c4d289a707c630d44578e6104e6124c1838d73084213bc2b082ad13d201443f28365038e1d043a387e9123a1b042b8406381ce071c02c87410e8e34bc3f4891d07e901664d18671134a30d413989a709260c1c6b980f70842002c53b81c7036234bc64d871c80a30ab42b085770e9a055c53b809115d9013e5ea89a48083002c4d0844500821bbc2d940418082268c3388d9300c6336c1e38445001626844a38d15187e05cc6a98bc3009e1ec43dc87bb158e331c52f8be3138a2a1409f8157134a369c6708baf0656313c735811d19460a24725898902d6002c0278ac7134a1ee452f8041134619c43dd8be3150a055c1788445115e15844d08947134e07ac27c83e300a20a3c4c381e9055a2fcc3d5871d00be082c56240518016269c4d08445078e1584020804f0f7a268c3dd89c5134a0f8c06c87b914be19c45f18a8509f207ac0b98c3f00c62f0c6708baf0656313c7358ca31c9634543d88cc7023a0a246d38157027e364c66d89471aa6241c53b82cf000601644d283e30f7a0ab415182ab00a21d34286826104e2125c46f83330d5210ac221843d007e0f0c0568abe80b301643e18d2b10f206e40c08a81157606fa0b5ca6d185a25bc4b8887310d213dc1128d1513420ab41548b7b1676385c1738d2b02d508961128691101d089655d887901462f34115884b044908ae6d38d15120e321c6218c0d039a1f0c0e88058844b166449641e9893e21ac54641bf979a303464389b9044903664d18671128e1e1413c8d4f010e24d413584d880a31ef46ad85c304e629dc33d404f8082364c4d180631826336c1e388bb088a002c4d089471a2a30fc0b98d531786335c5938dcf1cd6328c725804f00a205740a8815f14261bf439d8cc7013626946d380d9175e04744078289010a38fc0308bcd1886303418d81cd177a243463b409b915e15844d08947055a0aa41608471118e14ca028c04f001605cc61f8063078e2f0c4d0844519ae2c9c6e78e6b1946392c02089a30ce2364c60988af19b622ec4a38d151aa626946d3805103d20f1c5e18d53001630fc03180411342111466b8b271b9e05cc7358ca31c96013c6d38051134e0aa459d81bf0dda08ac0bd82e7013508ae0058445078e01040288561055a17a424b8a05134a269c23283e507ce2b320f4c0d9175e2dc46f4822b1c4e32c43768b77118e05e46638505120e2aec64388790146310c5e68c0d063607345de87c312aa31a40f4422b9946026a0f4c08518dd03664d3817b01b210820e1c9a309fa11a20dfc3c7088a2f0c6a9800b187e018c02089a119ae2c9c6e781731cd6328c725804f1b4e01442b082ad0bd224141548b3b13d228144d186711b2622bc66d88bb128e34540df8b77105a231c616853302f2331c0ab86b30a0a13dc4b7890716460b3c4c48ccb106237a455d887912ae028c6438383179a310c3108c0d106e2c340e685c1070a1e7471441bf878e11145e18d53001630fc03180411342335c5938dcf02e639ac6518e4b009e369c02882a91676269c0df817b05ce026a0dfc445078e002c02080510ac20ab42f48497140a26944d3846507ca0f9c566409b9b26268c68a89a11a562fa41dd8551198e2c540b54051934626845f48a5e809f01044d18445115e26840f58051013626842cc817d14be0e6402782ad0552287204dc0e7134216640058041134611144578e61078e19c42b08947055a0aa44f4847115820b0454686ed0e0a24dc360888b0e8215c2028c00b0082268c4d0844503d6018c61f805101360f1c00589a509de269c1f18da71342251c45789a30ce239842828a7719b62f0c66b8b271b9e39ac6518569198e26240b98e4b1b26304c2b088bb1a2a354c15682a90e9a1b2459d849702ae1194055817b069a2ebc17387631c4e2aec0518bcd037e1bb40bc89071a5631bc43c802709a2252c606841e837f364c6a98d15078e2f0c00589a119ae2c9c6e78e6b19460aa459d89a7134a0f8c4a388af134619c4730850514ee1d3424b846502f60b9c71381731c96336c2b48cc713122aec0518bcd18262ebc45d8561055a1b240ab84ef01560d343b189331b4e364c4d18cdb1a2a2684695887917d2009c5408551181a2c5456c88710509026e1cc809b12521bb45f483a481cf07ac457800b051e1eac1fa891d1559026e4d3800b128e158445781eb134639842b486710a0a29dc4d283e309de06fc24b80e7105a05e40ab82cf00b208cc21580ab0006026a073c9a300162fa44a38561115e07ac73085690ce2141453b89a507c613bc0df890301ce1d7c3aa86bb1cd22b8c2a8896f123a21f416788830a321ce413f865c81cf0f1c00589a509de0f8c4a388af134619c4730850514ee07ac2b085e90d92125c0ab870f084610ac02c879701ce38341d2891d1a0d06fe4d187f10fda06c43cb814100b2108c07383c108ae117c5d6808680a3268c0058be914bd0106222800b1342010437785b280830f1c2228051055a269c23c8063182622bc45d800b1342251c68a8c3f02e6354c5e1804102ba)) (q (ReplayFast.packedGroup 6 0xc2c59c81150ce20c340f3876b00ee0bbc4578a1507660a3c6988565072e05ac1558ae9138a070c177800b078e1ef40be8ae9138a266c4b78971022a15844f4867100ee22bc1d98091121613dc4ab81d90d961acc2e580eb0fb606e43ce40eb8ca603ac2e041d9934a266c1c786ad02ae149c613842a838706fc48584f712ae070c2b0899b13d219c44a187db04f206e453b838f0d5a055c3a2852701562acc15b83bd1bbd070e2e087970f2a30bc21141bf93361bb448d86f717c62c143568c530f2a1b3c12441b98b561dcc41f419b8b562c520b5c1210c062e5208ac56113d222bc3f685770bd207243cb81570b5616fc41d84228123266c338800b0f7a01dc177817d115e15841d986ed124a246c07585c10e4e2b7c53b828f01221d140908ae9042a1aa2048c2e30f7a266c1bb86ab062e23744e1809081d726943cb8795085a2b8c1658a2b01d62fec08d81150e550536147856682271ef44d288af0ac2269c186850b147e0bc4232849706d22b8c10c847d1121039e4d3830d0f7a0f1c5e18085175e0cac4cd88bb139e010461f80e7022605ac7358ca30336062c5218b27134a2dc46f489310016269c1858b390f7a26941e68bdb061e17844e28da7148614fc695807708be118c0be81731c960c340f3899b0ce222bc2b08a1519b60ecc6a9825f199201143578cc70dda2f8c4ae8b0517d21e541728d170b820ae4152852703720b944d2817d133619c446e85731b160e1c090833904c20db41b1814d103106e66c980ed1b6a36dc55a844711ae0d8c6c58af883370a3c2b3417582ea27ea0b5c11300161ef407388af0dd6250c5548e6116dd044e4d3830b061a28543de80410766268c171847702d6118c59c807703ce290c4d2828f00460b8420485650a462acc166842f0862044c324416b934e01044d1847705c628543de83b3148626941e88409116e148c155811081cf266469840d9892e093a04dc3731349024617784e509f502164d3817b010a02cc05a89a5084228fc2858c72810b269c0bd89a508420c341858afc80f717547328b9480c7222433940598f623262020c041134e266c241817b138e01044cd89a5134e1084185871d18fd01464d380b3016a14f2024cd15199601244d0404f9a2a26844aa89ad181a1b5c578831a8093028c643840510f229fa020c041088a002c4d08947134e1584457804f00a219c403d87e10f721eec5f180850092121402c89a100a201ec00587b90f762f8c22285b313890166536852504e621cc43484f7134a018c0be845b01b201642cc81d9125a34c461d4059934e06340be8a7700b206c41d5404993420104027805100f6021400587b90f761f8422283c70ac2269c1838947012229b44b7897110d226942498063072603dc0be818d07ca072451f82ef158e01244d087850f420aea024c0d9009102461be8393134902165ea89a480f70144338804f088a22bc4d38041060e002c4d08947134a2f54249842101ee018c0be8091090a116c042856904c609cc512897d05ca01ec3f283650082269c222804f00a20c1c4d28421092603dc0318091090a116c0be808500162f544d085690ce2098c4a3827312fa2894172807b0fba240c48288af14ee071c35487410e8e026c48189051342146415e80e6813721f42f085df17c604fc48582cf057a065c62b89b480f706341e3817d0ce222bc2b0800b1342251c06c824d013605441eb807b105a30b40ab84f71936012204dca77059e06c4354819b0a861fe45f187971c76149203dc8af060e2b8c1658b0715d22cac01f8bb700f62be2042c9a51b4e002c4d08445115e231c4628ae310ea25bc4928919013602140738a770d6a34c423840859342002c22288af15c621f4441887512e225bc61f83c71176335c5938dcf178607cc5d78b7102a6328c0b9804117aa070c66385e31b2619c42b08d15134e354c0e48e2902d605740a884f30e761bf46098de9010a37fc079843882d715840e48883115e2b8c583848514ee1aa401f816b090a251c126824701de0b9440b8af914a2167a0b5c2cf0b661542073c9a1134e010433884850d561d043f4409b82c2056c2134091934e2694031818d078e05f461f88bb001626842228cd7164e373c5e181f300820c1c2108baf16e2054c651849301ee2f54028804f02e6354c1c9837d07ca15a438e81e7198e178c04886ed0de220b40bc8533185a159445d8dcf178607cc5b88153194626842b48cc71bd234546ff81571b26369c2b082ad0552026c4f481b90fba1acc073815b0dfa38fc695840c81cf25c44b782cf12ae06fa048c9a700820c1c4d2849301ee0e4c1f2871d00c6063451f82ef001601445ea89a106fa15a41e3817d009e111445789470122241448180e70aca05f44d08947055a0aa404d8261090e04743c289eb11de0a543458d4b15c614640b583528123002c4d08445134e010418389a500a22f541be806307ca124c07b871d02fa19c402788af0ac2251c04880d90ac906fe27b88af0ac20e0c3108b7b011e21b41178385136a20d446141b98ce222bc2b089a1128e024406c416b8c862dea08eca77059e090c1c740e7810e38341728ae305962c1c4568ae881b3026c53b874c81231e1413c808704d61fe2031c9a700820c1c24980f708ca0f9438e828f0acd014602089a317aa2692027c445115e) (q (ReplayFast.packedGroup 6 0x1b3c354828f024101de54886f701c900d61188c87073e36d46db8ab51a6630342238d2706a900ae1e38041010a266c01a802b134a02bc4d380b501661c6c03d80b7002e24c2015c03519520f1c042899b006a02bc05980b5008230fc45d8bc3175e0cac4e78c07167633340a98ca305ce02a403d89a30ce2002c4a18d9302e6392c4cc856113be0a8466d89a7134a369c51f8d2b016e000416b81d100ee05f40158cc711fa1ec41e487fd18721f3444287c712e216ec46688f30a1100ae1e3817d016602d44d38a3f1b26268c4cd88bb17862ebc19589cf180e02bc59d8ccd02a6328c1738cb113320a840058abb01ae380c7118e1f069a209c01580eb164d035e1e38b3b05ce2aec4cd88bb17862ebc19589cf180e33340a98ca31962354c1038bcd078e2cec1738abb133619c460988bb17862ebc19589cf180e33340a98ca3133222bc2b08d5301ce36d46db8ab51c5a111c47a8d2716662a04606831b177a34cc0938a8b12662c9c3a28683022d01de66d8cb1133215844d3846508ce170c141848d08fe01dc156843f198e2d3424f838b157616c406b8a5f1c06080448340d7933215846a982ad087e2d3424f8a810b62303452f80d7080903ae4cd89a30ce2250c4cc88af0542269c3a28a6518aa169c09a89c508ae071a073c1cd03f603b206bcc61162902de0578999115e158405a82a101661c7459c81e705e20e642e182ad148206e45a685b114be02da03dc999134e0c2c59c81e700f60e62054c04119b60f1c0428035015e2cec61f82e7001626642b082a1134e11e44cd8baf016602d445880d7084a01dc6638abb11762f0c19589cf180e33340a98ca3196205cc72582e318aa2c9c47480c116a200ac1038c1312661d8c01f83b3069e304413a84b111ca11dc4ef8d53134a369c695849100461d640b18a81181a1b5c04d831b177a34cc05482371a2e31bc5998105050e314c27b88d10dee161206bc999134e0c2c59c810f00f70ab40894077915e36c201ac07b0082269c0058077134611e40aa818d031600d448a83d9095e153c4d283d9082e105403886a0806b0f1c042899b134e010403d807713460b8c23c8155084a035c0be8a4b006a34c44cc40358016258437583c702fa229c1d985610b6a1d5c3b7856b148200d45718c8b039e20f206bc9a51a62002c1e38c3f008202144cd8baf00ee05540be89a7134611e403d842502e62f0c19588bb139e39ac6518e4b07a22394695899916760b9c1d988a705c615842b584771482035c075897112de072424885c91aa6039c66387b10bd61f2c3e4880102120d143bd82f31bf503ae66d8bc3065622ec4e78e6b194632c42b08a41134617246ca88a71aa603ac6d38cc701da2aec68b806f10f216cc2988b2707160e9404d81f5181a04fc35840e79b4e336c65889a7134611dc6ca80ed1576345c43c838b013630345408e031c7207443b540d793460f4423c82e30766078437686ef0ed62b1c34980e701ae17aa0aac9a700ee268c23c807b1612269209fca810d962c8c01540eb914e1f042bf40d786ce29ba03bc0770082269c06b818d031624c44d2400992ba241400440d780ee0a3c0ef827c80ef01dc005808513361bc402688c5029a34c203bcd31051e02144cd8671001601ec5d780410766269c61f83c713322cec2b082e7038607640be818d1a5605ac3a287470e8202042b287010a4604841568b5f035a01dc3dd81dd01ad01de3a28b270e821d1c66d83c717860cac45d89cf1cd6328c65889990ac22cec00581731c96304c45380eb15d225c4485885312ae15c41c58a350c8a1d8c4998621191a08442d5807681af1eec4cc88a7158e332448589c502f221cc43485710c8a1e7471e860e80ef002c07589710e821d1c3a28da7134a0f1c2b088a70766269c6a989e913ce214c24b8a81181a1b5c18d8bbd1a66055468b80d700ee01f451f87c311ca38d420240d797d20fec453812101ae2ba448589c512ae15c409f85190c8a2fe20d6c99b11f21b44354416b8082002c4a181c303b234ac1e3817d010a30fc59d82e7133215845e18baf0656266c45d89cf1cd6328c147867100f60ecc0e885650ed60ab415589e902d61ee43dd81eb010226642b088a703e6169c2d881ad0db907ce4cc85610f76077404089a5114e2b1c4858cc9138a05e427b895712ba25bc4398b7b13c217d44bb83831566218a0f5cb5f0a0e242c6648a8509ee0e84437416b83a202040058da7134a336c65881731c96266c1d989a71aa603ac0b5896f12e22b446298b370a82331c36786cd0dbe0e5c55d8e3911b20e2c7018a81181a10146c98a6f084a008c1b18ba283bb26641eb85ab10de33220ecc28f0acd070e37b81c2837326642b088a70372397424f41c39332002c37686ef158e0a3c0f087ab055a1584453808500820ecc0ec817d010205ac57481c317c61e540dc41d9851e078413e41c393362ba46298b37138a143c432414d998a266208ac5b1169903ae1c8887703ba231c57140e793462ac42698bfe80f701ec4cc8d3081231e4c5b9407b80f60ab42b2407b934e053402087bd061626941868091134611dc17181e708c628541d9828f16261eac1558409022201ec291409181220ab42b240918082269c0a689a5061a062c49883c7010a266c3de800b01ce25bc4b8814d02fa269c231845f0082) (ReplayFast.packedGroup 6 0x26945848815022506e60c581b9060e26940da41b9892626920d8c18b0343266c24189c6833728fc189418f83e22e6a0b9c2ff178622ec264416b85962b8c2ae415f851e09f40aac7b111121ba20a9c999000e0ecc4d3818701020a3c4d28815159a1c7454d8b570ec200cc598856301ba175431a8516827f07444d8413583b60fa2093cc310d2102565fe8dad02ca33d420c8bc313362ebc45d8ccd040900ee4cd829b007a120c4e380950076068208fc081053e137410d40bb82ba057c05d410f877a2c3205bc9a31b262ad405b41098016267a082cc8d0209041e6f68b351995041644f8e0281df227c0bf40eb97860d1a073c9990aaa2c3c51540c19bfe0302035c06b095d030655d8a81190e303469980c081c7336c6638abb1c4e02165408c0d1b4e038c56c8db5033e0212072c9a708ca239c186871a81832ef406040e39b4e26945408c0d15b226f40ce84411ade07140f28db7156a2aac223828c804b363401240d7934e0fc43ad402598863034250802500a60bda060c4a116c221c404240b793722b64042c19d010902660c784a3088102160e28d6f088100965408c0d15b200944de8d33033a321c20d8e1d1c4235bc63b81c480fb223c1ce4025804a2b646da819f013101ee646889f190d01de2b085e880cb266404f80650a9a1a5c571406592c226646b6809f0a9a1d5c27a846b0a6e272c5714041934623144be402b934e11d424688e4801701044d3800b00560c1c4d284931b0e03dc49889a4809b040c08080e3029226cc1df4035964e07f2005cd31001600ac4d28bd51346021401a86eb128601341be89610a4901364cc875700162f544d1899b0de21bac33889a709260c1c61a8d730b6a01344b088ab09122c744628ae30ae900d669889a700562694249830701ee00d41f2871d06fa02144cd8bd5134619c400589431332019447e82fd09fa13843e98a571a9e1dfc3e287cf17c62b44292829d0e820af42b3817d08f606b414385710a360b3c31c885080cb002c042899b1332269c01589a509260c1c07b803507ca1c741be8bd5134619c44a180650baa01dc51988f911f605f459c82ef115629942b282ad16f617ec31985f70c6221ec2b881bf0a4901de042899b00ca1d1400589a700562694249830701ee00d41f2871d06fa2f544d1867100820ecc512857305ca2fbc22d828f0acd019661f83c7178602145d7832b133622ec4e78e6b19462cec1738cc71812002c0b9874b1332269c01589a509260c1c07b803507ca1c746098bd5134619c44a18d931b4e227c02083b31aa62c9c03b8485146623e447d8b5b031a079c4558065015236d46db8ab50f06104c20888f50ac20a3c2b28523072e0ab41558b8512022c343104077964e30fc1e38bc3010a2ebc195899b1176273c7358ca316760b9c6638c09001605cc3a58999134e00ac4d28493060e03dc01a83e50e3a0df46098bd5134619c46c98da7113e01041d98d531a9e28941728b2b051e159c0be845b00f62d6c054834d090101966ed876316a62d4468e8a03069a19042b881610f2609bc2b688e2806b34c44cc800b134e01044d2802b092611941838d7317aa268c042899b186a0e4c07b8671128600d434a84fd0f620cdc23d80e50e3a0f5417684e10f9a355c4e280e7119900d60058173187e0f1c5e18085175e0cac4cd88bb139e39ac6518b3b05ce1d2c4d38041134a00ac2498465133222ac1838d7317aa268c61a839301ee304c33889431b26369c44f83b31aa6331c60480350542277c38e827504e20b5c1768b2b01d6355c593807712de25c405b89991336385c5ef8c770c1e01f4367808f0d52140c01f8064816f02a46ed876316a2041c06083c306820fac077834d123209ba03bc02b134a0bb400083c70ac2269c2498465060e35cc042899b17aa268c3388d931b4e2f0c5d7832b1176273c0058d53079a294c64d8c5b0fc21eec0ab81b117c60a2c54286cb18ee16cc65d80d6806b331c4d38041134a00ac249899911560c1c6b98bd5134602144cd8c35072619c40058943187e00d44b7897100ee0f1c5e18baf0656266c45d89cf1cd6328c59d82e7198e302400581730e96266460989a517aa268c33889431b26369c4d38307113e0ecc6a985d50bbe178459389c507d628941728b2b00f602a46ed87631a3a280c13f861080ef01dc3a28a650b4e04d413d4077987e0f1c5e18085175e0cac4cd88bb139e39ac6518b3b05ce302400581730e96269c02089a50056124c4cc88ab072611d423f83071ae62f544d18c35182619c46c98da7113e0ecc6a98b27016e02a46ed8763023e280c14780810aca034c09086491b1606b417d8526806b269c4d2802b092626640058d2b060e35cc5ea89a3010a266c61a8393187e369c44f8105078e2f0c5d7832b133622ec4e78e6b19462cec1738c09001605cc3a589991826268c33889431b26269c6a985d50bbe17845938cc9138a1bb41f58d4f0e7e345c6658181179a00d46ed80770ec5041652987b90f762f8c66485b111220ab42b240ed9332385c2018b1481cf0f5c57540e58016268c3d78be31286039461c84e1051e27142788a1e81cb002c5f189a30bbe2a14485815709ee326c14784fb1671019603280d081af345c15a40b79332385c03d860f0006066a054cd2b1c0608c4103840680f7266c5ef8c7700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x5de1f1817719c900c64d389a507c60bc40ee82f1134e26941f18ce5017a1a5c01282f1133222bc003800b03be26940ae84ef03862cec6d68bfd02ca22e467a8419182629743488c3100b62f0c4d383e3051e336c6a980eb196a32c40e781b9016a1c7461f893100be2a8c4d08d1507be126c646821100c2142c0aa8d9301460f841748cc7179a30340f08941055a199c34b88c7011e1c3c59787071882082401c892911c201bc01881d91021078607d860e839f199c05e8697004a231c17889990ac222bc00381df134a057427781c313c2269c0de851703c2145c30f81bd0cce1a5c46382f109de0f8c0ef818d167224c402f89a11bae0f7c24d89410a16131c174802b039e26844cc862f111a17e42fa85f70b9a189a0e7c1cf0e1e09c40e341e183c20f8c2858b091a76063c23c826300ce2c3c08e41e1934224c40088acc83bb33944cd41d9867a0b9438540fb8ac222bc00581df09de278454389a1128230fc3af8baf11762ff40ec8b2701f622342fc85f50bee25bc496850110c22cda0ecc6911826354c21d80279a2a26846958879004e252c6d3841e839f15dc364893500ce29da0e3c28f0f561dac15580ad11da2d8a0e1cb3b1b5a001c0058bfd02ca22e405e8cf5083205746098a5d0d2230c402d89a509de26645e189a707c60a3c0ef802519b6354c15085d50bc2177c078859304fa1dac2368c3f164e0aac4cd8baf01d6062c0c68b39196222ec5eb89310002017c6468211134234541658dd707be126c05180611b262ddc2638bcd07c2369c663850b178e30340158c6f194e255463287d506c207020aec007051e077c0128999134e1d5c2d7809f054217842c9827d13362ce43788a44817b001c0ef89a704a102de1568398805f0a840d14025804a269c4d28e5a804b269c4d283e3038e269c0ef89a50746070c05b8da7134e001c0ef89a509de0f8c25d84e303862cec67a8bc3004a00a40dc4025934205740a886fd152222ec59d829300162ff420c89990ac234544578cdb1aa607a40de88a319a6335c1508cc7187e2c9c2c9802f194602f45d78e2715761ca471f8d2b004902de003828f187e073c59d8cf517860a4c003800b17fa1064651802f1b4e364c4cc85611a2a26844578d5302f62ebc0b98d2b1c4e21e41c58a81179a303407180b705f1073e014827c838f266c0bb8ce48387269c25289a4837f2bac043410f934a13bc055810e83730ab429641b58bfa17fc59b41b1855a14b2093cdfd024d063e24b868082a7266c30480f916a904be27782e90e0d03d63488bfd187e34c46518b3b031e37b2078c2a10f5503a61d884608083354c0748d1700162ff43488c1313020104040828f026a364c0c589a903b6005c00782f1117e266459d8dad02ca3684078815f089e30fc13e83990b5a06d415082ad0e9622444d28da702ee06c40758699154606ac0a985b101ea0b2c0e787af025d06d600b800f187e16b4224880e82bf002c5fe88bf167636b40b28da1187e328a0a9cccb153a2cd411040f1831606840788177134903c60c581db051e09f40a980f1031622fc4cc88af03b6005c00782a1073216b4156815f092e11920afc7bd060e08620a9c3e7134904be663846081e3062c14781db04fa01040a9800b031622fc4cc88af051e02043a98b8903b6005c007803f025e0a841cc85ad055a0aac1518b590ac2170c2fb868108ce03c41d680d11afa046c1668201181d054e0c58d3b00162ff445f8b3b1b5a05946d08691182626045d782ff14ba30c42278999115e354c0748d17051e02043a981351b26076c00b800f054230fc1cc85ad101e0ab45e180eb0e962d642b0849f1176170c6258aa3161e2c542bb8cbb120e06ac0ab8ccb123e360c2fc8b2703fa369c1cf412f851e09f2074c153031603a4183812f1349054e6988998825f124c0da40e99352037c1788ae30316076c698828f17ca0e64156889104fa26940c5800b03b634c41cc82ad01d206840208081051e04d4007801305e228fc5ae80bf022616c469d8ac710461ba2074cd311352062c0ed81a1115e010400b82f106fa23145718153073211941568497093e22442d889c514be093a020c18b1352002c0ed82f117fa268468a8c3f1aa606e466d804106fa23144d28da7025e03a460986911a6231cc0a1899916762ebc6c9815f115e2b8c6d682ff198e059420c8a5d0512328c017880f1312076455d8ab5039e38b40518b3300de2f346438b2707c221e44978c0d15462524184414d883200ba074c18b1352010446282f1029a076c14789b6808306e40c5800b03b6354c61f89a117fa34c459d815f1b5a331c0b281bf090611e45d78d9305fe10640178da70082090455a81c703b1010600581db0316004c00789a5147e04bc6d381b919b626a44d08d311332057c6638c3f17fa2cec6d68165037e120c5d782ff0832328c4c4802f08f2364c24281a1115e354c68a82f1051e32ec59981c319962aec0518049190e2f3436d83e1181a2b644de81950882217c0f28aab038e2d7405f804115c6073c0378b2710f20c540748bbc83b3336c65189891a2a26846098a5d0512203c55d80a310f2101446a8c0c839f26644b8896f0732385c64f41c7935226844a082f112c2234c3798ac712f205320e1cbaf17fa05cc5f241bf831606e40ed8d31133206840098399055a) (ReplayFast.packedGroup 6 0x62c38e40259156265c2ea8bd0803f1554455808d003e0744001808f0b6a2c3411683bd055a0a9c4d2800707c602ac24b84930062003400980150166018c18e817d066a266a00fc1d1154e1554001815b02a2056434888ab134a001c147801f17ca34c459d80cf011e16d42d88b0d045a08f41de82ad0f86009461f800700162ff45e1835103e2106465181a50b6a304c52e880f0e96023c11682ad051e369c4d2815902b62c8c7108879054217540218593164e354c0be899b175e2f840fe83350356380c05184971a5602ac54083d102e100960728a2b035218f401280b5016628fc0558497092617ac0738a41032205b40f682ca804b069c0cb896f000e002c4d2815904fa164c0be899b166e039c5ee8663092e1d3c05580a5014e13341e8846308b60f145bb881a803f2694001899f051e0744455894111821f444a7801f118e34c45718093004a2b6c0598dd8811b009406789970baa18bc4fe862b0c4a02343ab822c82e3303425e40cf9a620a3c0e888ab004a02cc03a87ab055a1684310864101b5024e4d288ab0b622c3441b82cb077a02ac24b8493012500960128d31000d00964558025054217544cf899703a20a3c09f87ab00b6164c0d682ad0aaa05f44cd8001182e05c40c98621161e2f74571849703c6317c3544025933e07444558adb055a1a7c001815102b22694003828f038e1eac1de823f047202d451f80ab092e1244249848d14ea00942aa87571746010426c87bd015a1c743cb82d30282033c22b8282838f22ac5f98ada803f0df41f188c08037007c00d89a305b2122a0e2c47f072d070e0f7838e8363268442387a2835b267c147839a8337177c22c41998baa11620c7c43302222d8a0bbc4f71b21057661f8153933622ec5d7832b189e2f0c0b9825d167a23c45b8402181ba18d406940198032007c01088f682730a3c1ff840105b22a6c65e82c88263138c26789d50396196a096c5b50a222fc2016c9a7117604c4096830d002200344cd802d134904c64cd817b000e120c4e380d90e3904b645d899b02f6036457e4113934225044df40fb815e130207cc8af15c621d2066c28f054e03c443a40cb9352253c460893d0ae1030e4b080c2819302cc01940c38b3a232205dc17d04f9005e4d0888d018602ec00380d91336000400b89a1111a030c00380d91336004400080150e36042406589a1111a02ec4cd85f10bfe17e438b80cd02fa297c2e880c9133103364cd8847041e0e3468240cb81962684446899b02fa297c2e885d90b1e266438b88ab0a2232ac2fb81528197032c04181b50bfa1b2c5b580cd01f202fc2b98c35134903e62718217051e267a00bc9a9128226fc53b80f9002e05f460b80ca802f005c00880150336269207cc99b036a163c52f40cd83be267a065c0bb1342266c38b8847041e03e468240c9915632aa061c00701f626a406c81d713361524001815b02a205644d0888d000229dc4cf8d31051e26642ea88ab0aaa1d9c12b867f0c4632ac16287550362297c06680c90186032c0da8b370e2e1d24426884907f62e441bc81ad171a08ec58f40fb82b605440ac89a1111a001c06c899b0002267c1478d3103a226642ea88ab03f21d9c53b867f19560ab452f87ab036a0334065871906062be2072c6290495036606c899f002e005467240d98022005451f89a4817b0f6c5654063801a005466c405b854209f2021c2a104f900ce00380319a62009601887bb05aa04e40968131133202f42b088af000e002c0ef89a502ba13bc0e189e1167636b45fe8165117233d420c8c1314ba1a44618805b1786269c0128cdb1aa6010c1568755016e1d7c61f8321031605f459c880f13362ebc07589310d26174c02f8cb111762a8c4d08d15198e372459383df191a01841a58d130146364c1f0895510fa25bc5e68c0d110638a45be80331a6e071404c8db91b4e2aaa021c09d0f760b5427789990ac20f8c0ef88af037a187c021850b142a062c0d080e50d320362021c4210056266c3978699049e2ba424b818f120a24fc48a80f700be0ba44988dd709362684271887d038e066413881d8806721e45de40318386266405e8561134e26941f1800703be22bc0188177133600cc692836f167202dc30f85b105962904089818e8067001c05e89a7133200944d2803102ee266c0e1856107c6077c45789a10066062c0a18b5d016e02fc30f81131a7616c439f403393422cec6d6800700162ff40b288b9017a33d420c815d182629743488c3100b6269c4cc8025134a05dc0758cb51a2a389c66d8cb10386018c6638abb0146266c45d8baf0ac222bc0ef84ef13c22f0c1f18d530a1603ec1da888d164e00cc0c68b3900be0ba41ef8a871b261e345e6806107c2303461f8043004d00ce1f1802b013a13bc4cc8561051e077c45780b70d02063c30f84910aee023c0ab822f047e23b40e7871d00660b2207dc9a7038600c44cc88af0a16158400381df10fa2b1c0ee89a1167636b4003800b17fa059445c80bd19ea10640ae8c1314ba1a44618805b134e266401289a5006205dc0758cb51a2a389c66d8cb10386018c6638abb014630fc551806107c2354c60684a1115e21f4563899b17860f8c0be8b3900be0ba42d8889101f6183a0eec0b70b62187a0ecc70f071d00ce01989d2839f13bc1f1805f05d2126c1de82091765)) (q (ReplayFast.packedGroup 6 0x13bc009805102ae13bc1f1802b14b2001c0068007013a077c6088aa1007e06342578027046500364d18033001a02cc49880270a5901462bb82ad0372010c059805f00662d22009c013028600cc4d1404d933215843ab85af0aee19e4563403f95321d62018c0071a61009600283e3003e1ef452c8007051e33844cd87bb03be1a0407b88e51a06063424289a3128200cc00a82ef158e271433380670eea24c44f6899b0f7a340c4d1803305de2b1c3338007016635cc53081df133215840dc80171abe04740ab8003021e2c72002c01f0f7a0014034899a802f2a3443581bc800b007c3de83e314b22f541f18051186a25040ef803f002e26640128007051e0014156804305da0c446ab82e515d6021c46689210cde109a002c03f17aa0f8c0288c35004a001c147801f0f7a124c00b80f71ae6361c4cc88ab128200143f187e10401001616785110f0a22f44988005137e06c401c83b510d6034408d8030800b001c147800b1282077c16780050f0a0ef410f8b1f0712019c3cf89210ad900c62b08a2a804b007c3de849307c6014461a80171ae6266445580b91282077c0ac815b00061b3c2aa80310006007c3de83e3002e27e44cc88ab03be0ab43ab84ef0e1200940ef801713321d5c15684ef0e12000c5ea83e300a230d44a0801f0f7a249c003828f0086017c1748311025e0b341de82e500aa3422012c0250abe0a3c078804311c2017c1748311025e0b34198805500ae1df2018c6c9000e055c147810f163a2b6c31085a10cce0a844358b8515c6036c3c08b02802f016405c8bd50926007c3de81df07c6361c07b89f9005611fc018801f0f7a124c1f18d73007e02e4028888d009a0c1400b831102260e746e68302809b007c3de849301ee0f8c6b98d87007e02e40288c35179e018a018c997051e002c05780fd009a265c057828f03be00c43d5404d927e01d406d8101020626cc0388073015e130c255804d0f1501ce04b849b197e2f6407f84af028a0bac0a3812307520e9c1f1839306ae13ac15883be80e30cb440f406383be0aa449882db0226348a02cc03f01722f541f18051186a124c00f87bd03be01641ac8493003e1ef44fc832506520c9c188800701ee2f3c1f1893f03be0a3c0058075012e03743d582b117d5016625380470de2361c6b980f713f20c941948327062224fc5e782ef00e62d1c25584af03fe044c53b820f06661cf405f81d4807f016400f87bd13f211fc1f1802b1096339c003803f0fbe2ca201fc0af0552212c3ef803f011e15f201fc03f114e0d9202cc01f133222ac3ef836480a3124c00f87bd1a06268a01fc4e71399007e00f8999000e34c2018c2b1060e0274057828f03be0f8c02f83ed1bae0e4c015832d0662052406a401f91560144005828f03be0f8c414805914a62c1c48e8e5b155a018c0188479099600fc02182ad09de074c6c7895102fa2ce4138801f00ea2acc29c403f87c60c2c02f80711a06107424d403180a201644d18d3101be15840ef803102fa297c05b81148063268c02c8a531cb60144455891d09de2ab4493891312de2c1c14781df07c6007c15687550372010c059830b00be00c43f48c9b07da0bb40ab82e51aae0a2c0df401f80a234c406f856114a62474494892710520a3c0ef8b4d16f616c401f8077003d00fe213816102f208046af816b092e02340ab870f007e043c1388a0680ef055c5ee405980a20a3c0ef805b02fa03c403182a1037200bc4148b271a5602741f1800900b201dc27b891d12ae05dc140890f00be0aac1da838f0e9a2ce42978157092e399a03bc8ab155a014414781df00b6062c0be80f100c60a840dc802f105202741f1847906f62abc0488497084a357c285815700ea13bc1558e6701b501660ef802f00162ff4150859302ba25b40b28c3f189e06940168419175e2f0c5b88dfd048a1d2c147805b031a062c43c8d531346364c06f8ae31b4e2ddc3788d310d2224c46638c1312d22cec68a8dff113a03cc5408bcd1a6630345de8ad9155607044de81e512c602644a58db91c5a10ea028c829132d009e4cc828f03be018c02880bb055a1584100833504fa06344d08027167200c402f89a307be13dc2134027987e002c5fe8b3b1b5a059467a84191946018c0ef80510b262ebc0b98d151c4e06943a589a1051e02ec4cc82ad066a158410086fd1c7e300c0ab8cdb1786333404e8d53005a0bbc04989a31b2625045e680770de22ddc27c8969198e016404582ab00c2130c1f08bc7181a31bc013405993320a3c0ef806300a202ec15689a105de024c4d1894100ee053c03a85610402164c5d78d1500162ff461f8097166632ec02c4077933215844578ac700ee1fb410980f90376287412d882a812701d4177828f03be018c02880bb055a26642b082010b262ebc68a89a100162ff461f84cb012e2ccc65d8a4100b32cec6d6816519ea106465181731c4e06943a58999066a158410086fd1c7e22bc66d8bc3199a354c0168d2b084e04b4540891d182625a43488c0d00de01641d2806109422c9c66380931a661f5422e40939332336c5e18b3b005a1dbc6098da70d2231940e040519332018c15681df04e202d4059871b00a209c4183868d134901460188561134602342bb81570f1e0142046c49708c9018e0ef899b0b2605ec18f80b303423392021c7ab0732) (ReplayFast.packedGroup 6 0x7408c803709522402050c13707ba2d3a04ec0071a61018611a81ab020e192a019cd1700c2323432586b704b200ca04dce0300d501060028040813300140504095800a0262049c0050135013e002804e81230014074408b800a02a2024c0050091021e00280df13510026002800913510196002806513510216002840480ff00141ca4077800a0c22039c00503990116002804480e300144a74069800a021a033c00500ed018e0028d2880bf00140314059800a017a02bc0051a890156002805880a7001402b4051800a0142018c005006100be0028c1c804f00144674025800a009a009c0050049003e55d89891a5605440464005800a03bc43c8d2b00262ff40528b3b1b5a059401789a7001e331c0a78d5300a62cd4003809f02de304c6d0869101aa33d452e8c31181203044cf8c3f00aa03ac5518ddb0256024c60684a102b6019c4d3800f00a6001c0ad899f19b6132c06180690139019e4d280731b2634540424055934e267c02981d719b60c1c00380d70df20fbc0ac405381aa001c4cf800f00a6266c00989a7021e2f0c0528b3b176233345fe8dad02ca22e46638cf50832262c07788791a5600bc0168dfd048a178c60480e700aa269c00783b31412019a02acd1500e20322029c05500a634544d38007134a0f8c03f40559176004c5fe80a5167636b40b28cf508322f0c00289a7194602540558c3d02f60a4404f815e80a7014c02a8d9280a700bc0778879001e331c0098bfd014a2cec6d68165117233d420c898b0bc604d46a98dff027230342508d2b029e369c048889f00a501564d2808a800b354c0078cc7005e269c0528999133e0a842ea899703be164c0098b3b0346025402a84cf0146303426580ef10f22ff46d68165117230fc2de85e31a2a04d425089a51bfe364c5e18baf005a2c9c695814f1b4e02140028ddb019e1ca202ac99f03be269c0ad805509de2692077c9a1000e269c4d283e300fd03564d3899f030e077c0038399054d03062f18c09023d029669880068147268468a8dff02710236695812880e3003c44f88791aa600bc6638abb190e37fc3258c0d1a56003c44f802f198e354c6d3805280d7028c08d403389420232017c007005e2cf44cc8149134d00be4d3802f0065011e2b089a51b6a36dc47a8ab50eda1d9c56a87c31512011a017c01317fa0a842ea899f187e265c0ef802f067e054a033c9a7067d00ce019809f1a62001a019cc3f134e004c5fe8115133e00cc0eb8d3104a2123a019cb251b9e02946744029933203b470b86a4801f003c0148033060e269a019c99f001e10844d24029800e03244d3400f933e00a4003800f031a269a007c99f0022003c0ef8acc8053001c4d389a507c6053c01489a11112267c1478013133623f40ef8d3101de13bc045899900aa138c09881b113aa29dc0358071017634b40da803305de0dd42d1897b0ac2053c3c386c90d86329452782bf0586019a019c99f1a6226644d284ef051e03bc0a78033035a326c0ab85610d9101ae03881b88053267c14780c1133e077c4d2802901aa01ac13e409d860e004c04e814f09960f644a880fd094e00fc1fe86fa82b70f8c4d241298462114c540411381022e9c1b58e231c3a044a093c129024d02365b089bd060202320acc99f02f62b32064c14f133e032419f415197fa097455d807b06b6048a070cd37033e0384046414f934a268c045414980262ff44cf8c3f13c60abc053414797fa380c12a812a814f029c4cd414588f2367a09fc99f03a22c6c4d3407f805201fa09cc87911a904d66ff8e3e823f34ac08f4133836e06bc30f412f90f238fa096c08107660372049cd2b1501014e55d8c871a662ef436b8b61012626f4029820d0119040e60686d70205049e69987b28247380c118411f82fe062443c8e06823b3654108811f0312047208fccdb04223234118411d979a3034081cd95134626946d385c90205046e68b8d2b030104566098dea803307440618aff003202fc1974023810208ec04b8023163e0cba089c3bd023e0a62087c99b053604cc5244109933605ec523410585ba2682080cbcd0201040e4dc8102820326e4080410385a20232080c2df011902960e882f4803f007c4cb408d814a02340ca4005800a080a07fc00b0271010e021899e80ff267c002807e81fb11cc4d340f7827e267a05ec0bd134d03be0e88b1a81cf03bc0b340e598fe267a071c00b02690356002849c80f70414108406180f60182067ce2d000d030e0058d8e8183002c42d40b986162d12057c99f00162ff40b283511b3a2f0a055cbfd024d029e5d78172814b0294220400b8016001a052c85f000a35ba050c0c3135102664b089a8810b00140424093800a0302048c00501c50236002819c811700141d140878f5e26a203bc3cf135101ce00280a0805300140144071800a00a2034c00509d9019e002897480c72ddc4d4405f970226a202cc59d1351015e2b889a880ab001425d4051918a26a2018c8c71351009e4b889a8804b25bc4d44005800a269a00fc28f00ea02cc069400d9a5621e46404005934a003400289a11a4a0dc402f899f16720f8c2498464800b00144cf40138212001a006c007133e0014009828f134224c4692818d016a12ca002c3e303be007c3de80050f62338452c899b000e0a3c0128497092200c44cc8561009a))) (q (q (ReplayFast.packedGroup 6 0x369c53080051a2a268c6c980d5182603d44cc8561004e0ab462840279332268468a812f001204e4092400f800e00cc00b89a50926336c3d88cc7187e267c0058bfd1a622cec6d68165092a33d420c8ca3131205342488da70f76266400289a103a20a3c09d82f1001e009c15687570eaa1d7c3d581150e3a2aec6a9839d1116220c00d8e2900de364c0248a0d00ae0112013c007134a34c44cc8017004e07bc0fb8558804f001c00b89a5092a003c6988891011e04ec01989990ac212443d887b90f7600144d084970f7a267c0e880631346194407e80a514be01342bb87590dce07d427b802680df001c3d887bd133e002c0e8828f0ca202e405280c50eb222a200dc0071346365400d80c30b922074024400f800e04ec00b89a50926336c3d88cc7187e267c0058bfd1a622cec6d68165092a33d420c8ca3131226642b0814d1b4e1ee43dd8a61000a268424b81d1051e03c46a982ad001e018c4d18d9501fa172452f804d0e9a080408a813d166603a2019c007002e26942488a23091a12543dc87bb14c234c44cc80051342125c4cf800b03a20a3c1da807d07720ebc0cd80f115c630dc15682a30c9213a400780631346194453488a909aa13fc2048083105d003e4cc856103de04c2002c007002e267c005869117fa07441478c3f134e34c404c80051676304c1568dad13021eac0b283f31946113c00789a7002e124c4d2400f99b6392c3d883b3198e003c5048baf05fe045455d89a5092a001c6d38bc3187e267c005869117fa34c459d8dad02ca0fcc6518cc71312354c04081d1051e28244cd8baf01d633345518d2b028e02340358c0d0206128403b812718de388c70e8af31462037a007c00700820282002c0991826001c4cf800b17fa34c459d8dad02ca37bc34883f3187e328c2278999002e125c0e8828f005a1ec43dd87b9198e178c00282a1033606640788ae301ee1bfc6a981b30226266c5d780a70ac215dc7088c09134a369c0f78ddb0256124c04d8cdb1a5631bc08e8063006500160038d311332267c2b0800505e2028c0504005800e34c400b87b10f7229840378b7b133215841d9899f051e002c0e884d70102125c4d28495092612342488cdb0116001c6638c3f133e002c3488bfd1a622cec67a8a5d101e2aec6d6816507e6328c4c48bc316f626642b08def089e178c1d9802d1412354c43d899b175e03ac1598577199a314400781470f7e297c606806b03ea07bc4f481c901260014065408b8f56148c56e82a311da1d740454099800e267c3de80950f621eec3dc80d5013201541d989a309c6009c061865106fa2da2058c00705460a3c00581d109ae1d7404586488153001c04080a90235028e5b3804081171374080406f800e34c45bd85fb0739005e003899f00161a445fe8c3f14c21ec43dd87b9198e05bc6988b3b1b5a059409489a31b2603546098da11946178c4d28da7026a2f0c67a81151812005c051808b000e028c3d880170766267c0058081187e2ff44d38d31167636b40b287bb0f7204a44d180d51b42328c663813519ea045460489990ac22f0c4d2816f0bc601046098d9314c21a440e8828f054202d4059871d14122d3428b8d5310f628fc16b899b175e03ac04785fb00de333455185031022376c11e81470231022e04580eb1546354c023408b800e0ecc4cf80811a6226641478132808f001c4cf81d1051e1eac08982ab1a6226642b08ddb0256022c0238783175e1bfc096819906b9011e003809b179a34c459d8999133e002c3488bfd005a30fc695808d011630340678077024e10ec5938199008d028e00387b1002e0ecc61f899f00162ff44d38d31167636b40b287bb0f7204a44d180d51b42328c663813519ea04546048bc31b4e26940b785e30082304c6c9899914c21a440e8828f055a1d7c3d58a091aa6266c5d780eb1a5633345518ddb028e060c0468bcd181a049403b80851a2e36d46db8ab501e60f2a037c27108c9005e00389a10f62331c0b78c3f133e002c5fe8d31167636b40b287bb0f7204a44d180d51b42328c2f18d15026a33d408a8c09020e04bc01789990ac2369c6098d9314c2028c0048125055a005c003844d1a622cec4cc899f001630fc6a9806f181a2c9c03b8085001a02c43e14125800e34c44cc899f03a20a3c0788d5310f630344458883010a374c5dc8125005104d600389a7133e0a3c5fa4133807a1bfc010819916f5024600383b3134e34c459d8cc7133e002c3488bfd187e28246a980eb012104b6003803d133e0a3c00581d11342135c06086ff025a066447641318d7e04cc0b481f70f7d04a64d387bd0ca223941e889a48247269c23c894481ab025406a4113800e0a3c00581d109ae0aac151811309ba2f1a08dc00703a20a3c005814515e50376003899f03a20a3c06e87ab0556240202ecab300b902465518090823334ac6d38183011a30345ef8084821f26946d38bd51b2601ca084c9a709260c4c6c2842880db269c249806d07ca2392080c3b7000d025e00383b9012d03f6003828f021103be6958d150146227408140e995760122058c0b101e5037e6c9808481af001c14781db031609f206ac05500e103266a98da50109030600389a713420a3c0e240a18142268a055cd2b023e048c08040a996ca001a052c007012f136c14b405d812e017201bc007047e) (ReplayFast.packedGroup 6 0x266c6098ddb028e01ac6c9808d089a369c4cc89a51a56268c34881991aa62c9c60680e1010a033c21d8126801b001c61f899f00162ff4147813f17860d4404e8b3b03e21064651800f014e2ebc666802d003225a40d581a50e96364c6a9800d000e267c4d389a30032010438e86e9076a02cc05a82a1001e266c004828f027e02744cc8561115e02044d28a3f003e1d5436681c916b2125c2fd864304a6317c35380d0803f001c00f8157001e266c4cf8005134e268c00c80411b4e02cc05a800b013a0a3c09f89a5147e354c3748c3f17fa2f0c1a88b3b03e2106465180a7175e33340168969035606943a58d930026009401882c71772240c36888f9141a02ac0138ddb191a34fc6a08b19198e336c42e87c700f20422018c007001e267c00289a30032369c6958d530542002c5fe8c3f013a2cec147813f17862ebc666802d12d2029c6c98999115e004c01287a50066001c61f899f00162ff4147813f17860d4404e8b3b03e2106465181ab034a1d2c6c989a31c3a388459a8c7700f6039c01a401f800e0024007899b133e00144d389a3003201046d386e9187e002c5fe828f027e2f0c1a8809d167607c420c8ca3014e2ebc666802d12d206ac60981a50e96364c4cc88af0026007c4818031007633c470e8e21104e202c3ed8c770122014c35e88408077001c0028013133e0a3c09f801f12060094004800f133600c43d289a30032369c150800b17fa30fc04e8b3b17862ebc666802d12d2029c6c98999115e00ca006c9a11a2a05540838cc7025e376c0798bcd00c2303400680e0806b2eac04240338066009c15680288067001c007899f000a268c00c8da70542002c5fe8c3f013a2cec147813f17862ebc666802d12d2029c6c98999115e004c01281d10f4a009c6da8db71c2e03b45ba860f00060ef46194031800e267c04e8999051e04fc3aa86cd071d009e0038c3f133e002c5fe828f027e2f0c1a8809d167607c420c8ca3035606943a5811f1a56354c05580851bb630346638a8102aa345c083401f800e0024007899b133e00144d389a3003201046d38d530dd20a8461f800b17fa0a3c09f8bc306a2027459d81f10832328c0538baf199a00b44b481ab182606943a58d93133215844578013004a1a440e486b105161b2c36880ed003e001c61f899f00162ff41478005027e2f0c1a8809d167607c420c8ca3034a1d2c4cc80130f8e0a940488053084e345a00fccf1132602ac3c98b23022e00d200cc007133e0a3c09f809d001e01944cd400f800e267c4d381d10b2632a400389a3133e07444d385930082036438e4009800e267c14781d1013a26644d3817d016e016c4d1827d0ac2027c62880410e3a000452f80d9133500164d380071a62266400789a1000a267c1478c9905020ed44468009000e34c44cc8005133e074445580cc801300640038d31133222ac0044019933605ec01e801f00762afc1508a528013001c00789a11a6226640028c99198e05bc61f899f00162ff459d8dad02ca33d420c8ca30bc60a046a981d1051e006443a81850f561784156806510f2002408a80ef00c6015c0228087121e05a40e180f8802f001c4d282ab055a0a3c23c83d1002e239428580751566008a00bc00708f202944d283d1051e125c4fd85770f2e055c6a8818f0281003e4d38007114e0064007800518c6267c005808103a20a3c69889990ac21eac1558017115211dc01182e306be1eb200bc00f002d006600282a110e9003e00380050032229c631899f00161a445fe800f1826260404081d1051e30fc07d80af1b42328c2278e4b004e001c00288a718c602040188007029604ec1c0899f01f6229c0e8828f0bbe15842d886dd1bb100c64cc8d30804f269c69887ab01ee266459d82ad178633d42b08669022a2acc06985230242008c4d180690062001c4d180691b26209c66d8cb1023e34c44cc8da71a56267c0058bfd005a30fc11d823d02c62f7c013899b175e13f470882cb0422017c03f8d17009500c610e821b017e138c013899b09fa23f452f80570d52312c1398a77170a319a013c03d000d008e00389a503a20a3c00580c311521cac1e88223044e05d42154019800e34ac4cf800b0d222ff40078c131302020400281d1051e00b461f83b3113e009c07d80af1b42328c2278d53134e34c407b8999178610dc4558b8b0fd632641408115030a178455986ff1a2e1f343a5899b175e38440d5811f199600c400381d1051e002c02b801900462f7c0b18a81181a128408740319346365406187a717aa11440b18bab0191009e4cf89a7060e02a400bc007198e05bc61f800f133e002c5fe8d31167636b40b28da1194607444cc80051156033467a811518121d2c5e18d931346304c147802d1aa6294c5c982a101e21bfc1568baf1c2226946d38046801f001c0028d311332003c1508a52801f001c4cf800b03a20a3c00789a30f5608a46988999012a1964038803100a22b8c02a855b0631003e003899f001602040e8828f115208a4003899f051e00140e88d310f5626641508a52800b269c0038d311332005c4cf81d1051e1eec3dc89a5092200cc00782cb15c600140a18027055a1eac037871c804f26642b08c50800b001c3dc8d311332003c57187bb059630fc4cf800b17fa2cec6d68165002e269424a8cf50832124c0a68cdb1786)) (q (ReplayFast.packedGroup 5 0x8c113801706be00e45c18b948007001c4cf800b03a200043d380c3013a26642b088af134e0b8c23c84250006001c1d989a7000211e4171899f03a20a3c0058081115211dc3d887590f220aac3d580b3024612444d240038006002440084a70fe100261a282cd131e001c4cf828f01020744000809d1332158445789a70f821ba401187aa8007001c1d989a708f20b8c4cf81d1051e002c04088a90f4e030c04e899902162e941a1400180021ef44cf89a50842266c00380010f62331c61f899f00162ff41478005027e2f0c1a8809d167607c420c8ca310e6027c08a8c09182606942f18d530f7a364c4d18999115e1a444d28421175e03ac6668aa31bb6051c035808d179a30340018da700e5000e4cf8005013a2664009802503a236d46db8e17005203b45ba860f055a000c69e4001800e30fc4cf800b17fa0a3c002813f17860d4404e8b3b03e2106465181a5001e029c3a58baf199a00b400c896903560004663899b1826376c0a3806b1b260234226800d03a21eac15689a3133222bc0098025003e369c0148df300e50006003899f0016003400289a7000206b403a82ef1a56074414787ab05561dac61f8bfd027e2f0c1a8809d167607c420c8ca3001e029c5d78ccd005a00644b481ab034a1d2c4cd80091b26268c4cc856100260094413806911fa1a4c08f89a500be199c6d389a11a2e030423d83b3020e2af462586a90d3a1b3454088d9089a01cc6a98c0c8003001c0188015134e267c14781d1001a09f40c6800b013a266400089a5147e1eac15589a300320104007899b0012142c0158027198e019c044802103360664571805701b6017c33389a1065e0ecc058810500b90086003899b11fa267c03381d1051e1eac156809d133215844578b59093e314458380210d262af419b8667189601b423d853a804f001c007899b1b4e267c0058005013a2664147813f03a200343d582ad187e2ff45e18351167607c420c8ca3014e2ebc666802d003225a40d58c13034a1d2c6c989a3115e004c0128ddb003e051c035808d0052113401380728063001c007899b1b4e005400289a7133e0a3c0e8800d04fa0634005809d133204fc4d28a3f0f560ab461f8bfd17860d4459d81f10832328c0538baf199a00b400c89690356268c0208c13034a1d2c6c988af002600942858031000e269c4cf81d1051e1eac156809d1332158445780670f0e1f144d085eb0766239419b802101a606645ac4031998e376c0a3806b011a113400f802900e6009e6a98c0c803f001c61f899f00162ff4147813f17860d4404e8b3b03e2106465181a5001e029c3a58baf199a00b400c89690356) (q (ReplayFast.packedGroup 4 0x4061828f027e002c04e89990ac222bc61f8bfd17860d4459d81f10832328c0d289a703a200b400a8011017a266c5d780a7199a1d2c00681551aa6331c23c82d90246025c6ff84251036031c1a4812f021a22a466d823b007e2aec40e87710922321c3f88da5009e0134205400d800226945ea8007133e002c002809d16760a3c09f8bfd187e002400080bd014e2f0c1a881f10832328c66d8cb11b4e26944d381d10f560aac156899b017606943a583db000626844cc8561115e354c00680071aa6000c4d08c3f133e002c5fe828f027e2f0c1a8809d167607c420c8ca3034a002400080bd014e1d2c68a8e27025e336c4d381d10f560ab405d89990ac222bc3d88889001e001c4cf828f027e002400080bd1336002c04e8b3b17862ebc6668bfd005a30fc0328968801f3234030810300b211e421289e6801b331c23c802b1576025c212803f00361d34454802f0106228c4f38a7710d21402004c0070002269c4cf830b00121c740a189a48013001c4cf828f03a2269c185804305560a8c00189a10f7a002c04e899919ae000423c80970ac222bc13e81ad08be01d445480db134a008c1af8111006d000e0038001133e0a3c09f800b013a26642b088af134e074404080e3168211dc454899b00061ef4171850b06160ecc05980430556) (ReplayFast.packedGroup 3 0xe267c14781d1134e003402182ab05460024000800b013a26642b088af01fa11e404b8425001e02ec0d6874d00ea1b4c454823f06be000c3d889a50046171c00e8039015a0372001c007133e002c5fe8c3f000a027459d828f027e2f0c4d3800f01ca2ebc666802d03a200340218001035a01d4454822912d211e404b82ab06be004c151802513321584004842501fa02ec0e48e390e9a1b4c053827d031a035c001835103e2106465181a5198e178c604803f0896171c40d8ddb1b4a03fc6a98d950091003e003800d001200044cf80b501661262006c0070012000c68a89a1133e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440088480000400800000000000040000000440200000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440088480000400800000000000040000000440200000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440088480000400800000000000040000000440200000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 77, 86, 90, 122, 175, 186, 207, 210, 215, 219, 230, 234] 0x440088480000400800000000000040000000440200000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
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
