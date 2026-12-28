import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d81d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2344580d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2c45788f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d877) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x14224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467891)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a835) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc48831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b9)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1558fa)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1538f6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b875) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x18e31461883)) (.fork (leaf 0xca18c22825) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d452835) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10d1a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc39853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1181f5)) (.fork (leaf 0x1622bc4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x16a2cc52895) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x106a0b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220438841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1857032aa)) (leaf 0x1161bd)) (.fork (leaf 0x1021842e851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12689c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5b036)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c718c7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))) (.fork (.fork (leaf 0x102145) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39863) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e22c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e434859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x6a054)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c63897)) (.fork (leaf 0x105177) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101153) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be35c6785f)) (.fork (leaf 0x10f18d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x20238460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x184f022aa)) (leaf 0x10f1bd)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d81f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5702e)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1578fe)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12222408809)) (.fork (leaf 0x17a2d44a835) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1822c456831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239452865)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15587a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xda19422825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x10c177) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4f01e)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xce19431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110a1f)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16629c51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043c871) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x185703604)) (leaf 0x1171bd)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822c457831) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x104147) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x115195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x12e25449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b448831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2845ce43078ab22e92180c307060207ca1d5c46f08ee029424c820887472e6c0ba850503890cc618983308743266c0dd89a0873f2e740b4825a87332e6c37c8750872b084c36e86d4872722244cd4391934631444d0436d96ae252c4cd436b935a2d2c4ce41c983922e6a1b4ca33146a08021b3c8c115b6244a1adcb5717490d6622283578b1215521aac58b17390cce4d5833286a3279c4f08bb0868f0ff41f1834387160e340f94333935e0832198c30b03e50cae5cd875b187a1d52194c123024a0822193cb411662157217fc949129a080217ecb9d04b62fa412b42fb883626ac4d2429185220be61c1837f03e50a46186829085ef0e241c381f285eb0d741b1820885e74104828423f847e3a2a178c23f1d110bbe11f8e8685db08fc74242eb847e3a0a088c1111b410b9e0888d9e85c704446ce42e18222366a16fc1111b3108de11b8d9285bb08dc6c842db846e363a16cc2371b190b5611b8d8a847708ec6ba42cd847635ca162c23b1ae10b0e11d8d6e858308ec6b642bd84fa344a15dc27d1a210ae613e8d0e856f09f468642b5848e33c2126c24d19c10ac61268cde849f093c6694285849e3342120ccc3050a090465a42af850a32c2156cb930c490a865c7860685372d5c14bc88b14e50a461fa83e2850f1bcc3ac42818ebe1b8c39c425d810a07ca125c2110ca62554327424982322e5a122ce9d111a3a7a11fce7f00023a020e2c1c5173500be5cb8115005e046a11eca37147208020d3c1a70e7501665d0833700b20cfa11dcd69042635aa11bcd871b1205de37f8b9b02ee2e720a1cd7717c235e2088cd950436365a080cd3d020234fa005c00b1a9e34f469f8143001609a413e8d4f0222340c6898d25001635446968d368287345c5ec8d18822334fc69e8cf917a233ea005c287022209f468a82691a0e097467b824d19ce050c11d823d047e091411b800b209e413463b400b8016321211bc237192509161248c9c847f0914655423d847e32ea11dc23b1995050e1258cd8822309f41348247049a093c6948d2b1a2e34646898d031a0a33e467d8cf319c2334c0888241047a32cc65a8caf1946050c6504111998632f465f811105010a1e6968d3a850b0a1464f820f19410a1611e8ca285031a8c5cb427d9a1208546854269848e097467a424784d209f41238241047a33146638cbf196632d46578ca30282328213ec24f19a909a61268ce284bb0974127824b19ad09761268ce4849f33340018cce849b336c1088cdc849708ec1238cc8847708fc11d8cb8847f091411f8ca8848b09241228c9a84930924125904d209631d2125c00b1905092611b8c90848f08ec1208cb6847708fc11d8ca6847f091411f8c98848b0914123904b209231ca123c00b1901091611b8c8e848308ec11e8ca4847708fc11d8c96847f08fc1209049208e31c2120c00b18fd08fe11b8c8c847b08ec64a823d047e41148218c6c847f002c63d423d846e322211dc23b047a411c8228c6e847b002c63e423b991608de5c88c8680172e3463c40098012309400542338012308c005423180123084005422d8012307c005421d8012304c005400780122fec0054005800a2f04003421b800a2efc0034215800a2ef40034003800a2eec003400180022ee4001421380022edc001421180022ed4001420f80022ecc001420d97262e3c5d6420997222e345d54201971e2e4c5d441f3971a2e445d341f19702002a0f7cafb001507ae57c800a83cb2bdc00541e395ea002a0efca150015077644f800683a3227400341cd9136001a0dfc899000d06f644a80068377224c00341b99122001a0d9c88f000d069642f800283471c5c00341a18e26001a0c8c70d000d063e3848006831b1b3c001418b8cfa001a0c4c679000d061e3258002830b192400141838c8a000a0c0c643000505fe31d800682fb18e4003417b8c6e001a0bcc635000d05c6319800682d718bc00341678c5a001a0b1c62b000d05263148006828f17dc00141458be6000a0a1c5f1000505062f78002827f001c2f68004827b001c2f580048273001c2f48004826f001c2f380048263001c2f28004825f001c2f18004821f000c2f08000821b000c2ef80008217000c2ee80008213000c2ed8000820f000c2ec800081ff000c2eb800081db170400440eb8b7a0022073c5bb0011037e293800881b7148c00440d9885e002206ac429001102f617f800481770bf400240b985f6001205bc2f9000902d617b800481670bd400240b185e60012057c2bd000102b615d800081570abc00440a9831e0012053c18d000902960c480048147061c00240998306001204bc1810009023e0bf8004810b0524000407f8286000203ec141000101ee09f800080ef02f4002407581760012039c0b9000901c605b800480df02d4002406d81660012035c0af000901a6056800480cf02ac002406580ee0012031c07500090186039800480b301c4002405380de0012026c06d000901160358004806301a4002402f80ce0012016c065000900ae0188000805300bc0004027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1cdc5cc46298e722e62312c7331731188e1198b7e8c432c5c5d2460f96362e92304c0091705181e5898ba48c0b204c5cf4603963a2e92300cb19174917fe58a8ba4822f045c5cb4115822a2e5a2abc557174917f6108864e8bc31aec5cb45cb8d7e2e5a162c80f173d0ae64058b9e849f00242e54047808e2e82063c2c5018e35746af8d551aa634b45ca812b1a7a350c698824f1a2e033468c40c7857234f42f08b951a5a34c41278d17018e34622fcc80d173d06ae0d58b98862f0c5c18e81f28bef0ba41b645f581a2033c0f945f391160db22f8cb9b02d2074c0e745ef9bae1d9c6ec45ed89c6128c56e8aaa8bd710fc0f9411b82362e5a2f4cb95018a04a4079428797361d7c14345e797360cac2ad87630419179603182088b4b169466042b98572351a20fc41f2029178e20f90128bc30ae46a4459b8b3633b22cbc59719f9177e5668aaa80cb2e8402080650671143e131826117420824167850f067d1776186831115ca2a8a2edc22517c608a22eccfef15be3fc22ebc15d0152089a2eacf4113623d0a2e9cba1066e02cc19c45d185f20fe41f445cf8ee207d410680050411173673282371cc5172671c8e1d1c29171e1f08bd507d50cee19d8ba081df2e540788bd301dd1716420880a8b871a5440545c1903a20322decba1067e2f1419d45bb868615822dcc2d31745017e02f8621172d16de55d85848b4f2cac5928bb089330f9c60283e088572b9427f8aa287770b4c2bd846e86af26b44d48bb085770d5c5d242b5859e126423942ab972a03e45e280f484fb0b4c2b6846e84d32c644a58ba2848f2e7412f8258847714340cb84d8846f2e7c11b82ab108a2e6a11bc849172d050e2158ba4822305842524101877626c45d140fd8876138c23740d3841e17e2005c1430b4e044411b824d1b0a08ec15d82b50016091c134827d1aca354c6b38d171a5a03f468b8d5319d2034c5ca40fd99e234140808d191a2e35546a98cf919f603f434e8b968203344c6808d111a4e34dc0808d4a856b0ad46908d2d1a690aee69682bb1a6e35340058d668b4f368c6d641439b8236fc2d38daf028636c22d3c24d1b020b7417382cd9b4636aa126c2cd0b4e0ae46a6824d057634e22d3cd630572351c69e8d3f1ac235545ed8d52857309346968d34849f090468e424d84820ad469142418572169c2db824d049e169412045b78b3633ba2d3c59719fd16962d28b97197a188465f45a5997a017c65f45a39ce2001c73945a19d560014756459f97423ae41888eba8837167c5cb8f7b08363df22cfcf7b141e3df22b8cfe509463f9a20fc41f202215c4807441f883e2e922ced031046640ca15ed039001240ea15dc2b51a4e0af42cb82691a050ad615d859d0b360ad22cec5971a01166e6748b95012a33aa2ccc08d172909461288b9c8b2f33e40508cfa8b2b08342c9c2150411164637987568b1f000418482c9057d16165558c59154912ae7e484ab1f95160655d8aa88afb148c2ba457982ee0284128437b86f62e822bac8bb11820f8a0bfcb9b0eaa156c0bf820c8ab72e6c250818f0ea9151e1be8373041115165d0804106fa0ce22a1cba51626317c58d425b84b62e7229cc07700e2088a298c55b174914ae42086ba8a532e945ab8a2b1625149e5118a250401149639a8b988a470ff45d0450f9742097c130826504120dbc2878bae8a4307dc0fc81f28a372e8419f805908ee11bc05d851a8a3f0ca401f80f28a3b2cb450d8b1c8a37029410445198162082228bc4dd09ce2eba28ac88b1349144e1308159045114461948209007e03ea287cba109ba0dc419f450783f2020227fc8b9117e080227dc0c5172d017e311805f173513de272843d08dd137e24c849b0411135e227844d03e506265cb86bf03121aea268c2f50671132e4c08ba2898f15b421d8560898b26940ee899a8983098412c409784a2095c04b84bf84c6082225ec825172a101425cc09301e112de14a880c89633f245448fca894f271c4e5820c894b088c5e58226894713dc5d043d582b60f52250c7511735127e5ce85530a8a094213bce2904ee38aa24bc77d0ef22ec224ac77b0f022ec21d7c96b075d00d601a8b94883f403c808841f16662e8a248c75918521d5a247c9c1137608320e5cbe5039512365ab818b1349122e5178a2d040112266ee8df2890f38a41338e2a890b28144ef448396ae258c240c88908fb2694618899e823b04745cb447b93122e8a234c43b079111962588bae88c729dc6278a7a88c31be4539445f9ff208b47fd41dd8316077222ecfc91f962a5454b820c8853222c5ab842888a72e5c151811e8897047c5cb444794020e4208ccb97179e0462050c0a10ce62e5a21ccf151e5108767c4821d1f1510de5728aae885b406c21644318ade1562217c43b0aad100e2019024885b100c8114425886a1092215c55f17ea1552205cb57081510a61ee899a884f1e2c36a4425974a16241e4442395ca2a9a210cfc9093a3f2a20fd00f0afa404220bc91d185a246a205c88b1335100e80f823120410fde3d187a104010f764b283dc830f061c10043ef94560a6a1efc9fd13450f764b18200839f073c5cd43d9910a244a1eac473180211d21e4cba503f60f220eec1dd041909b6714826d1c550f3e4098b9e879315bc2ae43c586d20a6a1dbc841101d0ebe4b482008143)) (q (ReplayFast.packedGroup 6 0x8ea27ec4fd09b11c3e06480cb03e51c36576850d12251c2e43886508e132e842758043066d1c1e12a8be504ad1c0e1038205063d07960f281eb154d1c065cc84eb02be1c040cd81aa8e032e64275815f059206ac37fc19903e51bf64898917037205fa37dc03709711b365ca80c90d991bde0a981930c6d1bd65728aa2867b0ce45ff833c8de3287450f82008db7287436d46ed814e11d20e5ca85150e08320e4cb9b03960722375cabb155d1b7e18680cb0d791b6e43786508bd710f42f544b9972a0a3425c42a5853a0a945d746d5906a206c32d46d3806e032c0ca86308da31554367c207040a07ca366cb95051a021c0784643906a206432146cb82de18da364cb9909ea057c363c1a917d606aa362c1d303ae0822361c09307511b065d082d309ea0cda35fcb99051a054c0d546bd8072067c31845fd8d1a17f218fc31f064207ca35dc8850c8d101e5d089e9080e2e8a35cc9e917422e54275804306710b5e16b8ba08d6f2e7c40e86048cdf3ea47df466b9f523eea177cf9d1ee20bba334cf471eb5199678e8f368cc33c74798465f9dee3c32313cecd1dc1168e7668ee68b3f168c2cf45cf9c5e390a2d2c5a51c3117367018e188b2b16546f945a19b6a373a160c2c11b910bae6da8dc885b70adc2e68ef8856f09142d08ee2848b091415b82db05d63a52122c2451d9d0ade2e782b70cde396a2e7c5c10cd639122e0c5c10cd238c22e0c5a50cca386a2d2c5a50cc238122d2c5950cbe37d22cac2df0b4a377a16fc2c105be372a160c2d5058236da28fcb9f032e17045cc4301803a006c5ca80c50a3d00ce007800d041e015c180803286fb0df4497893906e616522cec76d03da173a2b8cb9f10821a444054427943e084c37c86e1084d117e5bb8626855f2dd44a242418482350c157859d1ab50b5612082d50ae2351220fc45f083d19c6338841e8d6b3f1c7eb46b19f8a3f5a356cfc71fa91a9e7e28fd48d433e947db469f9f4a3ed234ecf6708351a6e79e8f548d173cfc7a946899e7a3d4a343cf151e551a167768f028d073bbc78146819dde3c1233fc2ed1db108fe727823e8cfb394411f467b9c4a38ea33cce271c7919de6fd8e0e8017002c6f54675801637a2120c6750482347a33acd1b1a650af681482bc85cf409c15e42dda05240b2166d0272059031e0638dd28563031c6e8400b818e002c6ea424d856236e2063c675059a0b9c16e80c7049a360a33ac2b11b7919ce1588dba857b40ac15e4403a03a100a20fd00b083d178e80385e288bf3f8c22f46719fc2117a2cdcfdf0b35165e7ee859a88373de42cb42f19eee0bc210ecf75043a106c7c1421d843a3e422e6cedf0b43091476542ed9d360bb2171ce9905c50b8674b82e08b3f3a4c16d424585d6167c2d08e91048a3a822d0c5a11d5d167e2cf8ebc847f398411f42d99cbe0b62161ce5d0585168e72c82b685d719bc17585a31cae173473345a38b4639d2337ce410cd738b4334ce170ccb3804330cdf10cbf376c2d2cdc705bf0b046d942d59ab20aba160c59d0b4a0b7c16a8d7b1aae0b022d2cda31b4916766a085719a3634ba142ccaf05090bce6568284857b0bcc15e859d206d0af615e903e85e70bcc2b8859d206915c615e903c88bf117c7fb85711fd9117e22f90008b37166c7fa85711fd5166e22f8ffe8b2f165c20d8f868b2f08747ca42f185e2106c7c242f1843a3e4a177c2ef08363e02177c21d1f1d0bb617682ef048a3aa2177c5a11d6d0bb62cf8ec485c70b8c17682451d4d0bb62d08eb485c7167c76142e185c20b8c1228ea485c7168475942e18b3e3b0216dc2db05c2091475142e18b423ac216dc59f1d7d08fe11f82db0b9a39ba16dc5a31cf90b6617882d90b9a39b216cc5a31cf50b0e17782c30b9a39aa161c5a31cf10ade17682b70b9a39a215bc5a31ced0ac615882e3018e35fc16d42b19b4636a2157c2af05c20b641618d7c855f368c6d34285856e165c2cd82b1050a0abc2d24519808e2e5219fcf6d07fe3daa15fc00117420cfc02c8519057d09a62b7857f0af609a22c5c58b0a29025e04b8b9c8a0f084404f85068297084c0ce816f0295194600088b7110e2192327c2110ca2193a2c8cb9b0ebe1642040c211010e02022e1cb9f1082170a32ec2110182027c04045bf8b862e7a1eac49b07a9147628e8ba489832e740b484c08abb27f45058a0909f60fa21acc00917050a061408b9884970d645d242338d2e1e34125411f972e0184018811e835f0fec11984e70b5a16fa0d6cb99035a2f740d74559974a157460885588233046408e465b901e2e7a05fc215017d195e3aa8b9a8cab15745d245558aaa2e922afc55f174919363ab8b9a8c971d645cd46498e762e621d4c3a91745191e0008864845b08b457e423184622dca322c2330b7d03d607a8b948c8720445cf4641901a2e7a31fc983174518f60bb8b930e0518ee00082be8c7326145d146378426052a1d3c3a717450eb61d68ba287630ec45d1463584361c6a319c211010103e607c8b9481e303c45ca40f381e62e5207bc0f717290cde19b8ba08c63083c0194335866a2e820e3c1c7173501e60018078835306a45cc462f835e2e620d8c1b117310ace10986d484ab09545ce425784ae2e72129c2531739001e00382b284b309645ce462d867e2e8219ec33d17410ce619c8ba08c57) (q (ReplayFast.packedGroup 6 0x370a1dec3bd0baa2e8a035cb9702362f24225406780ce01ac11242ab972a0234155487b94322b6c37547d99e9608763ec8f5f04391c1e0108019173a12fc04e8706892b375c24a8dd883d3375c0f48dd880ef1c1c5ce407380e201dc112406d80da01cc11247818ec61e0243cc1a3041921d6010801f003212fc39f485d814221721decf41077a3d0a439cb390c4521c6778837b1de521b6293886f0c8d0dde7798ef106ee2e82334cef118163bca177c66905dd14e605c8539041121ae502861f122d219e34c8697091521965cb8a050bc1218e5178aa286cf222c1b3429795b60a5a188c3111741218605c820880df0884037822690bf387471942d58af6024c1154277972a34b416a41d7807a075c0da426d84ee09b45d7473f86521cfa25fc261097d217605f8263173915861c085730ac11bee5ca83f9172a032c37d485b95a22b8c1ab4859974a16240fd855890af256c4af820090ab2e8427182cf0626214e01c83368a3b2d5c28e4851852a0ede1db8b9e88cb3f247e584ab08c91f3671487cd1c550cee5d0833b17fa0ce23f8c3690fe1213e5d084e309a1143e287884d89c62e82060c0c1018607ca410c4b304122a54410484b8ba6019410448499e9e3f447b18fc105e221162c68fb0907f1a6434b8200822f04545e98116907b02844cd482f973e1a64417483b93fa266a41cc767065520be4178b9e8a1f143c5d0483780a20462418c2f50675025604a8b948a1f0cf401f850e905f2074320482d8f1e2cc458f44d197420c14268482b85ae03f45d04829807e1ec2412c15704412086001820c902f2e84169851a902b22243234813965e2c7a408cb9d04b22f3c12a480f82a62036146822090172e8420287089013055c2374805973e1e3c40e85f890070a541104801880a0ea23ffc0a1088d037e06c80df175d1ff61518b9c8ff72bac14d47f993fa14523fac03f04111fce50d87f196ae2c7a3f6ca1b0fd91fbe12480690229061e0a381a5030d1fb65ab83dd163d1fae76e8efd1d92189a3f4c3f9070a1c6227ec0f100da03ca26dc4db09f91f9e6eb8dd903da07d410447e597420b4c27183368fc7088405182248fc3187c2e54129824e04a45d747df97321ba455d8624885f2e942b6842e8fbb138c1dd42d584820b540958d3c8f5b15bc3c1477d85f21caa3acc57307511c6e08c83c10f610ede34a83b68d3b086c10645d98bb21df2339c5d90e350cfe19f869c85df1eb419f82ee843b0cfc10e459f8eb219ca142c73b0b3d09163ac873b050a091477342e18e760b822e0c759050a170472442e38e760b8a33fc73b0cfd0ac63ac82b0849b1d6412640c78eb2031a15bc7590e760a1415b45a58eb20a142d242db850a1d6439d82db1e190b06142875905811f6e14287590b82390a2cac759050a165216fc759050a0b7a16ac759050a0b52120c759050a090233bc00b0ced19c62ec8670883f176420f459b8bb2166a2cbc5d90b2d1a863d686a08d3f1eb434f42f1867e0bc220dc33f1ed2106a3ecc7ad1f4116363d68fa28a0316342808419054e16cc12747d782e618da3eacb9f0ae22104100868d0571014e0d58053036117162e28b9e8fa72e541fe876a8fa3121c71b47cf95622adc5d847cd8ffa1fe410647cb92ae256410041cf816a08220e3c1c717da073a364cb9900860a3436447c99de20df477947c7972a0ff401c80f08f8b2e8401c833c8f87187c57589128f8308dc5ce81fb05f91efe184830f03e51ef65d180930af60e9a3ddc2850eb20b7c24485950bde37123dcca210c051ede19c87b586be0d845d747b38126025426547b1972a03cc5e580f68c1b18342fd80d284530234131822889732e54021840509711de62bd87788f572e7c16286050d220fda3d3c4030bc610b43d5431587d61c6418a870e8ceb024c5ca400b8eb219d43d88dc30f5e1e9c00547b18562002a3d7c1db1b5d1eb67cb8a311f310a161428b94867f0cfc5d047aba05e0af23d3c24d018d1e7e28184d88f3b17bc6d8479b973200dc272869382be06aa095cd550256354a347c68f0d2608020dfc0570f3106ce0df81b313491e6601b86308f2f2e6c572861f0df9012e01a804b0c611e5628284d88f27222c53f4791959a07bc53e478995ca187c4894787807618c23a8c75117351e1605382088f0716242b040838136020a1accb5306b11e063af820c8e5b266c39689a5031608323becfc30d6a1c6c7e88fd308423ee47de477b90d2191a3bcc0930ea5079e6eb81e71bb10bce2f78dc505d509066968240850b0bcc02382848eef3b44772476f9bae1ddc6ec476b81ea013407841db9bae076c6ec4765866611f41c888830cce08323adc66d04011d666bc81611aed1d5e4d7866713411d567d68fbc8e4f023413d85da8c571c9c315475382be08823a6c56f0ac1129e7a084a71e851d0e0af847486b32b841ac474186360c540f9473f813a02fa39dce8d05ae3a3a39cc9a50316266a36bc6d705651cde30f8b968e6b0acc10047339e723d3a041c0830c651cc602d86d285d30ba431d472d90fe26940e6891c8e570fe41f141718c4a05c43144729956a2afc5d84727986e1492391cfc11fa11c7e20a85c68e3b222c56d891c8e3719c42cb84030bc60b3421682e68e330f9c60383e28e2f381c70e47158666083443f89a48e2715cc2ab471189ca) (ReplayFast.packedGroup 6 0x10b206ac0db01a90fae06d887e81ab23045d780d507d521fe4608baf01aa0f922b1cba50ac6160c32a45d993aa17623ddc9cd130221fa350c9cd13021eea339c9d50ce5197e4e7865e848b27344c086a1048917064c089cd0b811a1e4e786868873273c21c45a5930227342d242c193020b023edc981139a1f6a2cac981139a1652120c981048112264e684888cef273433b400b939a002c6fd8e1088072754201442d93aa10b250ec9cf1e21285e4e68df8942b27346fb4a13939e3c4a508c62d00b202ec25f4a0f8f421e8c27f8aae9407282430d891293eb222c53e49f3809218c22afcba50abe2fdc2ab49f196ca23521a7c34f023127be1f18bd707d527b60fe85f881a3055431b403b8076034214fc15f0ade11ba096c29f025a046a3c4ca090f111c260b2863685b72e841fe8708856f27344e78981056e197c4ec82da8f4f275420f87a693d707ec5ce49e99736187c572865690c305dc25041ab89ea06aa110c157044101d603a806310c1279617a833c92470624491414d829a18da19acba109ea0cd24f1c15f044127663348edc93ab405c5b29018939f3c1c4e78f07129e3c224e7cba3070a3c222e4ce230b9109d613a8b9c8d97055436549cd9bda07f46f747d1973a385471087d093972e942b683810aad07f60fe8b9c9393010419c49c79416171a4b7cba512de15524e2c47717c611ca4e1c4bf0bb527060308208937f0ff44c449bd8bea2e5a4ddc04109a126e64228fc0936f22dc45e8200936b101442946ff83361bfa4d9c5cf0509213e5d08209007e213a4ccc2d30ada11da4cbce2904e238aa4c8c56f044d08a60af8228931b10ec2b7874284530a3411443e787d230241f3498b882a03141f24989882a03141f442df93022e5c69f812b05bd261e10088570c8d26160ab814a930712fc12d427784ee260668b80cd1a3125fe7048e1d120925ee30f8a09123d25e64598ee892ef210c5d8442f8ada10ec2178bf70abd25ce09481188e8713943a1497187f203141f3496f982e14c24adc78b0f1a080213dc2f504f61ed24acc15d0445255e04a80930c7d255653c8c5114f525460ce819f06850fce20783f307c925160cd8199068525065d2844510b10ad616782b517c611da460c3f1118124fe5cf878f0bf124f677885471de524ee1618e331c8d24de778869d1de524d602f8353122524b60aa846e80e30ea403883b085871a8416142858d420a1216cc6a105b119f6350867c847f1a8411f42b78d420ada16dc6a105b524ae4208656925328ac56d8aac924f17ac27184d88bb33ee41768fc10bb21ad47d686731f4e12c47e8457597420e041fa857481a3034402a8630924b0d5414b4923940a1bf22b4c5690c8924865d2895d0c0d1b8651286e0922f057424d8474844315ec1104911894628f4518846e91232e6c30b88908ed30d542c48a748c972e6c37987690c951dfe6eb877f1bb124365cd861f1082156a484cef112723bca482c4871c6521e60b888790c5115ae2b58644920322f447fc61d122523f630b8939122923ee59687f290471d5c38a481b9036208c5d843c58df20f1247cc6170ec6195a155c005041901b603682aa91ef023407d40e581ca03a419b48f581fa138c47748f384c2089a477c0a508ed178633685e090eb023443a48ed84ca097c5d748eb802e00441a1406b813a01aa327c6630c9d23a65ce826102da204240cc81910661812473cb9502460aaa472cba512ce181a471c57f0ada183a350ce55052a394a063c6a1018e1f5c6e640c7818e37923ebcdd71bb237145f88dc28e570e04395444983ee11243eb48e181260a3411088df97e6087a3efcb99103a1f7a46ecad7126a245246dc19b037d23665ca8405008603ba234c469174907165cd8197038907663468691040107560ec81d5175d235e51083f7163d23564cd8c5b1339024610484bf0122019e036807300ce02fa469cba107ea0b4c02c48d19e723f047a782f1108918e631c83ff87fe2e821c9c9630725233e10e85d51e9523365728aae91972e643af86e50c5123265008a0b07c9231e199820d11062692460c3fb175d21b63e5886c8cf319e47108e148f6f2e6c57583988e771a34348823c8d3f0334320458d9742145c3db441b88361632170c41b0d3d0b0e16182e085630ac46f246a1818e379a2c6c58d0d410bb62c68fb285c70b8c39d82ed1db522d61718ed691670b8c76a41a78a32069a14ac295172921b6086886c9163043c51b84ff05ae191a39fc0210e7d1b0e5d1857b0d8520ae437882a8f731ee45d241bf818606fa385ca1d0e1522be27184a30b09190e3218b9e8bfb1e3432985fc8ddb054437646d58daa2e7a35ec3130d79223602a888c8d3b24bc2a389390d39208625a8820838f071c5cd4359940e0d6236ec78b0dba0aca19ec33d17411b6e4a886da8b43167c2d0411b972e027408d48ad918a230c10048ab96ae180a454cb310c01229e3c785fe8a2b095c5b28514914b2e9426b85569147135c31d48a182be2e62178cf6305e1227e30f84a0913b28c4515855691372e5401c80f6913308f4303489792962e92370c6e1056522565158ba4912728ac56d829a91231d8c3264623967a188a447c441088607ca1f6c41507d903360668b94823b2e5c08d8bc702390cfe19f869e911b030c0ca879890ff0b7c2ca848903b6)))) (q (q (ReplayFast.packedGroup 6 0x1d3404d8239109e29545a3c15d0949016e02d86de968b1e3c40e8b409687180463585fe82372e5c091811a9683190461a860494af0ff43df855c85b338cc16c41db8b9a09dc0ed445f94622a8a156c45f055927be02183fd01e50b7e5ca8d2d05bd244677f868680fb01f4488486587fa27ba39bc12f094d1a4e14686928aef1cdc43242dd8aee295a15ec2dd05792cf64d08c4d133d2cee5458346967307ec2b047c3911628243e142c39c2a0b0a59bc61f0311121634a848492472e6c5cb8841140a248a1f6c0c507d92bb65cd884115d92cd645a8ee88ad3081c32e4299853215a2599c427040111260cc84488de31a6434b883f0de221bc40a4b2797420c3416d49f5819a1a544738b9685cf2d5c4fa42cd859a0b9a0b1c16304192b4618183ec94471b4c1a346bb94461aea544c7bf07c5297e12082ea94b73bfc50a4a1d87020fd44f7488191023c8236cc0c50db20f8a467c04307fa03c21a7c349069d199633288ce90b33cec7a74527886a15bc42c437595be2b4445f852686df26bc4d1427b91da0dd41b7427984f609e43da459d8b3a375a509cfc915123f2a365c6130cad19f6517878b0d950b8e33e82e2847f08fc171467f8cfa19fa201c23f0cfd0b7620182dc859b100c166468794261a1a50bca131e4d28565098f2485630ac450b40c7818e285a16cce4d05b126d66f18a14921324245d2497f94be2e7a4b8ca1d174924ae52d8b9e8d77252435d45658aca2e92492c9b5174122c62c489248e7f24ac5cd460b821a22c22d2c01f0e7d13e6221860a89e716ac279428f89f20a3a019c0c30065069e0b081a6895f25fc5ce42858b4a0a12256c4ad095e0ca241bc38112e11fde5cb8125106d192e5cd88330c9508c61ab87f7152208c2590c0870cb92c6e1c083f90e312c665d281fb15f22bd258bc56f0aad2c5657c803b861e00ea283c08b0a0d2c4e10282070f7d2c264aa8a7d16ca15e20c9c195032607ca3edc7db05092c1e12b825b02ee24924dfc30307fa26fc57ecc11131500ee0ca803a958f2b1c7e44afb91762a8a3b8c77110fd2be61c68af894832d745204af98686223c305412d825a2e5a4bfce1512fd0dbe1b784be95ef3cb479a48c187ee21fa2e0cb9b172e210446042c38b820b0a57ac56f111e155a524c9fd0e39280e4458a028347068c53a47538ade1d4a339c6a70ce5176679a8f4f0bb1173e09c8a488b4b169424385ce95db18642504a1d9652180a3c4c4ff11161e22317c1b1178618ba47dcefd143922067688aec8c8b11dc5ef847089e713cc2b3840105321912410c04309ea0ff43df83408b27208414244b59f923f2c22e84b50966164a0dec881037a29f2138ce291c5609c447d4a85950a220453e460b8326182a579c2a3022924164828b9c95a32aac5688ade95e322ec56f4aef85da3f02156c05f0559242644789ca90432b042e7447388e6305c23645e39de23bcc48485e28fd7221c3e14489952e20820edcdb117322e6c6e281db091119a650e86690fd52bb67728ad495c7033415c41ab9732010c0d541bd83a206f21fdce4b05b10a3e2d583fb051d26460af899095c3378450a4adf954e3194551459d8b3a376256bc31114892b5677d8a1c95a7023417a4ad18622128c522436f86de23b2244c2eb09112b2e0ff820303e52b265f98252958f2a3c7e545d985e23d2c2ec422384462f741124ac5891238222ecc21d0bb12b0e420889e958312242e6465f8c4e24dc32f48618f9e2aaa12ac86104a92af677d8a1d1e411db66eb8dd90fce08543b64ab99e6a1f62559cb2d163d2ab672382c2954312247048e1c953312fc1154431946228ac218428f851e15aa549c56f02be13d4447846e8e4713d414f46738e4619ca547c4b3096a0822546ca210dd523e647c8b9a9517015406186bc950707641008a7b8c36034a36cc88d06851b2e36c86ef0565182e10286ca88bf117c3054a798cce0e42536c001107d00ce01c803294d700e43184a69852610342b54a678df21b72404c56f1011299659e8b371761297e0ec8a5a94bb08042fec66d0bf9296e42085c518860b1252cc7650eae04dc51c48c1972e2e6c460861f1412178252bc4010c8929565158b57105915962c185650ca9294e313865e94a305142454a4b90f229f2524c12f0666199c2234a4597420ff419b487790ee293a08bc117172d229e5d28b31114d280e27f8a02885f2e941c0842e94870ff41f242759c5209d471543958df20e52520c8430c1128fe1b285bc829f053c3844775973e1e3c3204497892e1dd41064a3d813a082251dcb470c051ede5cd861f0f6d21f643e877a91972e6455d88ca904728244114a39850e2e6c10686130bcd28a61fa8816925f220449789149107220c23e4a2796962ec2331c6630721214e1fe8852944b28643754a1f83fa1902506c689067d27ce20883f107c9275630e80d28d7721bc35d49cf8b361e9a4e6c66d11a923ee13a820890ff252c47d486d941a182212fc25f04b505360b2814c8ee31e843d184ff07ee221c43641bd837a21fa3b6c76d0ee20832224c153089126065ab85890c05246650089de918313fc460417b82a618da0b1c16302f6195a389cba507021c4a47fc215041923065cd861f141206243cb4035806a27ca43fc919185624722f1c92f041910b647f848a835f159c0d740db8bc6) (ReplayFast.packedGroup 6 0x19c0888295058a18943248847153a2ad4394835713f2120c1d083f70d5e034a0d7cb4700cd026e27085ad05260b7202dc007174a033402d8a31173a026c5cb805d082a0a8c08a894b16ae222c050809f0c0e180c4cd899f0bd61e843d18975041e08044838814817f057c406409b8136016c5ca8695019a13345218ba08137016c0038b950d1a1a445d28a0b05d2201c1fb8007174a252c518888916ae180c24189750c8e26ac0fe8b9d0afe2d1c3ab8c1501822e8416d85bd07fa0d745b5811110f1016e0668007174a030402d8b9700ba10545ce82a30fde04544a580a10a3a2d5c445836d133e26bc04d84e31741026e4e28489172a27145cb805d11162d5c20a82a30fde1fdc26f890f145629f202dc007174a0304348868d172a02fc19681fd0f420fdc5ce87cb06d2088c0008ba50a1a2e8427183fd00b616f426c81f309060d742d685b3010e2d5c4d8825f0bb6180c072857f013606ba196c68d0d22001c17440bf972a1a343488007174a03045d084e307fa16f402c835d017e07f43d083f7173a1f2c00084bf065e021c2ed80e50a3a0da45ab84830c0626c42bf809b0a3502fe3468691000e0ba204dc09b017d0ba65d283690659001e0038b94835f0bd413c8958833b16d438f409782ae1292003c007087614342da84d909c62e82003c9511742025c06081af033a001c5a281fd087616d42b78556812f2e5c2da8a24800f1a545d084e30b7a0d741b1835f09ce07f421d856f04ca147c14a8bcb01ca0b145ce8237097e2d1c17a8007128e280419782e908262d6c0508355012d147e2b781fd13422e7213fc947123106760ce843b018216d44a885c71742138c13f858f068a16f20d7c1af1729124e477846e882718ec17485f711aa0d5418381fb173906be21d85b50a1a06bc26c84e3174106be0d78b970b6a28945d041af835e1a5421d850d0b6a104c28f884c882715bc0d7869514d212dc0608b9d134106be286843b0b6a06bc26c84e317410b961728492835f16d4060863112a20a5440e8b950b8e104c2b78ba109c627ac0d78ad28c6318c45a08b9695a72e842de8279094a176c0ae8ad28c63254438f8b948187030c318484d89b221324d0cb471742138c2de836306ba019a24bcb95082a045a1d0c75713420e844d689a9092e0d5a467cb95051a233a594c4390d11139e26e83610b7909962d484e684af2e740fd858304ca095a54fc3fd06860fb2512c3fd12a20fb213cc35d06c609e2152cb5d10d909fe2da870f144906de04d80768277236c0f941338e1e0f8a003cb9d03f6026c03b85870b062ebc1528289027604cc0db800684f309fc13c441d8b0e10741274a778f021d72179c27705e5200e14a880294972b2c58b48838666220c1064a258632016c1a34a0f915a28924c2c4ff14491f4e5d2878f16622d0a033c4bf00ce082222bc8870c15090e56d8a0e844f08d41218226865b2d5c2a1422383ee26120f1c1f30a422612060c0c1172907860f0820881832e845ce832d174a252c5ab88a9059e0304518845708b2150c54f40c197420cb45ce82c9059e2e944a58a77130a03041968ba512962d5c5b68a09065a2e745d0851d17fe2e944a58b5711520b2402d85210afe2d3c16789850e1e07cc0438b6904461f4c5818b290daa0ff45258b6b03c52db6515860281832e5c02e82a3151603040f9809f08a6049419484bf073d2a7e0fe84a507fa097a53bc1fd0a51097e130825e83c7176c14a82c5046e211c12d8177111611f453b8a7303c60d5a525c0a111160db2111cba512962d5c4548087042214745ff82cf05ae1a441b486030a8615fc40383f7169e20544448483135e26ac11183fd04c6213a111c22302222a7c54e8a4a96d30cb45d2894b16ae2db42bf8b69173a0cb45d2894b16ae2e84454851d0592016c29082cf17fe2d3c4c281f304220b5c34883690a86201c1fb881516de147423f874308ea05845048ba5090626ac4d7888916ae252c43c4b6f94120ff45ab8393014201dc131884e96d328245ce8ba1065a2e944a58b571152147416782c900b614844c281f317fe2d3c1fe8b6896db28ac3014b6982ea021c5ab8b6b0bb62da414a8393058a028411b825a96d3021c5b480a10be52dae131884e96d3176c12d8295046e1eaa3e9c4b70bb61f4c25f4879953e2a74314887902e229fc0c7876484bf098c427413b853a097a09ac13502760822454cba50f1e22a2401c8df10052d3604f832e8a3b2e944a5851c96932ebc4768289044903a607487e294bb2ad455743a385460e8a493c2ff14b90cbe0cf8b4c865b0c642da892685070cb419787b084ff0a0c13f8208924f15bc21d8b490a1a2e845ff84d9033e249c10189510aad2d665ce82a316b10206101808081f3023407c471f86321c7a5b3c8ad13bd2d8e20983e48a4b206c2924067811a019a5b0c66d13352d7e45d887a96b7266c23e89b110b92d665ce858902ea09425aac81d12b61902534c1fb1739217e703885f155908ee275823a89cf139c53442f38b422b8417989b496a70da440a4b4f82ba1294054847480d72e5c091806a968f09845a346d78dde1b5a5a4cb491729249e1648927169b06740f94b4988762e8402d83190b6a14345a4838d12a2249a5a4cba107fa0c642da805b129614342b78bff05920b3c26c819d0e1e07cc5ce81f90102)) (q (ReplayFast.packedGroup 6 0x15ec2b78ba312a62b4a309cb9b0c261d8c19547e992961fa45d149c1814e27025bacb9f0f961a54462c8c3118a2bca5b9c1fb09492dc65b888c50f952dc62458aaa96db138c56e8b6c91ff1dbc47f81e096df28ac56e8aaa8bcb2b6c27f8aa889fb13f42f2833c895b12b40944b6d89462aa25b5c201110a261a5a0ca2116812da65cd8ae511f118ae5cc87810c552d561b484cc96832cbc2ff4ac9861a0382446c32111191ff6227834283a7074c0ad81b48e0b2e8427580430ba518f605b87428bf718fc04a80f0886f22ec21b44c597362b74143447f8946138c3e540d38bf6184406943ef95b60b9a1d1c00704762e621b3cb571335047e4ae89fd117a2d0408f89de856b03143d842af9456071e56d8aa2838b0c0c1b3411f96822e8445e8b53061a041c203888b13fa28ac56d8aaf0946146402f861d0c22186c5cb8b9b023e2b6c5158aaf174227f40cb81c70a1a2e740cb83a3054607141f741c78e3a077c0f58b9d07460a8c1f782e70be2064431e81d106fa0abc382411f97322e7445e887b17362e5c3fe8b531742257410788ef044613140ba8433038e047c23f8942823f2e5c4e282b5059217d408f8b54898b257456d8a2b111627f45ab83ef05ce0644262494395920942157c2af128514665d08913123e034c1b2851896a728ac56d8aa28aa307f42a84b4596ae22ac622860696831a645cf45518aa2181a58ec5b5063218ea58bc23713411aee45c86ba9567252c5108ab285a310d410484df05a126f6008800f00be187c4de8786960f2d942348b9c95eb001c5cc463b870218ea1cccb9b0c3e2bac1cc4917852a196a273cba1061a139a3bcc28d0ef11eee0cb87948d431a843dd8b988183245c5ff80c092ef2c5c5d2481f850e192c4bb46398c720b5c19b42db903e0b6a477c0a111dd0ac61588dd7018e09346d88daf17de3762150cb95008e0a820dbc015036d1cd60838734953f0c0c54f46f1928e1bc24bdc2fd160d1eb60fd87ac8c33111430c459592f62e52257c595095d243e2ca890e848728ac1214a4b94962e92574caf5174929560868b5287cf27f41f349f981fe27e21d1c3a31735123e2478b968117080c04549ef968a2e7a204c9ef172908ee182823a8533102414c4a4195d22902307c94b14a917fe5d2860f18c217fa4d0c9a1173d1cc658e8ba48ad30e242b4451f846e147a111c43f04450c6e18d873096432d045cf48db83f22c8218ec31d11b5149e2938ba48bfb25342fe48ab91562e925adc5b5061a28725aacb9d0a4225c240cc0430d7d06c611b825080a711d402981b084bb20645cf40ad815a00ac12e4b4387ee1fc2363c6c7173128965128ba29673286c4554675974619d44f84b0596aa2e7a0d9c1b304192bce5aa8b9e94d329a45d142c7858e1c3a569cb4317492a0e5ab89a494d315cc0fd8ba301260ea41d687e3016a019a27bc57b059613da4e7cfcd2006273a322c43b0e2107160bb81c487cf282c50484fb07cd0b46168864493c7057c2bd88df13c518662da8589167114ae5cb86190d2214aa3c2c1971731014e02987848a33146419c4a4397460b4c3614a25858e0ea2501cba307f202241d449f995b6280a19dc4eb067527c65d1857307020ea24f5ca2b12b126ee56d886715f526861628c4305711f2e3e58aa6933f2aec5cc898380862e82400cba305a619d440044b9819a12e24bdc70f0f8e07ca4b8c983173918863c78b2f0c41228e45181f28ad302242b441cd93fa2d5c445895d0e7106ee0dd81cd1229256656d88bb154511865178add08c12486575897a8757082416783aa92332e5401f812501e5243e2578aac81fb0b2407e48ef93fa102a41ec83d08950f664fe83d8843b3d3410e48138f1e204a247c2a300d50dc6001848e84f70984131827b06e20de410448d9974213ac00c801b137521e634e841690e7017c489484d8d321a5c1d7c36904020ebc328431785ea1ae209dc31702752036272892c8fe701c428d4273965e1fca135c5a504d609cc5d747f392ba1fca3f7c83310860d5a39ac6f90e691f9e14684bf00ce056425244f782be13da02dc05b17491f6e14a881d11b22e623e5cc6915491e9e5188add15451e6e4fe88bb1116244a1f0c0cd07c10ece16983b28e4f13fc54144af84ee167c6e68ae1095d1ace7e886938b2e1e9a31dc3f907d906de5ce8521097e06da319ce150fb518c65cb809f15e518be16b847a8c0718bc5cc45f7810e02fa160cb971a7e04ac16041e78d1a0ae20f1c5eb03c5022e00682f7011618ca0f0cdd71bb21f9c5cc85ef1736079c0f0451f81421acc08a451d8152026412944e797420fd43f244e1974a257429444cd974a2d5c490449b8d262e62231cb99051a1e6a209c88b13e10e864458a0912250d5627a8ba0865f2c045828462865b2e54049828d11b10b7645b883e85b7279c4394269819a196a070c6ff09d61362003c319000d016e2c48306800f001c5d2805b12961f4a060c15d093611c202dcb9500b62e5c20a8007174a1ff402e80c1018a09243f78b571742138c2de8a4501ca0bd4070815d173a09842ed821f03fa09a212fc72909fe2b6c557405b972a001c5d28b57000e2e745d080c105b60ff427185bd06ba097c522851900b2016c16e8007174a252c29442e985121c9a16ec1fd174a252c36a8a2b12e2180c2bf8b23168e) (q (ReplayFast.packedGroup 6 0x148c148831f0f42042c083888b0b6a2d5c34a895d13fa27745cb87f103420a6c56d82b396c21cb214dc31f08762f243888af5174506863d086ef146a10ec2da86d705662e640d084e50f760cba0b0cb57146a1e844008523021e042c21d8b9b15d61cd437c816105361e4c24e8a4708ea138c5d0453f97362bac47c8287041912e650d85230b6a2b6c0a38aaf0a4616d40a3887b174212e45d18771020e14fa25cc4b91731051e06681470aea1dc45d1453f95762e644cf8523153a128c2da80cd0ee21bc4107849903321afa291c0cd145614fc5cd8b91170a148c188854b141615240a388b907ee2dbc251888b16ae15bc2be8a2b17362dbc2518b8506222b6c44585df0b6e2afc2dc87f3163e2a0c39c8b2313521fbc40f8b690e2915f65cc8b7f1746230446a818102be19745c4453f95b6222c2f98b9714560a445ab80cd107a27ac2db8aa315562e841888523094615bc2a58549141616e44cd81811712084c3f9860f0afa084c5d08b970a9a14fc5a78a7f05920b3c0f9832900721ec253fc51b0e0d15f62be83470aa600e45a785d306521ec241ec6c917411fce5d08ba305a60e043f945b99742259c4a585b90fe509261248a0b1079203e0ff880e91c7110c40448018afe238c5db8ba281d30ca407180e88e572e8416989248cbb1be456e846114fe10d45f745f38a6a1a345c4454b87d2152c1f245498a92153c1f1453584261a5414880cd17421efc29a8ba107fa084c3df87a1173a28ac3078bdf176e15fc5a38b21052a01b42f988af174117ce12a8039068607cc44782be8a6b2e8c39583810a6a20045d042bf85920afa24cc30d068d0a465fa838d05222e8c32e80cd010202842f980cd141612645d0405d972e01743184bf585222e8c4a58b57019a20ec050838d01010a46006801305ee033414880a101010a465fa8b530cba004c00680cd05222d5c4ae883a85230a445d04bf5801a004c17b865d019a15f2565c015001a2b2c2fb465d8a6a152c32e860f174602245fc8ba08cbb16d4157854b019a020405080870a9a004c0068b57062227745fa8ba307f21744505839317ee2e5c32e8b9c97f32e8c20282d307512fde2a580cd186a1eac5ce82950ed629a25fac54b019a02040508ba113ba0c442a580cd07fa0fa450585f28bbf2ad42ef46a58d4a1a8c489460382aa180a5f9c0a9094929ce56d8a7f14e62fc624e847697df127423a4bed907e213400082d7101207ca5f5cbeb00a5114e027845297d702dc2374be983f61d32363c25502b61b1a5f3c5b50fa512064a4848097cb0b5c5934a55821e0f7452a4b63863216cc5b14be3808e010c31242d582ba12fc16a4b6196c2244a246ca0b0852222c1ee848c856b0ad45ca46698cd22b52022c04500c6046247dc9671749016e5d2856f086a07ec02d462795aa23ec4ec862697c30ff41f64a43974610145214121974604845654bdf83f62e72540c01515012a4e1018acb15030b24549458194321602116ca81045918865ab862083ab0ee41da81d497bb0c342da84d882f7113c0bd4bdb973e1e842e2426784ce2e725ecc38f1296155a573c2cf04110a96573884705491ace42286b2849f0a9c1274b9382b22dca090c40517250146092805102412f5e0498bd5824a00f407d44cb97462cb4265498b87fa0c0c4c5499784f6176a47bc12311ed132e4cb84ca97a72e8402184eb07fa0c342e94bd19736370c2f78bbe979f1f441fd45618b121582561cac3173514c62988c1d060d0f161e283ae979b02841ef42bb8d9e0aea4c3c889130d24064458aeb120120ee445883a9027286c409468387f204ca340c6810d0627647744bc98e8218ea3f0c7e1172d2486445892085d709dc1754bc7928a06725e2c5ab0b622eba556c05d082a045a482c90515592f0e50e8ba097830c7c2e34bbf9b9a2b825dec7bf17770ff4099445188a23f224c0c94b130117ee456848b170913f650d84cc88f715ec5a343ff97420c4c49243a788f60ffc2fd40b38d2e1a6416e8b6a80eb01d419480b3074d0b460108023003a15b4168425581e6174c27e41ed97321b1c0d481ed13d101de03b825497732d94463875f06552ede5ab894b163d2ed657288bb154d2ece5728af0975b388471b4bab89ae08ea47fc77f11fd29e655d8aaa917b0ccc53c820c8aef2e5c5cd88410f8615dc45e88b70cda0e641004b45968a2e92113c17b02a6089a5b0c16b1239283e56e8a0e92bf257c5b04a2585f2289237bc16f0ded2ea633381ca974f128c4cf833697272e8c049857314492e4645d86f4971f2e943d084cc971b2e943d184e08e7b1ba439e486d96ba211c56c886c96832d045d24b8b84c20e7a5c4c4ff055d23ce0ae88f295f72b6c57d408f811e06d25c3c8bb055d06ae5cc815f03552e1656e8aa292472e6c30f8922913f227c5cd4b8389c61e525c0c4a309c62aaa5bfcba1080a010c360450d89c6143426c4b7d86d22d12517c94b129e25da412c789072b1e2c51783948f9b2e9451588aa8e1315bc41246d182a21c221b9c3731741058e48681628b972d945ab86d1174905f60c485cb02fa083213ac2750f992dee51581fb03fa1332359cfc10d5a1aca5bcc8b707b1005e0ab8017159615bc037481990322e623c3c19b06261e1a5bbcb6516ae25ba4cbc2d7164d1f363e68b9d0006265c10449538afe) (ReplayFast.packedGroup 6 0x2a5c1f78b9d0f2a2d3450b429f950e1574159429b972e043c00085f504462e720eec1dd174221bc5d183f505ae19d20eec8b91099073676985a2834b2c34590417f8626067c219410f97422e740bf829f172e0424086810f034a0ebc2b782d7116e0a6c5cc844517362bac519861917461b6c43481cd03ba14fc5ab83d90e8e1e4a0d2c29b173216d418688870212043c5ad8ba312962e541fe8265034a282c20c848d16ae0e4c17d80a10a7e1f042878b9c85370a6c084810d021e0ebc16b8b2717290a6e5ad829b17450a7e5cf817f088a2e6c57585b50c3e210414f84a1173a29c41738b110ac22e8c2058b9b0c3e156c47c882288170a6c5cc42e797362e7c00b85c4853715bc0af882b05350a7e0fe8b9b173e005c2e241dd96da2fc20bfc17f172906ee272829e82ff28f42da817f141627f40d2c0c500a62e820bfcb9f002e2e6c0bf8617034a28cc3a387fa834b069458882b8834b28cc44381dc82ff28f45cd8aeb1466221c2da810d021e244c48a8ba1136e06942a58b5517462a0c20587fb135e06ec050817702fe08dc24f41dd95d62a0c20587fb05ce1bcc0ee4a3d972e28245cd8b9711721faa4b8c00706362e623f0cb9d147a25c20b1cb970c3e058c3f04b55861a21925a7c4eb17b924f649e8ba096872e841868b7e8efb03243be4b3b9742082417a8a54967309dc5e88db094ab0ff452a4b1b85a60c3c4924af594be2b02570c6ef0bed27665d08b95051a010c27a8254933f370c4cf498194b626044ec8ee48fef2e5c20a87f686cf25c405083668ee32e841ae8770955b2e6c4208a38936b095428d803f15cd1b1611e86f48a1f143c13d8ba085d713fc551427784ee2b844da87d705d51576505855d18220f920eac1d50d892a3e3df830f06062a3c1a1883111b62e5a547c30d0f7e2b6c108831109162a8a543c9fd05652a065b2858914f929e62da8a7894ff2a1c0e583330cb228d249fc017127d29ce2c185870f6921de10681cb10ed295601f833c949b0fe43614a4795c21ebc12045cd95821ebc2e648e18af623821b7c66706dd28d65d18b3f0c7d285e5ce86cf16b1285635087d093f3282446a463584ce18d2238c47517fe11c24decb9d1c2a121c16cce1d05b120b65cb8695105909061208ae1136a1f5c52f499f8f7637344da8bd11b62297a400c677100108fe00586a10cf21f4411f429188760a445d049819e02285245acf01142d1a1e78086868d0322d4340495f916a3baa459c8b30d01248e4598eea85630ac4705491785623832063c0c71c151a860638e0c8017031c00545cd8d4217322d0c6a11c1109de13b85a08b3f09dc2cf42418482168224ecc090939152e4db854a85770aec5d248f596fa2e92476cb5517491436182850c886710cc5c14891861e26f2257c9b716d506de00c81b6858712bc1614523945a148a0ccc30317c105ee0cc817a911b2ce45d2487b955a2e5a27ec4fd17491eb65c58b9c8c9f10d43d645078a0e2e7a1c1c94d0c9d033e0678382909b042452a45318a622e9241fc01115011bde0fb86f6907b28044af45519462154241bc0cd122d20c608389f88313028441d41638312058a416c923172d207e18685b51675072636281c8902b088c3c2480d8e823b22400c679100108fe1fd823e90032f3c11f47e99096057c0da47bb8482167a3c2cba305f2290a3c1ca210b6d1d0671f84030e82031c13b859e8eeb2e7470a848717591dc616785bc8e8338545ce800b090e19ea39ac2b11bfe002c70586788e5b2e8c1c08a428e2327e427f8adb09162a8a381c88b15051bbe2bf856f0e611afe1818ba08cbb161c476463d800e1e122f9c2951641177e5cd88410731141e40e877487070e0c28345b9972e105402e457d982a1cac2f5454b86222f0a29acb9b15d62242045c0130115005e00b8b948a4722e440a44b9916226040c883ee893b1c0c3c143dd89be2a3c1f742dd89f21d02148c4e311ea20c20b0c697107e22b440a4147905625d45a1410b83f62d1a00bcadb0a46005c2718ba0802f2e8416e8147019a148c2da888b0216058400b843b05222d5c1fe830d065e2a0c4cd8739030228ac2b78aaf157e1fcc55a83dd07461a944898b97028a2a2c1008bed068e182c40443dd93562e6c3f7853e865f282c4eb805285bb033429185b51116042c0b08b5705ba2e840298a0b1336060427f41478a4616d40a38a8d002d05864b3895d0fd2252c0c383dd174605141fc83e71225014e1fe830d07c9005e0858523093a148c5cc84e5087616d41488161065e282c5048b97106e2e8c02984b90ade183c00b863d053d12764ae8963129607645d18b9716b62e82197c10b11162d5c4cd818109fe222c5ab899b0302148c5cc816115b6042c1488a2b097215bc1978b9909ca10ec2da80cd16362e8c416829f0e86182c05b81d9172e10545e38016865f244c0a282010c162c9a029c199128a2f0200bcb99051a057c272843b08c6014c00b834317810a6e08488b914a90586291810b08760a445ab86950d2e1a644fe883f05ba21345cb836900020b5c0b081fd0f1e1de42b7815f10562e8a0b0c8010fe2293414d84e515b60b5c445857f149a24b4539813b02c10a6e4068b9b111a07ca0b0c6f30565042e29185b504260a4418f8161019a042c5d08347151614d45cb41a18e222bd2085c1610426))))) (q (q (q (ReplayFast.packedGroup 6 0x38a2155c023004224f2098c12f0262178a150c13d027e178a116c019003624f20f0cba5143618820e4cec90965017602e816b974a1e3c5a0416785560782090cba303fe0bdc090405d80ba07ec5ce405d858e2cfc02e8a1902ce2e6440e86e9157605c4615882b111619f419988770cce268c4ce894f16ed059e50c805d172a2e84163805f0c2a30ac56d8b9d02ce20ac1098a8f0da60d0c4b7888b08262ea454041678c1e0b1a0a2c3fd068604ca02ecb95174201745cb8145173a13e40a4c3fd151e1b620a2cb99103a1ba455d8171054101760a2816b02ce01740a482c70d2a251c43689a1106a1abc22389a9135a0d5c3e782da82932b34558822c80bb05140b3814900ba0cb45cc405d972a05141638375172e2e74151816b1742017c30b88bb1492031419a83a300ba01ac1e081c886eb2e540a282c7172e2e74151816b0c2222ec36d85d9040208cc52480a110f5051626182c7172a0dd45cb8b9d054628645d0805f11762b6c36d84f5128e222c4fe80c5067605145ce82a30f1a08cc34b83830142072c21741458c3a2bc40cb85f1099e0514378895b0cfa116c37044cf93fa251c45d8ba100860ff44ef830d09a21ae42a38a4889872d7c5cc445b86660a5a217cb5916110dd61638695134220d4357886d143228044a385fd0d2a2cfc1c885cf135226b419981cb0f9e1b9c33e8a4f12da2d9a150c62905421892196cabb0e790b1e1638b9906ea2e745d1832d058e2e845ad8b97173227bc2174375943216da196c2c716be2e62163cba317420cb45ca8ba100862e8c56d861b1686116c3c78b2f16ae204c4b287ed16a6084c1ba82c70ae9116e5d084c3172a2e8c1c0830f08b5130e5ca8ba11746101402186c0865b0cb45cb433595162eaa156cba1008610141698b7f18060cd20e4c197099e130c38281c88543050415682a088b72e8c4e5856d1212116c501473d903a1cf2415c6bb0e8d1fce0cb8b4e8a0b10d44a8850509c62f72099ca8f02651fc61a1864e8f832e646d7876f15e91e6e57c896e8f27189c79041a39b9a291a0c7c18f03451d663c78ba4894338542508b9c852f0e442c585788323222c56d8a7d03220a5a0a5c15502950d8e5d0830306c629523a2c31b15f1077631e81dc8c6313e431881f28c3b187459942738f1e09ca314c7450c5119ce56289bc8c8b0c642da864483e307c451343f5972e031419d41d597460fd40ea465195aa22d216ec5b905b912ee18684ba80e30b4c2b6807081132e8c2028089098912ce768865084eb2a4c4bb402b9f723c5c7d38f2d12f2296c79c8f4f00560bc456a88451dca19cc7688fc91f9624ec2598a9504e90bae56d82ea8e8f186c493471b951e0d1a1d8c43b1742138c1d845239292148a1d8c30d072507565d182d30ada0ec403881d489432b1425042d99c0e0b6235bc6bb124d1ace33e820c8ceb065c157465595b62612328c95f130118265678ab5154d176656d88628a1b1a9c52d850c89ab110c4964331866213621d8cba305a615b41d844c597460b4c2b683a889770c4456d8aa288a70334320433b972e0274091844a8523007400d8b9706520314229406186762e82016c02d172e03145ca404d946212ec2518584805b00b401881a917320132018c03100c20462026c4f5174100b6016804d023105665cc81f30dfe118a072c4e309462a92071c57b0765023e0ac808e81330e041fa8ad080572e8c78b85d51e421762014c333179900960cf8b9b173e00ac4208b9701c600a40128291173a07ec2b78ba109c610ec5ca80e50f620994130815d08ea12a425680990b0e2042148cb9507fa2e82015c0e3173a07ec2b78029004a00ac33a80e3087615bc3048b9d03f62e7c00b8695172e00ac0128b950336067c5cd8b990ca21adc3c5820f12b6251c014802709aa2b7426288671186195438d8b65024622240b08a8705ae0a4233acb9d1742138c4d082c5172a2d1c14a83fd04a919460128b95174200a45a383fd01c918260158ba109c6038c21d83928b272e7470a84870b2517d62da842e8b4724fc5cf45618ade06ba2a5c48710bd143679c88490d25128670e83af890e24ea08acf390d163d3c19f82f10d6503965ca87b110aa0ca2071c20f0a1a12841078ba5173e0fdc0158025004e00a40cf8b9b0a1a1e3c1db8b9d1742138c4b487a10f4607f45cb8b950e36038c5d084e3041e0f0419b82d7075d038e519865111de0b5c08a83370b7a039415380e3081a265a286cb9f03362e6401480250056083c14a881d09c22e945ce83f703fa2e942868b57174914365d084e3174225a45ca8a370dde0ff44798254899b0d9419e40f9972a048c07c44b994621332250cb9f11da1a5c320449f910e2d82246cb9f0d2a24aa241c0930eb111de56d879a8867008400f8019052a20740338b948817064c2e18b9a87df3b4449143d98ada157a14dc19703ad077621d850c82ff2b645ae8608828f29345d1410f910e043c0ee843b05362e8418684e311722b6c1c9894b173a120c5ab8a0905662e7c45c88871466252c323897516ae182c56d84e3087616d4084810d0ade1fc40a384b908ee07f40ab8a970b7605fc53e439397422e8c2b683f50fe50b9e00786cf02950a6e5d0829b172e077421d810f1466221c2da8001061a138c45c8adb12c6182c5ca83fd15162d5c2b78477053e) (ReplayFast.packedGroup 6 0xe7e79c8f50870719dc33d434da00619c21a2d003083d036e80180da867740143384325a00a107a18ad00501b50b9e5dc8b9a85ab125c5cb416382c62e6a015c06b00550a664c3820084eb09d45d2429194fe2e8a138c01b05a9089e0fb822684c3004c3be425f888a12720b5c16b173d01c60388ba2845710ec25c421789062e8a103ca55174106de00681b682f716a414c415b8bea2e9205ec943173901560ff817a806309dc2d0400b80162e94515878f0c1e2d5c4728a43174100ae08d833b141621ca005c02b05ce002c5ce85b503c230445d083fd060600c418d804302960e0c10c833d0d9e020c02a82f480632e8418183fd0b6a00c45cc405582b615bc146808704c208aa018c16b0f1617f456d888b017a28b4103402b973a00ac5cc805500622e820a2ca09082500c63a2831b09f20ff438d8145062a0324220858f068a00c202acb9d00562e6427c82e7001617f4504888b17420ff419680430706052c19e8bbb1446253c02a403189f20cb441082c9177500ae0158ba107fa0c0c018838b042e084c1a1870f0f8a0d341f2421780ba0b9c005802b000e2e841fe8303006217f456d888b040e28b429185e505ae128c19b803911c60d0a103c5fd09fe28245d087270e8e011c266891e806300ac5d083fd05ce183c5ce87190192032c447856f0abd00ae1738b9d001600ac21d81e080570b9c0058b9d17420ff44458a090bfa081c4a7838d06de085c018804304321b4c015833c8063002c1738207129e2824445836f042e2e841fe80310bfa09c4271825f04260d0c3e2802b0dbd09c600582e703c22e7212fc5fd1062122c56d8a09103a21b449384ff0a46127c43e871d05ae083452285bd0dc606440238933169619243b9825e842f0174173800b173a2e842fe883109162b6c188830d151e2aa410984a3124e148c16b88e2840f0b9c307820712ed06f65b081bd0419081e0fd8b9c83c317f4418848b00f202f60b5878b05d501e65d083fd17320cb427a8043066e0b5c0a584f91062148c4ad85f3058d01561b7802a80630b9c3078527173900ae56d805f126a245449784ff12721aca005c05d172e03145d083fd173a0a8c00584f9008613d401d8b15098a2a3c2e98219040e027c0418291041205a40ad839f04a202a4296853d08e1002e5cb8b9d05462e841fe80c503f600ac60888db0016110c29e804d111e2a3c26080390ba60ca43d8400b9d922e5c5d089bf1dba00ac71f8d3f0f7636bc12086a100ba0b9c5ce82170fa20fec4bc880d11663cb460888db0b6216ac7ec860f0a4e3ee42b781fb200a002c33c82a307fa03142ea8f571f4e15642c1803100ba15bc0fd860f0ab2236c5d083fd018a0b4c04983b3136209c42c5894d077602f2018cf1708721a2419f805514160784138811b064a0c8c7788a5b1e723d3c17888451f821ad43498fd109562b1c094804f006201e202acf2d03f62e5c1518edd0baa3d5c2098055014226c414887ad10ea143202acf2d03f6222c56d8b9705463b7406285d51eae104c2c580a1129a0a443d6850d0676098c02f897b00aa244a1ddc8af00aa11fa138c3fd03c2295c188847f1011015645f848a805701745cb8ba1173a085c7ec82e70c1e149c7dc81fb200a26fc69f87bb001636bc12086a10cf20a8c76e83fd1d9203142ea8f571e5a1f44015844308822a3c38d8133143a015401c85411e2e38fc1fa84c107f6143409287b0805734fc3dd8daf04821a843e88e15172e2e745d0805d042e3f64173860f0a4e40144df880d1d9204ac2ea8f5707b238fc1fd802b1c3a34b42d04217818a088c40f411595b62a8c528891280573e9c79688b31e2e10e4344833f1f723b7401582ab045a04c413884b5022905fe503884302fd02f62b782d301260eec4cc84930766085c05e88e70a2113560fd856f15311316062803b0e350b9e3968ba084e72e84169856d16fe13d426a87be84332e8427c838303e5075656e8aaa82d72074590405d80ba2e8450c85b70d91052e5d084f907061c3a0a4cafd131103be21c868a81332e845d1838116fe13d404481d506121efc0c9860280bb01742da816a80bb017421d816a80bb02645cb8ba107fa0c3407783a3141205240cb804309d60ce402e883115b61aec44586b7122a256c33e837d0be6074a0a4cba101de0e8c04c8b9702921e2c41886b682932e6440e809916422e5a077c16b17422e8c1c083fd0126131204cc16b013203bc0628b9d17420ff4186861100ba222c56d81e1122610ec0a588bb029107864fe855c81df05ac5d081e1173a0e2c54587fd06860b9c5cc8abb07fa1ba440e8be3042e086407741e197422e645af8b5481332e8c02e8ba103c22e84062809908ee2d6a0f0cba503c2259c1398b548c2325c41d1844f153d081616b84ae82c31a6442b8160829708140a545f18f362e921eccba507020f621ffcba105a60ffa286cfa70cfe22cc4bc8439141a3e9c49e8ac70a1917364a58be689d32e5c0958d3f0582173214cc4e9053115d63798a7682cf1dbc3bf8166899f1ed419e44c3943216da08ac93b0d02072421c811488b72b9456f4447957e1f2a217c9bb0c810f061848383808613d41648a4486eb0c445bf43359da63b94334432d89f22a3a16dcb9500860ff4164815b0e1e0952163cb99172a2e841fe8043151e1b1a133ce2b04ce)) (q (ReplayFast.packedGroup 6 0x2bbc358833b057a0c5425885968b3f1ccc19d82f105860af2233cec9110102264dc84830b42165c044441f8d4e1ccc19d82f1059a0b0e4dc85970629077679a841f05e226e40ee833b059a0c545098596848b0b0c3198ed304890b6e5d0815508ce0b6a130c00d04c102662cf80990361068e4cf87bb03450d167e98344864b3f4c19240799fa601e22cdcfd30b3516867e883248b2f3f4403c458f9f5e3ef22b4cfad0cdd0cee7ec833a869b3f641a643b392220eca2a0c687076514b648886888a3b1a1c344450d8d0e1a2a018c0310b9113be56285c889bf189c45a44cd852a1902099c3fd02650586433816084e3008c138426f84de213a16ec2dd17490cb61968ba4898b2d5c583425984b22e92128c25117490b961728b9e80772afc01d43c187822e820dbc021036d1306171849689730fec4008496890b13fc46640e5970203943a486dd11590fc6242828484bf0c0c1f8825e895318e431f423184620a1224fcba516ae286c596894b0e61121615582a111fd120652d84b305560a843b684a084ef167c13b86a1006217241fd84b314b608c4487447380623872223ca2b032110be504836e83ab28640ea442595ee107a207c9450f3d08d611a8636853f057c2b7806f053e1c8a1edc8d31e2d0f56336814487a31414327435d82ae0be21aaca0b0e050cd64ba8646865b1e8c4b2860685cb1e8432042dd8b6a10ec2af42d189de11bc23a80b709520822163c4df05ca0822154cacd14b90a960fe81fb0a510a7e573815d0bae11c2139ca29174109be5d084e3060a0b3c1ae862c84cf017c2f3425f881e0f9212ccb231475094e2128ba484a328ac5c68b85171e22b2119c0a112f508c615582a10ed908ae1fd81c91276099a10eca071481086619a8f2082d33f440b441eb95ca288445d81e195762aba0efcabb155507762588482838f1f6410e83bd0cbe19820d8c59f1671063e48b87d082d3120c4e7414b96362e820a0cba512ba28ac5a240d381b60af2051cfd9093d026625c827680f33f642cb40719176071a02ec1790c5500ee4f388270c45002e038800b128e1f4c06985b51742034c03881dd173a017401d807100f1017601d800b054a034c45d8071000e17f45008695128e11dc4188adb091609fc30a8a5d13c2279c4d0883503e2077c3b2403b81a62e74038805d001602645cb80c50546251c45d888b15b600ac01d8b97018a22ec151888b15b600ac4fe8947000e29245b08ba109c62a2c18683fd0146151c1038ae70b7900ee5cc8645149211dc02f803a81470a8c10d8169053e00a45b2825104a6147436780a3059211ca069c0710016034c5d0869507fa2e740a084f500860f0404c860f065a13e4279814b0ba60cf40f0836106361d141af81f30d9e020c59d816904322e74038800b01a62e840a084f507fa010c04c832d0ba607843a283c106361b3c0a584f903e6020c59d8169043621b434a894703d62dd44d0818f157e2ad441a81b106ae1ffa10cc2c70516268453982370be209641378bc483d705ac069414180e2002c06985fd14021a544a38b9910da05043c588ad16ce111c3e58ab5134227845008695128e20d40f8835703be1d94240860d12b5077e53282311761063e2fe8695128e28043c58b67115a2d943ab88830c1a256c245848112da0a620a0c0d302d62e62069c141172e034c062848f1739050600580d308ee26ec02f8b1707ea2e72069c00b00e2251c3e98b9d001601c40698141172e031416e85b9063608620a0cb97128e11dc45d805f018a292401dcba1008613d444589fd09f22e5c547803b162a0f041fe86310d9e0ce41e8869d16ee1ce2069cb99001613044fe8071173205045ce800b128e2e5c151887b01420e4411983630d7e1f2c25187710412086c1998afb1376034c2454189972e03143fb4141973220745cb800b00e2251c307847711162bec4dd8a1f03122e6440e89bb143e2bec51688bb15b6117c2178af3028215bc3d485590c922d940c78a868313298c0c48b5880e3002c03881df045610ec3ac41df80e2002c5188afa81332e943c784e080e301c45cc8ba3055a222c00589fd15b622ec48e809903d61a54152825f12ba1e3c5ab8a2b090a1e4458f81df0c86169a12fcb9d001601c45cc8ba307b20f6c5bf41eb8016026445d8adb111607ac4ae8b571456064454341eb80e22e6402e8b9d172e2e945d1856904e50266445800b117627f456d891d00e22e645d180990d2a0a94154895d0f1e2d5c1aa8a2b0cea12142708b1f03be2e745958b2504be24a432181eb17610aa60388b99173a2e8c00583d907b62dfa04cc88b001611dc02f807117322e8c02e8b97055225743c78b5706aa031427083d505a20ca4124809885532e5c5d28ba3173a15a402e8071173209ca04cc071173213cc154809884bf15b41c085b504be1e52038c07100161e3c417850712ba1a5c00b88f489731ebc5df4089862a0af203ecf3502622af2038cba500ba0ec40058ba307020fe402e856d17420b4c038808900fa12e2260c9dd118912e65d08adb117611fc22f881680fb0c441ed84bb0f7e1f2c03e889c893f0cec7e8849f059910a6504875b0851127e2cb8314893b1ac424184211f7110e67d68438892f3b2445944938cd63f3a176c2ed0d59120e42286ac887321147e1441f9e763d421d9cf390d35) (q (ReplayFast.packedGroup 6 0x2a3c696803102aa2e5c0c38ba1022a0c445cf800b1736092c56e847f08be116c314814105aa2e945478d2d0062055413e8f171b860b047d38d3f0b72267c76e8f57101a3b2471f85ef09de12841fd82a107de1ddc19184b310b2120c17882e100f21f647968f34830f010c06283fd051a1c8c2b788f7056a06a416789c108e900c65cf800b1b860b04188824b1736116c7d38ba108fe050431482d5174a2a3c69f85b9133e2e5c0958edd1eae20347648e3f173236bc2f7803109420fec15083ef0eee0ddc241833f1e5a370c2dc8daf00620fec76483ef17323b743bb83771c2a2e945d085e305a6238a08acb9f001634fc4cf8141172e03145d0862904960b541fe8f571b862e6c71f83e91e5a282c2ea8281030e2e845cf800b17360a04021888b15ba0e5408a894d03020cf41c888fd0666086c4ec418785b62e7c0bf842703aa286422d8ab70856061c3c6818104ba179c1c842db9f4e016c7dc827707f6063a13bcb7f1e2e2e8427a8db100862e7c005812b1dba20347648dc3173622cc4bc827716521ccc19f82f11372127419d82bd051a057c47b83150352165c0328ac68503222c5cf817f173220741ca8115129a1e340c0825d07220dac4d4805d8e520a0402e411589fe045216ac60f173d09565d084f504aa0b6c0f642779c7e34b413b42c396521c5c19f822b0d4e1ccc19d82f105860af2125c1410c522e845cf800b1736092c16a8b9f00162e6c5d086290282092c2da8b5512562e5a16acba50f1e0b542e28b9685ab2e7c2e68b5484970c341fe8b9f019a0f8c2da8ba512961f4a0a0c1410c52092c014cb9f00162e6c1768947091a2e5c56e8ba1137622ec44589fd13420ff423f8415018a277c1818189046e20cc08d89e713c21dc4104821b03e22e64021833d06ca0d4c48f82d50c2e00a20f8c8bb0c1207c421c424b973e002c5cd81410c5226ec4d081e5906622ec4dd894713fa29244ef81e513ce27843f781f10ff105065cf800b173612345cb8ba1028218b412542bb903a0e543194033804a00ca125c47700be2e845cf800b173612345cb8629018a092c3c381410876183c1e085b50d9e22ec52489fd11162e6c176894715ba0aec2e5896f134a2a1c24889ad0de6192c433876913be07bc1a8424b973e2e6440e800b173611dc30b89fd117618a44a381410c1e2e8431b830b0626134c367824a8c6f2e7c0058b9b17320e54086881d117611dc30b805f13fa2e8431489470282183c2468b97018618cc2da824b91162b745bb824b0e72231c2488a9b050118ce4f68a6d0d9d030e01c8025018518c618a82bc86472af477883230e450a0e55e8ef110e2263439184ad05050d3e5cb8ba107fa03141a783388c5b16d40cc423d973e08f4402410d973e109c50780ff021a1a5c582462b973e002c5cd81d508b60c445d3462994862e82313c2ef02d1187602f8838894f2e841fe80430606279224bcfa70d022ca425342e39f720e7a02ecae5066626ac30b805d1229077650589fd00a5028e78b83fb05c6125c59481c90e660bc420d8ac11366077410c862701450176097805c8a832e5c34a857687672e6c3c08a39076608dc2bc44258fea0cf2069c6510a82109406945fb8d321a5c43385fa8c232e6c3b186ca8873251c45d860906ae1fe21d7ce15173a10e41d745e39f4e370c5cd8b991b5e17bc1428ec90c21077678b83fb039208640ee44a7867e0e7e7d381c90c3901f678b84b30eee3c5c5d18733073e01f4253459b89ca057c5f58742847b1a5c34c823c88e734fc4cf8dc317360b04239879d1541163e5cb8a05166d124e5cd8add0c05107e7d385e308ba107a21cc99f1b862e6c5cc8daf0bde297c55043f18baa2162148c291149d0a8634288b305560a8447f8672835b1bfc3684169887205a40d643459dba2cd41f841f589fe2a320d6c58f0d620d140d682bc838f3c5c10c8f35038d06b606d859b1f9a189c2494041973201040fa81ac8c4f12c47d345b98346245a212c733084a17542dc456985e215a20e3cf17038d18967ab82f108360b32286c50d0a4e3ee2176c9ff14810b36176833b059a0c542cb8aef0a4e3ee22fdca670bf5188e516842a8b932e5c50481628b4f177c493459f8bbe13fa230c88b08c213fa0d9c739036515a620d850c884327f448043f19dba1474764877681470bc479a841b0fb21a9c57780a281a70cfc17880d282d33ee42b4842102d10dde70a8b9d0ca20fc42e4426d8a3a14b43bb837710e209b449d449183220aca1d9c4911735077e56e8a1903bd022632883b301120cfc78c86a70baa167a286c5a70a1907360e687928a1b3e9c03c44838baa1432069c9b90906034a216c2eb09fe10b2310c88b140e2d744cd461d8eee1ccc178834d13721f6424e8f3506762af4166822d062a12d42cb460d957a1832308cf1704323cd41cf82f100f2071e3088139038d01e621c849d067601e415e460d9e6a1f641a642199dba08621a6cfa70c19034e1a6859701a5184678b8ba30fb21cdc0e3cedd038d183621c849d06760b3403cc3150b2e01e42108fb90ea917d635485f48c07164461482868beb1a8c1c845f195ca24322f3c9ad1352216c43045c99d92137a044c651157a150421280888b733c6455e45b7897e09ec4e445a99f9a166a2a0cf2d0a81107e52d841e81130cfc17880888b4f) (ReplayFast.packedGroup 6 0xc64df8031172d01de016807f071e10ec5d0803b060a2e7c5cc881d00162e6c2d1839515ba0ff4608838100ee01fc5cf8ba100162e6c5cc802d09c600ec18283fd071e10ec1ca848d021a2e5c01982bb068602ac5b2852f01522e7c0058b9b091a2e5c01683d707960e3c56e803b042a04dc091806b023208dc02f89a113ae0b9a054c26f0a3605440b282d708e2058405489a1046e096c050883a81572e7c5cc802d103a168c608846880ef26fc5cb88410c0605ac495897f0c2207ec066832f111228b4199856316c6097c3b2836f072217d45b28aad01421d4403b8559064e21f443485790ace2a7431f80ab0b1a1e945f1407f805a0e045d1405d863a2e841828389070e05ec07086cf0b5e018201dc02d173e002c03f8b9700760e040618ba280772e845cf800b173601fc5cb83fd1082017401d8043174a1e3c27a89ef0b8a15c42f98ae30d1a1cec36285dd04aa2b5a03fc05d00762e7c016807f174a259c15787d306ea2e8a03fc07f1739030e0728b9a80ff34b4095805d005a2e7c0058b9b18220e3c1c08f2d17463c5c30785d502623cb47648b9f1742203471f800b1a5a06c46e1818f07f622cc2ea8b290c1e031470a812b00ba00ec0218b9b15ca3b745788427143212c435d8f57018634fc239822b120a1ccc3bb82f108360a3407c82cd0fb23cd455e807f1de624dc6d889af157616042f288f10cc504c60a08f5702622e7c307852682633ee40728fa71d922e7c4068e3f001606c46e1818f07f622cc594833f1c2a017476e8473045624143998777073e0bc4098860c81cb177c0724141973e26ec0f289a0822b0ac470a818f09720b0a02ecb9d005a2e7c02e8ba50f1e259c29440e58bfa1e22061c8310b4d01f62d4863080bb2e84016803b09d6251402e8ba10076010c24d405d80ba2e8c5cf800b173601f42fe882480fb01745d18b9f00fa183c5d2407d972e00b402e8ba30baa3c5c5cf800b17362e8401d84eb00862b941fe8c11061a031419c81dd00fa3d5c1f289f30832030c072888b11fa149c7dc8b9f00162e6c2f78fa71e5a3b245cf8ba1101a38fc0058d3f133e370c0c783fb11662ca419f8edd12f22e5c062803b09e60ff45cd8d2d0582128424087770e6604541788f3513721f643588755064a0af418a85a908ca12d4145830081cb2e8c3078b9e818700b46088ba1061a03141fe81dd007613ac0218339164e0b5c02e8ba3129e2e7c0058b9b15ca2aec3748b3f1116286447e829080fb00ec59382d700ba2e8c5cf800b17360e54210852302c22bca02ecba10076010c273403b973e002c0168b99007627bc5d2838117362e645d185fd104900ee5cf802d028200ec5d289670fa500ee0a08ec9173e203471f800b1b8636bc1268b9b173217bc5df89171a7e297c27783fb116600b401d8f5718220e047968f170baa2ca4061807d1f4e0cfc0728b9d005a00ec5d08b97018a30440ee805302822e7c00580c3071e222c5cd817f1732207423484c50b161ce417d89ad135214fc419805c81cb2e742ea8f2d17362e642f78dc31b5e09345df8a5f122e13bc1fd8edd075e1ddc259873305e20d343ec8f35157a04c429382e280fb030c0a0802d007617541c08f171d922e7c5d0880d1c7e002c6e18daf049a2e6c5cc85ef177e245c69f8a5f09de0fec4598f2d165230447ab838f172e04ac40e8edd09621f7c55d86e9119605c4696890f00fa0bc420d80e5173a38541668285038d03961998047167e03145d084e3061a077425486590e2a2d942348b9c81872e7c5cc881d0b4500ee0a080e502aa2e7c0058b9b005a2e645ce803b11760e3c5cb881d07ae0f2c23b83950842292402f811904361e34245829905ae01c409183d307960e2c6088ba107fa138c21d80c30d9e0d0c2b185bd0a36151c1bd852f0ace1b4409484c9049d086e44588bb173e2b94320860510ce147c52e87ef07bd05565cf800b173604345cc40e5973e002c5cd802d17322e840a08b9d007622ec40e8ae50f1e07ac1e7854f0a76141c598823d04ba114c11b88430d2e039452e838f17420ff41c083cb07a6274c08d83570c5e146a0a0cb9f005a2e8c1c28141174a1e3c294414197460e040164061863a2e842758043060a0e24202838710160bdc03086ff073a0e5c1af836104d605342684137826e04bc5cb812300d6046411b8266822b10ec1418ba080ff2af41188792805b00b45ce405b8dea28dc3ea402d973e002c5d0814107fa00b4181898917362e5c420824b13421a34348848b0b3e2e12018cb9f00162e6c42089a10d1a1a44245859f170900b65cf800b1736092c01685df173e21044d0897f0d1a188a016cb9f00162e6c125811500b60c443e58ba1097628b4018821b15ba11fc22f845b0c520b545d28a8f02aa010c58989a1046e2e5c0168ba1061e0f3413a402d851a1c8c2b7849b005a06a4167807f0dda1f8210dc72f13aa2c12018c05b1a5a00c202dce3f173e002c69f899f1b862e6c1258115031e0fec0a08b97018a2e8431482d507fa3d5c1f48f2d14161754445805b15ba2e7c40e83950bf21e34216405b9732016c5cf800b173626844218833084e075450c862b156e179c21582d7129a194c3c68a350bf20e943ed405b9f4e09dc02d8fb8822b18a42ea8ba1022a0c445cf800b1736092c56e847f08be116c31482d5174a)))) (q (q (ReplayFast.packedGroup 6 0x2b945cd406f8f42171201ec217173600dc5cb88410d2a093c01e858f0cda2b945cd861f140a210434a86fd113e26dc0c682b8807b2e54014828d042e2e6c01b8b97108200f44c6856f02be16fc0fe806f0bae129a01ecb9500520a342da824b09ca15bc279843b007a07f44c88753011e057c5ca828d03fa01bc3bc8081168e2e72047c5570786251426c8b9d0a122e845e985b6810302545d1820d04962e5426583171741015625f828d1726019a01ec217173600dc2e18b96806f00d412580370afe00f402a8b95174a00a41468b9d03f602045ca80c50f320c7402f847681030d0c3fe82270ab1015601a8ba5087600d45d280370afe16d42af8b9c807b00dc5ca857f006a2e942da80c5049e02840cd89450102135c2af8b9c806f2e545f28035174a0a342da80c5041a093c125821717362e845e984eb07fa010c47b803706720ca401e831d0c5a2a7c4a28054807b00a4146803d13a22e743d981fb0a2500f64fe88cf12ae062c4c98878806f10245d04035806a02cc0548b95041a093c01b83c70b6616b45ce808f17ce0a340af88db093e2d5c0f280af007a082405e823d0aa2029a05ec1af12a61bbc0c18a3106d205341078146815f098c04681c6807b00f409282b4814f15fc5ca80c504b6010c5d0408f972a00d45ce88db0dfe0f0201bcb9d006e00d45ca88db0892085c5cd8b9517420f040cc81f30dfe224423b4037972a02cc10b8b9b16ae00dc5ab80b3041a023a01bc42115ca2c9c16b83c5145603e201ac0b3015208343e98b9502be139414680c5041a093c050824b042e2e6c5ce80f3014e28c405785eb0dfe00dc3cc803508c62b740da805f0ece193432b8177046e02f45b285510dde07940d740a7972a092c10680c501660f0c5ce815f11c203cc0fc84e5051a2e841e080430dfe23dc0da884b014e1d0c2bf87cc811f13840e7808e83f32e5414680b301520314106824f165a2f9411289950f7103ce5ca80c507862e7414681f9010e2f544e181e481672e74059853b128a0f0c5ca8029051a03141258ba109d6010c47b8ba100860a3408587e881672e74059843b172a031401480770ade0a340fd8253021606bc194803d01e502ce0598b9500520a3404989e3173902ce5ca828d0b6a02a4062820d049e092c10b8b9b165a2f94112818b132626c44c7823103061e845878b9d04a621d41f689b701662e8420b89df0d3a1ae2118c28d165a08944ca8ab281532e545d180a900520e041188b9c81532e54062828d17460fe40498bd5173a083413580a904ce0972135cba3172a0a3404989e3173909765ca828d03ca13dc12e820884cf1e3c5978ad2841b2e544ae8029173a08344a38ba2841b08345d2425d8df61484138425b8e86057c14688f705a212b43d8425582be2382127c24f174a25745ab883a811f2e543c7828d03fa07940d7836280ab023c02a424f849e16d4262424f849e258441d424f842e2e745cd8255049e2e7212acb97140214ac02e8a01042e2e6c4ae899b0b8622241fb420d83f60a342da87130ae61bec10684d684a72e541fe8ba0849f2e540148231128e20ea118c0c5051a2e8c11883f917ad092e1868ba08157032c055423d83fa07ec569423197460fe45344217973a085c0fd8b7b174908ae36d811f1181085e0058b95042e057c470856f0afe2e8c4a387cc844b260c1d3421f84c602345cb82a3013a16944d8851482e305c45d2421b8032007c0108066842f2e54005828d03ca057c272829b035d08365d28087071a03240408225047214c20f2cb9517a5073e51586ee83972e54518843b0bd62e940fc8b5712ba2d1457041bf89ca057c1468319004a06fc18d803708c6032c5cb8b9b036a1e64420861c838f176c10f857f03fa18020ddc0b5042d06c65d083fd03e61efc01c85d2833f16141ee84a3157627141678ba082bb128c0ae8ba0831f252c411417b92ba2e920b8c95d111905ae27183aa82cb2b945544073875a1dac03981ce82c30c44181879682bb0c0c3b8415583961e0410686f30c6905462618b98828f0f040f941418612110415f413788b20cda03fc07f02ba11c2098cb9d0b1223a2086c253173903e65d2896b0f46181a070cb9d090e38546ff87bb018e1dd407040f58fa212e2005c00b1729039614a83ce81c3090416c40c397460b2c0a340b784021a3c53d40ab8642067c02540a9811a048c07a40a58ade2b2a03fc0a517e501f65d183f9042d01de4c680b70375002e0058b9e80c310ec4bb405d8ade0b72016c9b9005900ee5cc828d00861c02018c5af0a121072016c5a10eaa01f2014cb9f005a00c40148b9c80632e943c789670a5100a65d0803b005a00a44df838100c22e7c0168029174200ec4df8b9700162e6c1c5838d18220c0c1fe8031008613ac19c805d019a24aa030cba3173e002c5cb85fd173624ac348848b0b3e2e1202ec30307ca0d2c1a4878709ae2b22014c031007600a45cf800b173612345cb802d006200ec02e8ba30c1e0182014c029055a00ea014c029174501865cb831d07161b3c03b405d863a0e241c3817b09ae1b3c030850900b901de21d8ba1060a13d45cb804318220e341c584f3128a2b242b184db0a1204a41a7403180762e8403b803117322e7c0058b9b00ee077c40e839515ba17ec2fc878d16e222b425187a700762e8418180290725) (q (ReplayFast.packedGroup 6 0x2e82045cb9b172e21045758a1b16ae2a142e4401197460e045ca83f9012200340298a1b173e005c2da8b5701162e540298ba30b6a02441c0800f0021022e5cd83e715d62a1403e8b55174101f65cd8b971082058a008cb9517460e04005807d0ae607ec11180c3098e11ac38781f3094a08e4045400f801e00441908682812325745ab802503f62e7c5ca80531436005c115811f17460fe41c08573012627c438583f701ca00945ca8ba3012615cc1fc8381075a27c405a82d7111607ec01e8b99107a12bc05886d7099a02441b887f881cb2e5c06280e480e71f8c03940e59746024c5cf80b1099a01ca058c4b70fc5014e0298b97173e02c45cd884101ca008400c8b95002e07ec2b7808d0cb60a5421988a109a902c62da8b9f002e014c5cb80e5001615bc0fd8021172a00640d7843b17420ec41d188310162133203bc00b0ade07ec21d8b95051a139403b815f05361f9a072c053172e00345ab843b172a2e8401483b109c60c341fe894b0ade042c28d82cf0412000c2238822812b2e545cc828d0b35014e0fd8b950b6a03145d080290762252c02983b112962e5401480c503f627f4053405380a6282c0534041871a236a01aca2b176d00960148b94801b2e7c5ca800d0632140c2c484450b6a025431d80c5082a2e8c0d08b9b006a2e6407c802903f615bc5f48b47004a0624072834300ae0464091804081f3025400685b5172a262c5d040e582e6023c13182c6806b2e7c5ca8319088a16d401a84e5081e1c7a04ac5b5001a0c64222809509ca1e7c4a2864e812b2e5c5cc89ef173e005c00683190b6a11145cc8b950ade07ec5a38b9f172e18645d181a11736210432d843300832e841fe826e804b2e7c5ca83c3076e10cc137400d973e03e45ca8b9b001a03140668b97108200941348b9b173e187c572873f0b8a2f6c3908b0f0f461212012cb95001a032c2da8b9908921fc2006c1fb001a2e7c07c8b95173616d40128b970c3e2e84014830d07fa0f8c29d8041001a2e8418685b501f22e541fe83e311d618645d18025172e2e7c5cd80f30c3e21044a58ae50e7e17c45b48333031e2c345808b0b034a0ae407287210d1a121410984990b2a00e404a84e3095101065cc8bd309d62514572873f00821f9a037c1d90bc20802012c025002e2e7a012c02503f62e542c484450b6a2e64224874d11d60e340ac4025804a05cc0b68805173e14040068b950b6a2e8418680f300a62d541a389f311d614ec107803901622e8413283fd03f60ae4266823701021ec40338105024e06c412b84dd175d009628081fb172a16244088ba1061a0ff4132850e801b03e45ca858903f600340b98025102214045d0830d07fa0994287402597362bac037400d801a16d43f8400d83f6162422285b50e9a03e45cd803d173200340f58024801b03e45ca8029173e00cc5d08039078614ec06583210022083c0068b9b03f62b94535806f00be01242808b7907ee0ae426681310bd20ad411b8067024e040c12b8517036103e62da83d1174103ce5ca800d0026032424c406f973e2e5c5cd88410d2a20b42df806f0f4626da05ecba51746048438940bb974a02ec02e8b9c81772e944fe8951071a0e2c1eb83d30b6a2e8421d84e311761364445870d00be1af40f18b9c813f2e5c2b2897280672e740198695173d00ce06689d713b600cc0fe8b970052027c05340b1821e0fda053c43b0b6a2e840538ba109c60ff4186856f08760b3c2e985bd007202c405d847902ae0d0c46d88a2814f0ff4040872d0ade042c25f83290412023c3d88875007226c42c585ba813f00cc5cb8b9f0d3207f44ed89dd13ae033401e8b99174a0fdc00080a717360a8c05e8007110a087c5d0830d09c62a2c0f188db013e0f2c3d6811700be246c06083fd01020822060cba1059e0dcc2de40bd97362e5c0008ba3019e078c5458ba0814f2e5c05380cd017a0ff45d040bd81022e82053c0a707fa2e82053cb97173e1a640198ba507ee00a4403818503fa276c4ee89d7019a00f45cc80a7097e2d5c426836911121bbc5a384a506521ec40d387630ebe06ca053cb9f0d3200cc5d283f713b627744eb80a716062bfc426888905ae02a4059c7bd02022692053c033173e1a640c289db014d02be5cb8b490252104408c40a7974a0da4455409787ee2e92019c097173e1a6447680330b6a131204bc697173d023e0fb8096810304944144033974202bc4ed8b9f0d2e1a6404785b50d2a2e5c01e8b9913ba020458e8ba3000e2e6c572843703c2128c0198a9f042608144714081973e276c34b8699011e02bc05389dd13ae02f45cf89db0d2e1a6404780af014e2b6c4ed89dd13ae00f45cc86eb010202ca05ecb9b15ca02cc2da810c8167222c2484081887615bc34a8b97151616d4282808112ee292c10580fc815f219c5cf40818d2a2e5c06683fd13ea0202054c3351349029e4ed8b9f0d2e1a6400b808f91322e92040c919018205aa01ecb9f006f00f401b84fd01022e545d083fd11b200a45e9803d006e2e740fe87e70afe05c201bcb9500520a345d0824b07fa020446c8bd3042e2e6c01b8b97108206fc1e085bf03fa2e744e181cb0452021c59d81ad03e5020610b8b9b006e2e5c42086950102023c0408037172e085c5cd861f1082156a047c8bb172e187c502886b122606e40be4081842e) (ReplayFast.packedGroup 6 0xf22053c36d174902863d18ba48137286c5d2409194422e92030c00d0aad0156006830680931e845d24037973a2e942da8b9f009200dc0798bd30052020c44580610122026c050844d09ae04cc055853700a902865d28049173a16d4041888b00c2024404d830d00ee286427583fd00860ce45e98b9f006e00a413287130aca1fcc5d1850b0b6e02841c583430e1e1b4c05583eb0382070c02a852f048d02865ce8ba50aaa0354209829d0465026e22786f681232e5c27583fd061a00a45e98b9b15d6187c48a85450ade0152030c5b5173a13ac1fe830d173e00dc014828d17a6099406283e5083216dc4c84049973a02445d285b5010600a45cf8049006602ec4a38577018a029a024cba508762e94030838b071e16d4079888b173a02440418b990052099418683fd0ade138c26283c9168e23544d287390b0e26ac4d8850f011e0d0c38781b100922e941a1820f01422b6c5cc85b5173e2ab433689510dbe122c19881c312f501265cb8a8b10ea0ca429f8209046e01241244061974a16d4030409197322e942da8ba307621c4c1c0844d089e2d7c099406180c22e92041ca0909f60772036cabd00a501165ca8b9909ea057c0c3400992962e84036830d001a2e541fe8a2b114e026c5ce8009172e03145ab849f0dde020c21f8157011e11c4131850f07ba10640228206810700345ca80a900da0c3427185290122127c7d38b9d1456229c02d87cd0baa38fc2438dff1c2a02b46e180091a7e068c38b893b172e03140958ec90e820ac43ba83fb11662e6c2f783fd1eae3cb40588f1709662ca469689d90e660cfc1608daf05e2164c15b82450f26199404140b192fa0d542e84009815a01b418684e300122e6c4208add1456003412c8b950f6e27a430f876101622abc39087290f5627ec443860b0fd628fc48f40b19736167c45c87a30fa902b605887d71b8a01b40038adb1dba3b24054800d172a3d5c5ce8a2b114e121c6ff8e151c7e3cb45ab85d5093e0cb402d82a50a52222c3778fa7016a1e846d784ff0f1209341798b971a7e031c3e887170972031415180e1127600ac4bc8777068a24f40568651067e3c5c3998abd05e23cd43ec816905de198452982df0b2502c6036800715b63b740068a2b114e2e745ca8ec90e8202a47ab84871bfe09640048e151c7e0ac43ba83fb116625e429481fd0f461e840fa84ff1f4e2abc55f80b51b5e03445158adb001a002405885290f461e8427f8aaf157e0aa412c86d5176227ec06640d1972e34fc06282a30346297c796871716ae175402d888b12761bbc0158777068a24f40568651067e3c5c3998abd05e23cd43ec816905de198452989b30b261f0424a89f7056503361ab8702816b0c341fe84e3051a065c02181d304521fa2058c00d0a5201b40038adb015238fc3d187a103ea13fc0588edd1d92003451588a71bfe0ac43ba83fb12f22e543a088b315b62e747ab8e1516ae016c44580b50d560e8205ac00d114e1bbc2ea8f2d05463e9c0668ec9090e37fc69f802b034624f438b852d12760cfc3bb86510e660bc40568f17157a3cd43ec816905de198452989b31a5a13a2058cb9703b2221c3528b5713f102b618684e3019e15f413940a9945600345ab87cd065a13845c788ad16ae27f4445811f01520fda004c06d001a28ac5ca8b510a8600240368007043a2e6a004c94b16a228ac5d087a10f4613fc0fe8ad900122e7404d83fd061a143c1ac8621140e222c11b80a105fa1242048cba1041e00e41fb84571489020e330862680db00345158adb154622fc45c83f716ae150a02dcb9d14562e545ab894b054a1bbc5a34035827204fc2ba400d801a2e8200bc343010607ca006c00d173e005c58787a30f420baa00bcb95005202b45ca80b10ade016c00b86c9145600d40068b9507fa1524048806d0f0622bc03f89b4816302b45cf800d172a005c364856f07fa031406580c90d3e2e745cb888f03f610cc51580b1172a21fc39640b1855e22bc45f88b90a360b243878213085102b60068311055d016e01a8b9507fa154c10181ff0a9a2a2200bc00d172a02b4046805b006a2e7c5cd856f01220ff4515801709762e742e281fb168e2e5c06289190a92067c03340ad80b62e7c5cd856f01222e541fe80ad1456005c2f68b9d0b8a17e40fd8b47172e200c21980c50a2201040ab81b0815b016c5cd80ad06120b242208b9f0ade2e541fe8a2b002e17b45ce85f90a3607ec21940ad801a077a02dcb9b01222e545cc80b101a22e6c0588b9909ea057c0068b95014a02440d580b506221efc056821300b6061c5cb40b5816a2e72068c83f014a15bc4078594816b2e540468b99008602440af84f5035215bc1fe81fb168e212a058cb951732010c048815f09ea06a42b783fd144217745ce81fb168e08a44254091973e02445cf8295002e0b92048c0910f46005c2664091801a2e22045c667135e2cf2029cf2d0baa2ae201ac00d14562562008c1bb075900365ce800d173e00445cc8053165a2aec1218034801b02440068ba10b6a02445cb8053002210ec596894b173e08ec0878b571062235a006cb9f00a6003400b808a8123014c0068a1b0122154c4a280b5016205dc0b787fb173502d6048838d11d62e545ab805300222cb44a58b9f068604ec107810f11ad02c621d80d0812302445ca85b516aa))) (q (ReplayFast.packedGroup 6 0x212a04bc2ab045a1f9a036cf1700d9003649e800c804b22cc1f7877709be147401240958126101407d40719732065c04a406f80de2e5a033cb9d1c2a152a011c0711736002c5d18b9507f2008c2bd8b9d00ce2e84169809702ae023c0528311020902960528895115d0296508846c812f2e8c5ca8ba100ce1e140a58895115d01c65d18b951742101416986c3173a1ef4572806711f600a42bd8ba105a6101444a84bb054a2e0402c89250b7a11ec1ae8538804b0cfc012406997460dfc061406782122e8200ac1f70029008e01184c31731009646880da80472e8c0148b95051a024c4f18b9c800300040118ba30702290c5d0402380462e640008011008e281445d8025007a251c14a885113be0b145cd89e113ce20d442380bb03e1008e0088001004a12fc0fd828d1321004600080891736004405d8071174202ec4fe89471176008c50c86c915b61f2c445806900ce0eec0ae891d02a60302008c011000102265d08089012e2f4c5af8b98812f02241fe809680232e8c049857307020fe4008409789c6000421d82cf0ade0084186851a811322ec0008bb30846128c5d082cf0112238c0a940898ade108c2518ae508be008416783fd0a3501ae0ab8235011d01a63e584a315760b3c471406188fe238a02ac0930ae607ec1da83b90736018402a80ed01ce2d22023c047000200945cb81fb0ade00f45a3829504120b1411b80c500d5011e000802503f615bc01e8b47052a0824162823708ee017c1fa403d83f6158200aca250a410006270803d002a00040818096802b2e545d08029003a13845ce81fd02f602945ca8ba1005200742708b9d03fa05ec053802909c22e745ca8ba1003a12fc0fe89fd02f616642ed82950cb608dc05888bb172a2e8401484e1173a07f44fe817b13be16642ed82950cb608dc00e80a10092101c080801505fa088c0238069011102c6093888b02ee0d9c5d240a784122d1c2bf87cc814b2e6c0528851035e15fc3e6403d91762e545d0803d173227f40bd89df080e0b3c004888b06b602ca052cb95174200a42708b9d003a07f40bd80a5046e196c14a81af0afe1f32052c02909c22e745ca8ba1003a00f45cc81fd00122e5c0628ba3148611ec1e5811b0411022638787b0807b22ec01e8104803b0d8c00d4015973a05d40bd89fd003e00843f08121172e221400a401b972a00741fe80a50036002404440a59746024c01f80f107ae290a044c01b172a00740448b9707fa00fc5cc86cd014a012436485c0814b2e640d583c1081502261fe830080372e745ca83fd03f600dc00e801b13fa22ec0848947060215042ec8b970d922d7c0338710803b2e544fe88bb052a0b1400e8b9710a220d4423828d17362e6404480bb0c1204244a3827f06a211dc44589ad16961abc4d34089972a0a345cc803f001204342738ba2803b007400d8b95007e0ca45e583fd018a03da03bcb95051a02940af883f03f601dc0c9845f03ae0a7a033c02503f615bc34b821111162e5456d88bb07fa117c23f80ab16ca162c209883d1362060c5cb8875099a019c5d0838b0281019e1808067059e238c0d8404597360bb4379888b04a22e4445d8a311432192c5da89df008a278439480e516962a4453a400f8b6a2e5413085b5172a0e042b9800f0161001e5ca80bb173e16d45d0830d07fa03cc00383e30196135c05e83a3006e07ec5ce4007972a02ec2da80f3173e0e045d18b9d03f600dc00383a317320c6c26b407d82c22e6c57580ff020e222c3338a0913f2029c5cf8aed00fa29842da842a80e701cc1d4400d81a6003404440b7852e043a00ac9b7016d004e0098015071a04ca0b4c40d02d101fe03f8b94810302045ca416d8c062e6a0b2c431112900de01b8b94808301045ca4031854e00c20a9ca8f172904263968b94815b07ec0068564810b0e3c47d407d973a07ec5cd88410d22058409e8ba115d62e5403e8037010a251c2e74085937e172203ecb9b15d62bb40b0812f027201f45028b9114c2251c3b2407d821203fc083872709fe2e5430d8b9b10820cac5ce8aeb15da1a440b0813d042a04bc09c8ba1041e01f408380ff09fe2e545d0861b16ca298453785e509461c940b68819010a02b40b1842e80fb059403e8b95008e2e841fe84a30e4a2e641468153035207b442583030f8501f654783430b8e2194505807c82cb041c07f84ff03f60594518856f17b2208a0b6cba107fa083c5478343138e14620b0c161173d05ae5d080c1084905865d08b9b021203fc0838841172a13fc39383fd008e2824490878902c20d9419e416989e20a4c2b5413181ba0a2414984ce81b71a9c098859701b60af20b1c38f11f5056e6e28b9b00161cd20a6cdc51736002c6ff82b0805300a45ca40db81b6003418a4037801a00da004c0091749016e02d8ba4817b003405e40bb801a02ea04fc00d013d00b6006802c80bb003402e4115801a04520a3c00d092d028e00680a2828700342b4413b801a107a098c00d067501e60068078825700343124129801a1432093c893174904861b38ba4823f00341ec4117801a056a087c703174904365c38ba4820b0abc5d24103823e2e92080c9eb174903f60068ae881f3003458c40e5801a149a06ac00d0e250346006896e819b00344a040b5801a11a2058c00d114902b60068142815700342ac40a9801a) (q (ReplayFast.packedGroup 6 0x225c44a86ee803f225c1ad88a9093e2e5400d8b9902be1394017846f010e00ec5d0401d811a00ba008cba1172a26ec00e89bb003e00445ce401f805200fc2b78b9502162e72008c00d172a004410440198baa03ba006c03f008636bc00f8d3f04822e545cb8123049a2e641de802100322e7450a809d1c7e0fec11f80411eae03140068b9b1b8a002c24782a3023a297c6ff803d1dba3cb412b841108320394033828905262ebc2328fb903d2130c2c98ec91f4e0092020c01f004200645ca89bb008d007e01f80290ade2e8400d8b9b00862e6410a8023172a2e74072826303f6023c2198b7302a6007c2518017014e20c45b28adb07aa222c504848b116206440de84ff031a2c8200fcba1173a00a4131856f172a023c0a981fb02222dcc0208293051202341fe8021003e008c5f1833d008a13b422a80ab0b06161c5a480df028a04d442e4045972a2e84014801b173a098c2b7808f02a62dcc5cd8023002e029c41883d509161612021cb9d172a00a4146808d1742008400c83c11386148406587c6808307ec10d403f9742006c5cd8023172a0024364402f82be0a3446f80be803700a40068b9700b62e745ca81fb0ade042c5d083fd005e008c00d800d172e01f402d8b9f0bbe2b74561861f108218440b68b9d03f60ccc4458a0905fe11f4037858b13460dbc53088b90ef60eca017cb99051a08a40af84a709ea010c0d4884b06221f0a006cb9f007e010400680230baa3cb41888f5700b638fc5ca80c51f4e006c6e18e15173a2e847648029137e2c4c0a98dff1dba1f0c2218157090e15bc07282b11a7e01fc05584a5175a3ee44cf8263047208bc1fd806701ea24f44bc83450eee0cfc328873305e226e406d8ac7024a00bc2258a0b00be0712020c01b00b62e7456e8023172a26ec45d800108be000c0fd856f128e02ac5b2883b0ff20ccc4c78045174100360068b9902be2e54146805b0ade2e740fd8ba107fa010c27a80290ba606a403287e6801b2e7401f805b01ca3ee4020856f03f63d5c71f8b95018a3e9c00d8dc31c2a2b740118ba11d9200a41fe89bf0e8237fc76e82b11e5a1dd42ea817f111615741fd88b312f2012c60885b10b560fa4006801b173a2b74011884107322b0c48688310226184417f8333016d003669f899f0e2e019c1368777001a2d8429a8b690ec6185c46e88fd117e1be411b8833122a0cf417f80b702f224c402189ad0e521492006c33f004617547968b9d172a016c014810b1742013c00d8b9d15ba2e5409c8591050e117402f823707ea0032027c7c9009e19444a6873307760bc40a189b900a6036c55e83db0969013e01185d51e5a2e54014810b17420ccc3e4858b0ca202ac399804d111e050c395806c80973b2402d8b95174226fc76e8e3f0036370c0148dff05621dd41fd89790e8222cc1fe80c50aba222c01185d51e5a2e7401f80e51f723d5c7d38add07c627cc1f28a1d010a106478b8b29067e012c4cf8d3f108224341b786110275012e02d8ba1172a05a400d8dc3005237fc158877507f63b747648741173a07ec7d38067022a051c7e48fcb08ca04bc1748488807f016c5ca8bb317420ff4062803f111615740ef8b9517420ff402d8029007e006c5ce81fb09622e64146828f0086012c2d881d509460ce413d899080972e545d083fd018a00a45cc8043051a23dc6d8824d004617547968ec9137e3b7471f8dc31bfe0ac43ba83fb12f21d044598b9d03f63d5c1f18a1d010a3c5c594856f012e296c399812b00a62af43bb8067133e2efc69f836f0b3900fe50c84ba806b2e8418183fd002605a40fd888f01fa02a41a18587011e09e432e833d04be037406b870880572e8400581fb051a13e407c83c109ea06c40a980cb032a012c0d7401b814a2e7c5d0805b173a07ec56e8b950ade1b2407283fd003600ac18888b9117e00d41888b9d014a016c0118b9f15ba2e545b2888b02fe11844a683d5172e03142ae84130b16060c0c089a9135a0ae4320874b0e9e206c3b481ef122900d6055804d001615bc5ce81fb0156110c220870f14622e841fe80e502161b24445855d006a110c220870f17420ff4005856f03f6084444781b100721f145228459094a12fc03187b0806b080437c8955006a2e84420874f172e2454383854702d500d601a861f172e010438381b10102082201acba1122a1d7401a81d106fa1e0410a816a8057016c5ce800b03f602945cf8ba10ade2e54364801b1eae008c0728fb903be3e9c0858e3f1d923b746ff8e15090e0e0c56e87a708fe02ac03b85870b0636bc796824d0baa1f0c44580c7172e34fc3ba82a3018a0384120802b098225e4033893d0a5a1ddc19f86510e660bc40a189b900a6036c55e84ab158e3c5c01f8125009e024c06a809501d602ba00dcb9d172a26ec00d8000814b016c2b78b9d03f62e545d080a500b6008c5ca84a3077611fc0268bb5120e240c05589bf16ca27345cb40a58606005e5d083fd06c62e74005856f021607ec3b880a5167612fc144829316e6023c05385870b0629cc09885bd0f8a0b2400b40a7974215bc5ce81fb015606dc447845910a502963b883630079016e0118895014a016c0fe835b0a8502960118b95173e00241468b9880b72e845ca83fd00462e7c0048ba1172a2e6402184f50052057c0d48895170a0c445ce822900b6) (ReplayFast.packedGroup 6 0x8017000500065cf802b00022e6c0038b9f173a000c0148b95001a009c004801b054a1bbc0024007973e000c0048b98800b007c2fb843d087e0562000c003173e00245ce8029172a000c5cf8b990042002c000802e80072e545d1802300062e84186802509c60b4c3c2892480072e845ca8ba30062024c0098b9f000a00b45cd8ae5000e2e5c420800f0032084c00180110029004e4678b98800f2e745ca80231746033c00381f7063e0fe401a8521174200e43f24007973a2e5401480231746033c003831f006a15ec5a381f317422e540188ba301260fe401c82d30066226a003cba30046084c01b8029174600745cc80070026195201bc025174100462bf8010805b2e74011802d1741004e5cf8027002500c65ca8b9f018a2e5c018884117362e545ce80cb0192008c01a81e280632e5401488371746024c01a8030802b2e7c5ca8b9d00522e8c04983fd15c62c8425e82950072005417c8072806b01a45ca400f801e079a00ecb9504aa2e72005cb9d172a002c5cc801d00e100ce5ca8ba3080a024c011857b09c601d41a04031972a1c3c57181fd044100b65ca84e317460ffc40a8b94804b055c21f87dc8003000401240218002008200fc001003d00ae000803e804f00041ad40098002002200dc0011129006600081f51749005e000849e802700041964011800217fa007c001014100360008896800f000404d400580020242001c049000300a42b78b9f172a2e840008011000626fc5cb830307fa00340118b9d03f6042c17a801b0f8a2e6c59d801702ba13b401a8585077630441ea816480072e7400080230baa00ec78b8f2d000e056c71f814d00521dd41fd84c1165237fc6e2809900ce07243998b9f00223d5c178841b000607ec76e8b95001e000401185d500763c5c796800702b638fc0a680290eea0fec2608b291bfe371404c806703921ccc5cf80111eae0bc420d8e15090e001402982191366130c0ed400f9f4e15bc03c800f00a6119a007c00d127a2e84014807f012e0542003c001003500165cf800100223d5c17881288007000400d8dc50132000400d8b9517422e6c3648edd00022e7c7648e3f005237fc00d814d0fa20fec4bc80f5000614cc5ca8ba107fa2b6c51881fb00763c5c0088f57001a008c53c8fa70976013421a8b471f7224f452d8019067e001406d89b905e20fc455e877700cd00162288059158d000e5ca8001173e2e841fe8e3f1d92006c0ad8403029a371456d802903f6121c01d8f171bfe3b740088f57001a008c0098005000e003c6d78435111e110c2208c17168e000c7dc830f0f8a04cc7968d3d1412151c0b185d5111638543ba80e10346297c48a836f00ce18540b380a3028d003e0008b9f17422e54008801300362e6c60b802a800f00045d08b9500361b245cd400580522e5c001cb95018a2e845cf80010022004c1fe888f182e05a418780390f8a0f9420c827b16e6115409b400180022e740fd8037174100062b78029000e3e9c01883811746175478b8163000200f46e180271b5e09345cd8b990bde2efc48b800f1eae3cb45ce80050b6a38fc5cf8b951bfe2dcc05a80cd098a20043e884bf045e08e47dc83fb00060624033868116520cfc0198d3d14be164c0e4873305e200b4029804106662bac486402d9f4e26e4358802d01161172019c0c5082a0142003c001172a001c5cb89bf1741001e0138001007a2e6c5cc8b9f0062058c1c08841174600cc09c813d1412001a019cb9f004e00c40b183811732000401e8b9b1082184c0148ba3001e2e742da8b950ade13145b98033110500c602e8b9c804f00c45ce894500b9003e014800106322e740fd800f174600c403d80050b6a2e5421d84c50ade0174517815f07160d0c5cc870f004e01145ce805d07160e3421d81fb00020c640078ba30b6a28bc01e8b9b173e2e5420a83bf172e210456e8042808b0f940238001007a2e6c5cf88410c26124c0224047972e03a408c404597460ccc3b2890b08f901065ce85b5172a073476380830b1500f618c8031173a2e7c31e8ba303f6003a019c13f0dca0552000cb95173a00cc5cf8363000100c621d8031173a07ec01b8ba0806300a40208031173e0c6401e8ba30b6a06845cd884115ba2e745ca81fb0ade02d402e8a2f071a0e2c0358043898a1c3c0ac88c902da2962020cb9507fa2e82018c319173a00142da8b9f172a2e5c0c480c50082011c1f9819d0292100426d803080832e5c20a8b95018a0c642da803307c20fcc0a4840109b600c62da8b9d015a2e5c0188415172a03140218189000a0102021c1fb173901065d7809f025a015c104814f068500f608b8b9c800f184c45e40059742010c0038b9b15d6222c2da8b951742020c01d8ba3007a00145cf89bf172e01044a48bd306de2ab45cc4043806e07ec5ce404197362bac5cb88410bbe07642e4403d972a02ec5ce8b9f17362e54019808880772e7c01e8ba1004600ec5ce403d822e2e7201dcb9505a607ec08b800d0022006c01d8b9b0b6216ac36484c3007a0c440308152807b2e542b68029021607ec20280930702038c01e80b901b209ec1048b7311a60de422a8b490b0602aa01ecb950ada00a408582d3040e16f410484ed009a015201dc381023e03440098443088214f45de4025972a021c01f843f087a00240ac402186b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000809000004004001000000000000020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000809000004004001000000000000020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000809000004004001000000000000020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 156, 170, 182, 204, 207, 215, 231, 235, 250] 0x400088000809000004004001000000000000020084000000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
