import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x640a813024043084)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe7dc8250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x16625449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x17a2744d81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x110197) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124898)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8569236)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12b826)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f636c5d89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1942682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdb5af24a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12c8a8)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x1c629c51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b724c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe95cb252)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be35c678c7)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc037e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd95ab248)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x13a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba56d236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf15db256)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc6d8623e)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12781e)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6565234)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x79072)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf55e3258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32855) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12689c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10f195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x116a2b)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb155b2b4)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x129822)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120890)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17a2844e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf37c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd85a9248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xf05d9256)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe0dba24c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c437831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c718c7)) (.fork (leaf 0x15e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf45e1258)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdfdb824c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10a16f) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe45c1380)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12581a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbc5712e0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf25dd256)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc758730c)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe25bd24e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1942a845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd65a5348)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x13623c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b806)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc05792f0)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12d82a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4768d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd0d9a244)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe7dc838e)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x120810)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba354668c5)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1181f5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe35bf24e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb8d6a236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4d62234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a824)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x6604c)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14227c4e89b)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b736c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd259d338)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b875) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c678c7)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbbd702de)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c72869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12789e)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4346)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da394718c5)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6d66234)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbfd782ee)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf5de4258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5382f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748b1)) (.fork (leaf 0x115195) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1298a2)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe3dc024e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1822c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd8daa248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf0dda256)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc658523e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec578ab)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe0dba372)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c434831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7506a)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf4de2258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4581300)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec4f89b)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb836e)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e29c4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11a804)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x128820)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c457831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12589a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbcd722e2)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4f01e)) (.fork (leaf 0x14227c4c821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12c828)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe2dbe24e)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc29833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124818)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe75c738c)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27b2267c62311b21832266c65d152a195a265c11902360ad2264ca530d49131e3fa87f9052913164f88231148608b2261c085136a27c2260c38f109a211a25fc9f5104e087c41544bb873612e61868309052512de1898311052512d617882f7056912c673c8e8886470c8c66f44af86463372256c32319b512ae1918cd889330c8c66b42eb85d62fea247c2eb17f112361758bf688b30bac5fa445785d62fca177c2ef17d911561778bea88a70bbc5f4445185de2f9a227c2ef17c90c161828bd088930c145e74445860a2f3221cc3051795104e1828bc88807002c5e0440186822da21fdc34116cd0fde1a08b6487bb0d045b143d586422d1a19cc339166d0f0e19c8b3486770cec594435786762c9a18ecb1906ae0c7458543c186ae2c1a1dfc9eb0abd0e8e4f38542873b26c43b5890487370d8c1a843998cba29fc32d438b8be217cc50243438ea6245c3c1433d857a14dc400852a866f04444f7432399a6000466a404193e60b2c02082d2863f2cfc5a0807f8a8201fc4fa4305978a0afc5e342ef97c218a45f142eb97de0b0c5f842e597622ebc5c18a391709040e5cc80f71735002e0058bab17322e6c09c800b067e0d045d5810316b22da45bd800b06820c845d58103175a2e445c98b83170a2ddc5b3838b16ad04e65b68a3716dd040e5cd8b99169e28b45a8400b8732040c1a08b6b067e2d7419e8b4d06722cf409c82eb05de0c1418f82e500163a1c7428acc8017002c56d42e585ca2ba218fc32315e50c1618f8b0085df0c1458842eb85d62c8209cc337165d040e1a0833f06420ce419d8b7f17022db45b78b6916b22d6c5a78b5116922cdc5948103063a0bbc5848b0b160a2be409c8af682072c645898b1502060d0a1ccc341067e0c845ca8b9717062e141ba8b7b16d22d6c1c5cb47167e289c5a04375970a2e0c5b68a3316dd0d5e1ab8af505762bda1abc2ef15f10d0e2e589ee86832d7c1608b60867f0c8419e8b4a86430cfc1a08321063a0bbc58d8b1d162a2c245858b0515f2049457b434186762caa19fc33916710cf619e833b066e2cb219ec33916750cee591800316490ce659882bd16650cde1758321163d0bae18282eb161d0c1618f830515fd0c7e191831f15e10c8e19183371d0a3a0c565433780162b62191c2e515cd0c86175831d16190bae18282eb15f90c1618f830515dd0c7e18f83211d063a04564432180162b5a18fc2e515c90c7617582ef15f50bae18282eb15d90c16182831d1d0239fc563431d80162b52182c2e515c50bbe1758aeb05de0c1473e8e7b15850c160058ad085df0b9456f42eb85d60bbc73f8e7d15890bbe0058ad285d72b84172c9e915b9002e4f28ace8013002453b800a85c7002453a800a85bb0024539800a85b30024538800a85930024532800a800f002452b800a800b001450a8006858700145098006858300145088006800700145078006800300045068002857f00045058002857b00045048002857700045038002857327ac4f38a00856b27a44f289fe852b279c4f589fc852727944f489fa8523002c4f18008851b002c4f080088517002c4ef8008850f002c4ee8008850b2764005428393aa002a140c9c5001509f64e1800a84f327040054275928e002a12ec945001509564a1800a84a7231c005424d8f02001a124c77f000d09163be800684871dec003421f8ef2001a10dc777000d08563ba800684271dcc00342018ee2001a0ffc743000507ee3a0800283ef1cfc00141f38e7a000a0f5c73b000507a639c800a83a71cdc00541cd8c6e001a0e1c635000d07063198006837f18bc00341bd8c5a001a0ddc62b000d06de3058002836b182400141b38aea001a0d8c573000d06a62b88006834f15bc003419f8ada001a0cdc56b000d06562b480068317159c00341818aca001a0bcc563000d05d6293800282e7149400141718a46000a0b7c521000505b628f800282d7147400141698a32001a0b3c517000d059628a800682c7144c003415f8a22001a0acc50f000d055e286800682ab142c003414d8a12001a0a1c507000d05062718002827b1384001413b89ba000a09cc4db0005049626c80028247001c26b80048217001c26a8004820f001c26980048203001c268800481ff001c267800481f7001c266800481cf000c265800081cb000c264800081c7000c263800081c3000c262800081bf000c261800081bb000c260800081b7002425f800a81b312ec00440d78972002206ac4b50011034e258800881a312bc00440cd895a0022065c4ab0011032622a8008818f114c00440c588a20022061c44f001102fe1cd8008815b0b0400240a7857e001204cc2bd0009025e15d8004812b0ae4002409385220002048c28d0011023e0ba8004811b05cc002408b82e20012044c16f000901c60b6800480d305a4002406782ce0012032c1650009018e09c800080bf0264002405d812a001202dc09300090166048800480af023c0024055811a0012029c089000901460328000809f018c000404b80b60012020c059000900be02b8004804f0154002402580a60012011c04f000900860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1415a486f99721cb465b486d9916323463e8c7f18e2295463448679a861f846a246ad8d5a27c2432c34f14620d62167c2cf13e5218e39486fe90c3164c37f480193e60b4c50c82ce8fe3135c23c45c789c61fc415c45998556125c1e34403909e212c50243fb8fee1fec26f43d593da03c450c80ec86eb27c411a822e86830d741c18358867f111c0be8418864315642e943058c4e194a177c9f302b2059c3d542eb874a108c1e341038576139a060c8010ffa0a52005c86110c60bac177833917be0c141fd83d500160c8419f834117822ebc5e18b6d06ea040c5b78b6d17622ebc59f8b41018216644f64103968e2d6c0818b6f16da2ec45d78b4f16a203d42e389ee82072da45ab8b6716fa2e440818ba687ab0f545bb840305ca2e321fdc40305ca0fec5c88ba900162f0a431c187181121866058c188893061c6034339889221841fb8ba906720fec5c94861977e0fdc5d18b9917362ef45d88a3b175d0fde19c8b8f171a0dd419dc31d16e50ce618e83d516f10c761fb886110c60ce419d885f0639218e18f8b4490c3208c5aa485f9626141458a485d998a001c663485b99fe0014680485990b227bc6df838f1b8121666df88c11b81215e70e84271c3d215672484891c8d211673482e31cd5100673880091ce50fee1ea8b7d0802208c19f8b5887ab0fec422831f07a921164118b56863f2cfc18f89ed00fa2d020c3cbfd17fe061c4fb483b99e21db46794227844e27c2412c9f10c4e1c8c35a4823969e021c5a84821975e2ec430085fb0571207669e8d511aa6350c6a28d3714be34ba28fc9f10c4e1c8c28f481993e61e3444a84ed0f59205e15c82c105691fc63a887b48fc7227c44c8a048fa712244a684768f9300043e447bd8fc61ef23e4c2a1052d1f06494890e8f7f38041ff8e028f7b1fa415c47b9900a14d429546ab8c52021c35582268f6f195c0dd816905711e9e4fa86d7156e20b2369c6d50da6157236bc82513e906ee32981bb0cad1b5636a86d709c51e7618382ff05691e6e39886210ca51e664f98037060e0b32118c23113e11e5e4fb843d082d1e564f785930f271ca42e9478193de175c39e877f8bc60ae23b8c9f3046a08dc11d82b505f61dc4501477d93e60b4c02083cf078e02b404482b4845b280c13d823504591dee3b588468ef327dc216817f081d170e2e189ec8eef28a41054775846e052c106477389960ad401a80f28b7316e413880ec8ee327cc20e82fd05a51dbe0ec806a8eb7028c4f74753884a0e9c1e343ef87de0fc415a4749877a0eec1494743918227ba3a0c9f50eae22343ff898b0e711cfe4fa882b154e20b239ec9ef0bae06042e9473b896a0b3239cc82713e91cde24283a508f11cbe4238529107901a6113822d00d21c9e11c82b48dfb01ec07446f99276194a379c5fd0bfe2812378c919122a244c48b82b90bee17e450246e79c02246c70146e58cce2812370c2071446082a213c42713ed1ade20789f68d470eac20746a193e211b423382268a3b205c28e469f8d0a1a0c34dc78b052918ae4f8862b0c4e26cc27289048cef188c14a467390be216c15c466f892e0cba334c6cd1409197e48e8923140919764d88195108d191e6198c488c8731f411e8c7e8c831d2c41646378ea20ae231ac847150e210208ac11513dd18ce4fb83b1087a1822318c82f13e9103649f840c8a4b0e94292462f8ed624ec293462d887e18222a0c8471512211210fc9ed0a82087c2dd462b93e21cc42a9868d0ad910162028a028c172424555890c881b27dc2068a690821182620689f68c0f38c416c8e328a53065429446058ed22412301c3a508ed17ce7008e03125224ac15c45a38ed626c42d14117822e27ba2f8c2b90ea220ba088c9ef145604422adc35314c20d3a043c0870ab627ba2f7cd671af517466e582c91b99171672985c48b9b298c23a45cb8d6e27c22e4c3a508e115d62ba8e5c8b8b15d472d45c1922a244c50245b7935a269450245b588ee293c23745af8bb229ec2ed459b8b3616942ec45a9939a26b439789da8b4f241c560890a8a83069c2a082b88af726c42bd456d8ada27c22bcc5790a55168e2af883c8a8327cc2a082450f55168633c860c8b3f122c239459d894a14922b5c9bb0ad514564d8850d0a2a069c15c4541834e15022c7ce0107e6380a2c1c7d514fe1f4a2bdc76b107915de4f987ad155e1eaa2bace5705ba39622b9c6271209159e2b389ee8ae327bc28185648adf1a4434782948adb26cc2b5c6270d59157e408855e8ad31c0c55087088acf174c54585d48acb27bc394857d0ba5158e31082948abf203c14a455d8fb61f7450245198a3227c210fc9f30362138c15c821f0f55150e3b287ca87970f2c52e83cc8a4b076c2924541843e0ae2294c24d0571149e3e68aaf0f95135626a89f48a4b121c23a452389ca0e72290c7290e05147e4f8868713661ab228ec8150529021e043855d13e1146634385128a2f27b444a85890b79110621f84410ca5145641e82131085144e4f889b50d59144631186528a1f1da441e450d908a2ab4421450b83e227c2284c9b10fee20f2283c6d109c5139646b88d90529138e3ef87d9057113862e089ec89bf129423744dd915622cc50244db894e26fc4f844d3909a134a26cc36b06a2135e18a83170525135625f882b09a7214415c44d18b8a) (ReplayFast.packedGroup 6 0x2184625422d949e120c4f8847d0459115e22784571869113e0c3844f1841061e2098187182100a615d804900510e4e45e8392860f0c1c3f387ef05fe205a340c665039221f22d0c63b11a20afc31186130b4115e64088533057a1a042aa85788db71cd438e4547918a151a2b0c9d30db50e5e4e98560872b0e5c1ca431d863a25121abc31d173e0d5c42b8bb688270c7420988451741181e30388549247248c42a49418c0e25024d5c9231281269e6ff8e0e934b37f470749959bfe38324c8cdfd1c1926266f08df0930737846f7497b9b5e12ba4bccd8f1b4125de6c68da092eb363c6cf49739b1a367a4b8cd671af925a669f8d5492c735046aa495d9a82355a4acc48d1a550c8e651832292a33294191494f98f6323a4a6cc79191d252e63d8c9092933144631400b801631024a3c00b187d25165cf8412863b251418e8b74928b2dc45c544019cc21002247ce5f080111567308e648893397c73240a5814a30a21e0c0a5184d002e052800b18550ce61e08c12814b2514224848f08aa029419c8bdc928b0f0460b494387823052200ce63080115d672a857490ab391442a49419c86215244ece41113924d671f889c8c0f386c30349239c32181a42fce1710bd216670a885e9047384c41144af9b7a12ba256cdbb095917466dc85d110b237122e8c5d11ba1247e6b689039aba24066a388f99a6221be41d8d1c891b33bc246445999da1162229cceb08a5216e673845090771264437885b19ca20ec67a485b90b6340a437cd0d1a1d0c8e65a8322887332cc21c43dd99620f7242eccad0785126647a849910ba32ac4378cba90bb217466448f5992a23c664088ef98d6239e62a8869988e21866188457983a113e0c38c0c88272ed41ab418790ae061c22b844f17ae2ecc2094187830e300242bcb9d108b2dc45c3431f960a0c7a258cb03063d10062588401108a39ba200c4011ced12c62588857108a39b242bc4011ce9181e3038e2f10ae3892303c6071c71217e42f8e2d10ae388a42fc6071c6d208e4118e2b10ae3882411c6071c6912be25788591b9112be2e88dd4895b12b442c8dc6895b17446e944ab895621646e144ab8ba2373a246c48d095620ec67e44ab90b6342a246cd0d1a2d116622c848d107633ea246c85b1a1111666868d1488a7114c22c883b19f1116642d8d0688a73434689445188a2114c41d8cf688a7216c68244519a1a3442191c32308a221bc661445190ba334221cc4af087221bc660443990ba333a1eec4ad07ba21bc65f43dd90ba33321e1c4ab078621bc65e43c390ba332a1e0c3c1091a02945ed84528783061c602435786ae1164228843917b10d5e0c38c02863f0f74411831f07860d5c1e0885e905f389c49e8e288cff2354309867f0c191dee6da836d1b651b96427884b0dca134a253c4a70ef501a603489f08edf0af4042876e8f83096c0a8820a8f731d843e0474580021e3c3b387448a630d9c417452b857a14c4295406b857a01bc03547438e5221821c7c7b9071e1d0a3dcc86906a9027615e809d010a01aa3bbc9d110c11be602385050df11bce15e87b88de308dc0a587770ee9180e24286028b53244c48a86f30de1166e2cd89ee801300242d4450b936226f44dd850b08dd0d0e0028342899f0afc267433d8b2a19ec19e45bf93da16fc54184d091871ccc00489411186276a088c1110229026e160809a8d6b1ad44f846b18d6227c2359c6b313e11abe35789f0865f0cbc4fa478380021d1216cc2d912910b7616e89c6896700143c142e385c612ca076c0ed13d916f62de89ec8b7716ec4f648e58b7e27b2416c82d13e920a641489f4877f021c1df429780020a5a415c82b13e9146e001851a91970b2446547b58f6a27ca3d9c7b313e504fe15f813e86630cc44fa4335866a27d2199c33313e918e6161863891330af403540f181e227b2074c0e913d903ae07589ec81df03bc4f642cb859627ca3d8c2bb005101860018060882b10544fb440f881e27da208c41113ed183615f860c845708ac4f84229845227c2147c007051d08be11789f085a70b4c4f942d185a227ca166c2cd13e51eb620b89f68f571eac4f945dd8f5a27ca2edc2e313ad17663d889f28baf00244ed410f821e27ba086c10d13dd17562ec89ee8ba70af429544bd8bba27ba222c5d313dd0fe62ed89ee87ef17544f743f58bae27ba19dc009097904e61fa83f91405029622280a517722eec5d88baf05ca04e40528bb905ca2ebc5d88bbb0bd22e6c5cf8b8906762db42c58b6e827327b40908b99173e2e2419d8b6d015e2dba052c89907ee2e6c5cc813907ee2e644728899014a0cec5c58b7107ba208c18f83c306ae217c1e08b0314362c12472c3f7173222644f68b851712029419d413997062e2409c833a814b2db40528b6e91bf0754464c27f04ad19ce6c886731b25231e3808a970e09230605b80b3052522be4f687110a7e1382453c371111a0d4a284c76b0a11227e1d482928227044c4f744e785761e2428084e690bf217c58b43f787ee2e8a42ac8551c99227642a8e4a91330fdc5d2431f863e2d0a411c82316a51dc611c823713e60ad4153877105a5209e4fa87571146209a3d7c7af13e520be4fa836b06e227cc3ab882e811f053c047820a8d8731f43618c7e911336444298d92812b27cc1658095059921f633681d10572))) (q (ReplayFast.packedGroup 6 0x4fa017c1a5005e06aa0c7c18f03220a4a50bc64319151d664f7810109ee1e0209ec6830d0a1c8c3138759052a283409e830481df03bc50b80ec96531d9c0f04aa390522a8c41543079a860c1c6a24b2793ee111c0c686089607223c5814b258a0624ec3e54b2398fa093c63f4b218aa2210258fc9f11366189c35a4b1d976217a45d74b1b885a060c58cc40f14da104217ac26901d10bce17982f514052c5e3c8832d9162222a03fc2ad065a01fc39c4b1580f601f439c4a2393da03ac51180ee958f01d411c820c8aa7125c2a94a998d5e2a64356431d8e4a1a1418e49478f0a1e2414a43c1917a22c42ad400b8962251c00581c51835002e1e0800a958b27dc6eb83ab1bb112c65e9815317a90c7e562831f15e227b427884b0958b27cc258803d063d2b0e5618ac713e91dee6da8db316261dec56289f296270dec4f64a43948627d2588c02d01d125ae016842502a206924afc61b0cca196a3aec96b12be2412021c04300561ec23a3c7470eba1e0a587cbb102422eba10ac21512192c361b3835a94cb29944f84b0b80922c224dfc9b5137e11da584c02d0f6117562ea814d08892a064f685e309de291454088e4960f17942f38a04948b29144f64b0593ea0ab4581c53f0e712a0e54186309153091410d882889f327bc15c84f90f0122963b5891086f72294454837b13e5229645289f48bdb00c43d8456793de15642b34215842a24122f5c5ed0bd62812580c9f703062bfe212840e95fb023415a4aeb93622baa57dc4a508f12aae41e8aab108e065415c4af9936a2bde2ac883c95eb37ec4d38a7d15e73824705858f1be637da2a9c07b15a5124663e86cb18fd0d5e24882e2863b154c35642e5863a0b941ab4af1896200ec18f4aef9a4634da0e2cc2d038a30ba1f6c3ed13e12bb64658a0495d7134c31a850d0ec6153c15c4ae98aaa0a52573c61d121a070c32d4ae590a2153c4214ae39bce37da570c07507dd2b7e224848e82ab0c14313815495bb30b43368c2e95b7314c62d4ad993e2186c32d81c10b952b5e4f8861b0d6a070432d4ad583160ae2569c15104092b4624384788d9f31f43678c7e959f05441e641bd8d6606f43564acd8c62069c39c41e18e961e0a0efc1df03c20a4a565c08301351f3e3e78aa90fa12b266168665185d2b1e67082af19c52b166d9837f1b692b0e67082ad19c50fb62a8884303661aca1f5c3ed07d52b064238195107905560aa865a942b140c4f7413393e21af450a413197622ebc098813305692afe3068294957736246cd4ab9820203ec0ab87b6956f0e244f743f7810e0fda557c43d0f590ade15b829695571d7c42382450fa92a9e54e8aa589a6210a54fc4e305721d7c3ea4a9d951215445304a8f86ce0d42545cdf91c1129fe1c4886494fb26ac42c8575126a11242e2848e87d70fac5014a7b85da219253bc6bf057129d64ef89f68bb31ebc55185d894e714dc2e94a718a0618ba533c1950aa2129c4f84a658d7e15443594a5d93de22ec52e4a6380020a52530c4d305721d7c4234a5d93de1564281844494af14cc2e944eb89d6040a529c9f10c361af435a41cd839a06fc35a4a4f897a2a1c1fa4a498bba058c3da45f193ea1354269853d0be1291627785e30b85290e26982b90ea220b2520c9f7030628ee4fb84250d6d28e64f785e10a9e175251bc48b08e10cfe212833e946727d43ab899f0e7128c621b8418945f13dc32b816507e928b64f886270ab226ec35647ed93ea14f44fd416782ce058c47247eb8fda1fac5024a2793ea267c4134a25815202ac1494a1f927a104250dc9f3085a00e41654a19852a28340814a158c3e1ad2364c93d082118b60be862c8d8b24f421e87ca826f138c36486c4826b04dc09a8a02942718fc0c186fe8913262c24481db08e5284649d8304941f13b40814a0d8c7a18ec14a4a0b8c7e103a504c17f0525281e3e587cf04021eda500c02d0df9274e4f680a913a505de0a28177027d27fe1668a5b05a127f64fa8537133e27ee4fa8757120527e646788d1052927ae3a687828b8f171c4f949e98846277a4f0c8cf13c1279e48b8919057127963a6874493c701fc4f649e18e9e1d124efc40f14921eb244fc3a7113d1bf64f682690df9277614f829693b7122c0f3847293b327d42458073065d275e0f881ef0525275624381e508e1274e4f6826900de03a24e3c9f30062270a1dcc2a3052d0ede1dc83b70525271603d832e938727cc1558431059527061d789b9890a11e2351c4230d4526be2c685d286ff0dfc45189f4935b234c46a82948d8b157436284e2928b234c44bc7650f05224644b889106f627d244bc89713e5247e448888d111e27cc4f6842d00720b323acc1f703fe2412156c2ad0eb227ca481c9f5111a1ce2480c63d0b2e1bfa47ccde51be912ae6ed8db7095523d66ca8da491e335bc6c348ef9ade3602473cd491abd231668f8d3290bb347c69c485b90ba216a43ecc83192d21be6418c9c90d31c74636486198ae31b242bcc5718e5115e22b8c4890ab303c6124187830e307a41dcc0f183d126624c891f1b05126624c89031ae1126622889011ac111461e188f91a950f0e1e1886f1a690f0e41d83c308a21264674483b907634821e1c845078623d46574845902e23c464c48178e6a23bc64247358e3a239c637471d8e3a21a462c471d88ae) (q (ReplayFast.packedGroup 6 0x24644fa89e70a76135246fc25b0172060c46f4be782ca0ae21dac2a9078906460eb83b503212f96526820297c724f421e890c97c30d6c1b7836114052f7e391863f0dfd0ace159829697bb27cc21182a105952f6e3c684ea97b312dc51b4aaf87622aba5ebc185013d2f562c6859105292f4e29a85d2907f20f4559883e813722f4458835880bb22f445d834f017227ba02bc2b50e4e01e4029c05700ba014c04d4bd1905622a45e7c36d13e52f361c4855a979722246cb494f8206283c4a74bc98eaa29f25e3c4d305721d8c4234bc586d2280a598c36306b1295603e85c294531cc4182456793de22ec2b349df94520832199c9f5066628a419a494f807a27ca4a5c94f129631f463f8c7518d22954633498991ca066c2de49838936262c346479793ee277c3cb87ad127a281a257c4af1311114e257898287bb0f742294ac3814a30f24c4cb31131112365988dec88b31164561848d1a592ee622c8d289747116469344ad9b5a12b2594c0bb174519064f989f5111a1d2c3c5841b0c812b2e00f8aca95e303945784b0b91422ee24e2c9f5092e2712156c74f055912c639484b08eb303fc3ac409f813e2c2a58dc78516511c8658d89f68bcb15f439085e507e92e2621189f68c5b18b44fb4945901e251259cc67b0a6e26ba4f2c8cf13c927a64f489f6882f24f420b49a189362682551c7e70f3a1fbc59c48d3902a234a541c409171122a655189f4863b0c744f8421b843627d41228a83115117662ec89f293ff27fc4f949e18ffa27821d1c07d0745215642d8854978727bc041811295332a644f842318c52189c118827f13e12f063918a0d0e152efe14b8292977b1d242384bb98a7e2ee25ddc749052d2ee63ab899f10612ede3ab89f2976b108c2074bb393a2222a5d6c2bb05292eae6d584ac97531c8c5034ba78a02281a5d2c7f7136a210a5d1c0bd05252e8648b87631211162e10a82b8875f0bcc16943ad875a0ebc14940b587120d6a058c0b1016a0a4a057c0af0b1627b23bdc77b13052e7e68d8d22944300b4078444f889e2cd432381c5183501564f781131442045a029c05300aa08225cec9ed00ea0f52599c78f0f222e5a2e8cd9700bf2ccc6d385d080bb016c02f820880af015c02e8208972f1a143418294972b007c00e80190e4e2b2a098c01f003a2ec45d78131024e27b458e89ee94bf219c4f948f59a86297c6a244ab91ea12aa34dc78d0d352e4e4f788b708892a4e447888a835b06b450e81aa8bf71bfc5468706824304842fd89ec8d631acc54986b094af19d42ab8a5681df03bc4f64059840a01641054b9193e2319c3618b8f98e2321a5a0c9ed170a2d02581cb0313e92b2e2658aca8e4f08dc3934b8d8616122c23c4a0193da0d9c4f680ab14011a3625281db08e915ae2b589f08a2727c42ab868d0a252e2e403880b05292d2e40585570ba504e608e811f0272132a436cc8d10da319c63847bf919a279c48645af8b5e27ba202ce011c061efc2024a5993e60b3c52c82cc839f13945a54035806a108c4f941cb8396073c5014b89880e0ad44948b62970f2cc46f5477182fe1dc25c0c713125e176a3a0c07b0e812dfe29d82b896fb165c2ca829496f701ec03e890296f3021c41e4b77916220f25bac687136a25f25b9c93d087a26c44874b718a6a1d3c14a4b6b8e4a1ab201ac03513e52a564878a9512112da6022811096cb12d416749e38e2214fc2de407d80fa278a3b8c42d16c900d64ff80350ee12d9e34389b312f92d9601c81a48e771cec4f942ad8e960ab417589f28c8327d4446864096c7000c15c4b618ed21e0a4c6c98d12f92d66458862e91a7234c5ac422f93e208bc515822a96bf05145aec26904092d6e4f9837914352d663c589ea84e309c41024b5792760e725aac03505692d4e3c5878296a3155c5064b4f8e4624025a6c8cd169726c44be4a319a5e35346a788671a36231220dc7b51492091415c41d1883628c20e4cc2d185e07240e882b48eff17843bf4b4993e60aac21182ca80e308140388208968f27cc15282d2968b140c1fa4b43823a047c50145c9890a17224edcb43077a276c3a44b43891611d423b81e5096d276e25b89da96830b942098b0f17312cfe2438afa967b12e45474b3b89160cba290c5930a412ce616182b895eb028c05c89ed0b161c22578c9ad13d52b1615789470f0529f64fa8a83105125ee2c489d1118d20be4178af4896315f438444578962306c4f68af1170a302c22b4943905e29f2491c82f12451dee3bd897a89572b143bd84aa904720bc41145d18ef6174242dc4b11285205e561885a88a72b0c229431f89620c7c40b8c9c88b32b0c22c49599586256219cc4b10671029625880a4878712c4561831f078521a6258831f10d11cd6258831f0e69126618f8ac309621262228c31f09622b0c2288d5e830f0c7c2588186908b12c418f8844966f0c7c2588817192d2cd6258831f08ad113e258831f089d104e258831f08250b96258831f05c91c76258831f0e3a31ca4a4c00b129126ae41789aa8c0f20bc3034941905e250242fc82f10bd2166417885893132b144c44983958a260a256c77b095912be3bd8db1095d2cce5628ddc96632b146ef4b2f8b02161414a4b2d93da028c1b080ec855f0ab415789f4895312a421d838d05120cea595c9ed023600cc078419182c2) (ReplayFast.packedGroup 6 0x314645d8559137620fa603cdf31bee301a49ac9350b89310e4f98c43178a0b4a621c0c7178a280c05f835885e7110c1794c0988f611fc5014b8f8936262c1e34b6d84da096c3804ac398862e3a417ccc5105d0c3e662830f1811113e6218b6d089d115e5b68c4308ad250e662894291cf0c3c473431f96da310c18f4971861e25c22f7c30f0bdd21a65b68c4310d11cd65b68c430e6912661878c4316da2b0c24c418796da061a422cb6d1886211259bcb6d18862cda59acb6d18862cd2172cb6d05c9191e62186468e3b310c5b6871c9293310c4a4400b9886002c6288c648aeb33142ba45c5998a171267ac30f1ac5313e6218c4e989b310c6264cf3861e3592056c2d3008202b43934cf189da139a653ccf113e6329c1694cf1914213c42de4cef914228ca1e8c151090e0f42676c53f0e22335c0ac85bc99af27cc38888af19ae16fa27fc8bb09fe1f2a675cb2f14ad33a627d87c30f8e339e26985408da71dac48745078da6141c2ae403f807e1ec2672c47714a211c2671c9bd107d33864f78389069d28d61a88a3506b1329e1bd8ca681730e2405c834e99bf187448c890a99bb00a426b43af978a0eba66dc1dd03da231a53bc6bd14ed336629f871113e615f43bf84d1115e335e01e837b0595051e0a3813e805300c405b802899ab00c40234cd382a2121c1e34cd191820d3a667c9ef0afa22ec51c84f888a327cc1b58a1a8787310c1878b6d0786239c6638450835b190c633408b829606b4045820a999b3224629886089e713cc275486f90de0f72665c4b513fd2b6e39e8ada99931d5c62a4c3182a230c2663c8f51a5d331672789bd1ca10c3e6ac830f1ab21fec6ad430f93ea0c3c6ad4cc398ee21b253cc4e114f2134255bc0af0afa2adc2ad424f849e092c15a4cc193ea1fcc447882a988b27d43a88c829887310c0ee8c44997f27dc2168a74942f27c46348c75142d1a26242830b08e1077634481dd13e132f61d58a0a99030c2c2e44c7b98f632044f94c7b93ea21941ac89ed06da31ea535ca6b08dd32ee1bf89f28097012c15a4cb985b60b4a65bc8c113dd32d601b82f714b11cee01b873a996721fc438863099632e1c6fc4caf8f1e1e4414a4cad807a0b2a504c185141132ae43e8816995309343b18a95108e22ac32f4ca7807a16f2652c2ab05a5328e39382b500f20832100c20104922a525c7cb6d039204c4227424198fa090463f427f98a6190c62d8b8e84bf121c10540a184fe060c12f80a104ad2b1e0a88ac6993b0e942438ace849b084c1268a94958f09a45634c998ec62a541268634992f0e240518352992b27dc1d289e899230a545c5878296df0c641a74b41912a0dec1ac441396da104c5a04b6d96da02bc5b74c8f98ba31c460e4c8d8a0622ec3eb4c85974634ea641c9f5114231ea640c9f506b2219445189ed18f714fc36b4c79890a0e942e48a5108ed2d4e4038b5298e71d8c54a89f7021604044f38929090e0e94567c425159d31be1b380a306a931b639589390bad29ae535847298d719e433d8294956b27d436b8ab51051318e0a782068827104c1728b1d173531664fa8353069e228c409863098af27dc1d28a4098ab27d444686309897060c624c42d082104d65a1813507e92dc603e807b10512ab64fa8a7d16e21cfa485c90b155a24320cfc19f0e7d311e0c2817f09ad28b64f88731145931062e184e1007a09b40d24bc586be2f123d9c03b00721eca507c5010b0e283a61fc711118d30f633e88c68f3b350c3ce8d4498770f746438c9a986b350c5518d44804b012c012810e98670b7c16742e18a0a0b843e54335828e0f1a02dc32f00b60cd2583c9f50a7e2c1a1eecac307b9205e561881688732b0c21c495195862542191cac306450f0e56183c288a32b0c2284b0793ea263c39c497f92fe2c1a2bfc57f112a222a417cdf3091a37e441789a71bce250c6f186e71c11011e05b80470f612b6e45b8a0689031204171481f8c4219fa34fc78d0d3d077e0a8825b03be01cc102481b829e0fc41e640cd991621b43618ada8197033406583cc834f069c40f881b083530c624b820487570eac4fb4c2b89fa2faa614c4db094a241a613c61d0cc2196a612c9f7085a060c2074ad993e22b645448ad6974f1e445d34c218a061ca40dd4c1f9a861fbc6a24c1d8c86321a60cc9f7085a282a52eca5d0e6227ba60bc48305c530563c885010f95304e4828abd120d304627d87ef0f99303e00b801109ad30265618df310ae321c64d83dd1a4634dc6a68d631ae636146cb805f091a37e44d3886110fa205c46288e711de12ac6f48df71811303639886270d71302670588590c0e15d456f85c5113a208c603ce051c0e1b9c6f188f897db3804701892b17d930164c58b4c8c6727dc5578a470c65300e080810b148530065728a6096ff2dfc4fa4bff80ea03ca175c4d3178e1544286408985d6108c0444bfd8416081c136807d0b79022604483ce97f715542224bf993a215bc5a64b7f96fe13525cac07517292fde27e8a28979327d44268bc896cf27445b34bf5847608d45014055810601525f9c54b0a55056e4f8823702b608ba5f8c70d0e3e1c1a5f7c6250c1917de2fb85fd0be52b0e654826d194d029656180a51496308a052c0a51875292e6168c2f1496306a5f6ce011506380a5f5c585141d2a3e1858a8e97d3)))) (q (q (ReplayFast.packedGroup 6 0x126c2f882e705620b0c6b34925924a0b726fdc4f707e913ae27a84ea9beb0b6c4324b2d80de0272128c4d31151091e128824716862cb26f8c26915a533ee67d8e02979b27b445089e309da31aa19bc8c117990116022812b066d2dae4f8855916d537be24384709bdb0ac414b4deb80e61dba6f2c7250ba929ce2ab8a72810302cc036c08100d920be71e882e966f2cdc40b4cd586d6325a0bdc17b19a9329e65389ec9bc31c5438785c09bbf24847014a9993e226ec3918a988e171c8c338870a86ef26dc2eb415986da0d8c0ac437386ee0dca2fec9ed09a6100c38785fd11c90dce245832b06e637765fa8a3c98cb31946e14ca7994e0b3a6dac9ed05be329c6194cd9990e21ba647cdb5191d03164f9836d059600c426b8d2c815b03144f984311b52076c06a849f015a0ebc131825e82c7058c2df482f9b1620ba0b3c6df02cd0bee17d8726905f366c5d584af105e22be02f8d971afe36120acc9ed13c622bc0ac8cd89bab37544f94dc389a6279c6e182b89bb715bc6024d8399be342426984a7091133664cf8d0887bb27b466f83dd19b12a1e4f78101150d249e185839a87bb267c5e4431f863e0f72455c6230b15137645988ab0e2a1c3c2e084dd124e360a4f1c9e313d9376624284b719c9375e4f3890e875b121c1d684709bab0c2c1b1803e9ba71bc42458056897b27bc3bf84bd0f0137463ef8dcf89f61f5a569c48715a51cce39988be9617337c2698b0a9b9b21444164dcb8c8e215a6e4c76b1162305243ec8690c8621f2598c30b1661371e27e865295bf21644118ade8b8b21642e24dc58aaa16ba6e1c7630eaa12ca6a7c9f1137615643988a998c4e2a6267acd4f19e937062be83929b7f1c8c2fd4db59b6a321a6dec36b05a936ee1f282269b7333f415c489d976204ac5d745c58c0e208c2ba889d08aa17142004a3f879e28fc1e44db78936121439c447f885e11fc1b7827305c52f6e0968bda97a72f4c14a414d82ca053432a4db58d8631a26d0cda1102d36ce5c189ed181627bc5cc8b1d089d36c648b8761121d36be16b82d0983b30744f847e7891a37e212cc2cb007a16f212bc25904ad0bfe3f382ff102e326c6d0cd8710f92b0e5c18c0b1b42191c0028ac28f930eb43e44dad95920c1a6d5cd431a8a307c6324d398ece2c92541cd390b7928c64958a8291eb33d447a8a30965b2cb450146d59722190c64343f185860ad209cc9ed07e204e436a4da59b4a27b264fcc9f08711c1633887110e0936a61b48a1c84bf054412f4da78e462e5c2fd4da593e600e46b64c37986e31326d0cb8313da302c323844f159220826cfc2f1168d1a063408c2e9a9b10c41e845499a9a33d2295c5490a5536561c589e685f70bec5fa4d9383ca079c1494a4d807600e42ee45d991421762114ca4d045136464118e0910b22b7a51ec207147a08226c7c64718b936365e282d09b0f191c43045c795ae171a6c1c151090e0f126c0c89d0b89343669b8d850193353467a8d728187030c06481aa999b262c6864c9b985a30bc0e482c10cc92e4662e8c67172231c46664c1799360f72036c06d11310bde393820e806f27cc01b82f7059d2f6e0978a0285a30b444f94b3980b210221d7c3af13e528761358c1685a70d2416542d185a628741684ae1890e054421883ad078d211642288168b172b9c2c54a8b8862334a4a1c991170e2a2c4a14409880e102415a45d989c617624cec4d3153e0ae42718aa90ea212ca36aca2313da00cc57080ee8a0f1b54283438184de0e0460b499789ea2f6a226c99d132e2812225c295072b155459c43938e52218c54d870281b30dbc17140bf81b2031c16d80bf08960e4c1ca844c9afb127c6bdc47d08e9239e46288e69ae31d2c5b04d6f90a222a26b6c9f306d60b2a6b3c4cb022135961858c789ab31d8c6ac4d63917a129a2ebc72b0bad126624c88890955358604182b4815b08ec11a89f3178a02b2345c68b1abf18843064d5d80061c9a600c8bb1801356e45e88b510c9356649489069aaf1d843f387cc8c6b1d8c31a4d5598d630fa590c851164134a63428d289a9726a45024d498c3a24ac485432986f622f445d809b1a2a27bc05b84d686370c6c1948ce49a8f126c23a4d41925212ca69fc4fb088134e60ac84e09a6b0e141af83529a6702145df4d318a7e267c2d087390e9e2cba696c37b111e0d42695c88f0b7934a62ab8bd29a4f09b412d87089a43134c29d873e9a3f13ec6834ce18afa16246704d1d8fe62a9a68bc16f052934561bd888f06a5225e3a7889699df14fc6774d138a6a15544d74adf8c0e227456f4d1183ca04fa602c7f718092b5656b8825042a2b543564d0f9816113a45fc8bf0bad33fe07f810719fd34363ab87389a171d3c3b387829a13337c683cbc916fd19b63a787388ccb199433682b8832305140c84d058e9e2512681c9ef0e52333a680cc7d049e31fa543c77f0eb213dc25eca87097933fe4f3890f0c161d8430f82b8827f051409f4cfd9972170c0a1815f0cad32e60a681650cad28de1858a368bb3176427785c692bf257c0d54b8f82a22e3a0d2c5c309e2069201fccb906b100ae015803e99f724844938a048b0f161c27685bc80bb22c402e4cf9856e0a4a67bc74f1605331649482b898cb1f9c15c4c5182aa0ae2354c76b18a11a9e35486a712092b7e2ba85c515bd) (q (ReplayFast.packedGroup 6 0xc6c01e89f1059609645e88b03097e06c43a782b905ce187426b8db512360a5c3b68c1304f222c44db888b0faa272c3f540ad8da627dc4f9842d081e06143bc89ed018e24f426b80ad052e1db4174895103b6198c4f84951911e135c24785891162222c3e589d109f62f642da8d0717d2136c1b9491b85260af46e482948a171c4439484b1037613f463540ad8b12223c4fb89f30ef210b4207818505260af40638c8f13ee061426b893d0cc622c43b5850b13e2222c60989d10c460a540568c148da7031c4f68589111e27dc4f98779085a103c0c284d70cfe27dc4f9842d081e031c4f68779030a0a4c0f38c47111e16241ed89d11162222a33fc29707be16d44588bb2891f126c4c58470889326c436943298892123a062c76b13da337c06289ed0e2214fc6ea8db505da02bc68a8d30818b19fc1bd80c506520b444608c1118ca042c681467f93da27cc33f80af124e34c233fc159195a278a331c6271b511326460802912a10da62828b08845727cc4f6867d0e2212c44f78a3506d20d7c21a843b094a198c388853f0cfa267c0578b2f069e184c33f88bd099218a431081db0455198e18d81db17ea198c3f847c38cfa1c444bd466d815e2cbc4938d2d0cd90dce30e8906863719c4391870884b327cc2168b5b0636096217fc76318250bce68d89f30a9233d46a18d4505fe2312063c9f7074a031a058c0b1119100de0ed89f3085a00dc221843706e61f0c16882cb143a098c1798031093e276a3e1c1db13e6374c1788373168d06d639183050c4e26cc3e18c12818f031c0da88cd13e626c43b58a9512363532379c1991ba506d64fb89f3085a103c063893d036a27c40ed8c471bdd08ce29a8738815b27cc2168525015a0f420dac6271b51031e4fb89f3085a29b42078185046627dc3c7879113e610b4536840f030a10fc3bc8a0b0e4224f40da89f1094a076c55689d1131615bc3a189ef178a16242fd80c7188e1cb44be89ad057a1bcc14980871b760a5a5e2c9f3085a3692556c9f313ee1c8449e8a6d087e10b45058779081e06140da89f103b6135c26f4233876e262c4f9842d14da103c62384330ef236940c2843f141610ec21a893d19ce262c4f9842d14da36943908a0b0e461a1c2fd89cd1392259449e843f13e610b45368da508aa384c5e4840f188e28d41b68d0b086a10cc21d835f19de12940ed8afb17ea11f4621800704c62f1407c850109f62ab45bf84030c3608ca677cad902aa2dfa673c9f1094a076c57d8b8d08fa2f2462180db046a199633189ef1842340a331c9f103b612941168d01045d08ce331865a81f309ec21f893d0882195c314866504660a3c07a80f9069d2f163108ce70f8e194a1dbc9f3076e33ba063c9f103b612944f9842d14da103c0c2877914161c8421d84350bf610cc62387f10e5a11f40638bc506be0dd41168d0187ca34ca0dace2113e610b46d287230f1e1e445cb8ab10b12369c6798709139e272c14a8d790e1e06d432984fb0f86150468084d29c431c8c3c78791172e2ac44f9842d19ce32bc6798da499cf1884329860d09f6339a70fccb905712eb65d684d694a7172c5448a529c3b186c09b86b499e333cc5978cf1052934063318402966f19843318a0489db27b445084ed13c529be5548b20892328dc537859e87b70f8c1ed846e825732ac2488b23166e2ec45d78821025600146804e1b8e2212c270cc2e51075339e30887c319cd385e69d8e159aa231325dfc4d7177d35ee6bf88ee876f079c1db81e703ca0a4c26b8d7a9c270c2c707c3631469167e185859e9b1b00e41b580e89af70a5c1ef85b48e6311f45a14607893a35ea2b3c9f3047605846c643af847608d41d7445593de140c3988566880337a46fb8e0b10b2181c22a84011b02208c2c78e0498ab346462a4e0d8936240a28bc07d0a2d37fe4668b669b5326ec3b58c128dab314c62d88570da935e6391878f195e2834310865a9aef362c6cd4d2996fa359a62ac85d10ce1522542c3a1090e1a320fec9f1094a076c34681fd045d13162ca8d668987223462a8301950a20b217dc1c7051d05865fa830105f501a600f808300d1031e4f889f305a20b2c02080c700620bec11784c507ca05842618bbe845708bc11580870ae1342e08380fb16fd33ce2c08d2899df0e846a6848707a611d2616c3a115152cde6058cab166e1b3c340c681185932866168665185d25461c484d7069d18e630a863883bf005400681de88b3254422c4323864611624acc95112b115d6191895888ab15d422a44498aea11224b8ccf312e1313e6798d78989b33cc6bb40a5814a313a21ccca1087130e661c8c4c848f091c4f641a5834a27b262cc55b18b12fe64048bf88bb317644f94ce1815e3382666c3ab0d6d32d666689f4991f233c68548978fea225a2c3c58713d92ade65a89f283db162455b40a183da0282507c78d141d312e62589f69807048c6014c2b8c7a30aa557caaf13ed2b2e00e8aca958b03940738ac495e30384578471784da1c5a219c4331b512e4667789f494f329e44f645e58bca27ba43ecc8f1721205e43e8816944f0d9c5134dfd93de22ec2818c8d18421cf427144ff861631ba225c4ff0895359e446832c984f27c434285570e4615aa5b4c9ef02362da2173c71f184d0ac64f78389014607c40f78a5109ae0a4c23b88a7052e) (ReplayFast.packedGroup 6 0x121c3b5847509b6129c07c883c8327028c2058b090cd9010e51289ef03b609a43ba8a3d0472064c01680430f620ad428280050e7a0fd425e82b90bea03c20c9ca2503b60a4c26b806b043211ca04fc443086e076c134875701462f5c1c4866d013e262c5bd823b08fa12fc2308be1046a09ec106828f0326067204fc38917ae028c221843703b609a43ab8d7d1476311c596809f177a2f845bd84bf046a09ec332419d833a1ada11dc1db16be28f426b823504762f82336c1db077a1d2426b8b2c8ccb08340c9828e8cc3051468882170dc117f60ed8b5f09ae33922ecc729052a28343118511121613dc4f3409f8936262c2478bbd0816027a2e5c1f10139162e1368b2a890313ec3e843af806e27dc0ac836d111a10f43c3816703b609a42528a6d0eae24f44588983171a2dec1d78acd0a9a12042378347069a2c4426b44818f0e1d5c4e88945098a2834694868f11aa185c12c427384e612022b3c9f10c361af4529454d89c62a7c285c4fb0f9d067e0cf86ae89bb141409a415982b227c449e86628993283455f415993ee29b41eb8158897f120c3984489884a103a225ca890b950f460bf813e86db27b44fb8037127a0db41d783d113da162422583ab0f0e076c44688b11ace1dac66f8441139e272c48789130e5e211c27785fc88971e1c0ed8a3713a2359a1e8c93d08960eac1de8787111a1d5c458876b05a2337c1e884e31b9d112e3c381db0b12359c4e8844b188e103c3ab888d05a21dac3c38427085a066452485d913ce337c30e89f9185214d47068474889716243c38d6713a21dac4f285b5091e136c4fd8c130a6a188c5068a0f052911064d884db0b3d0f7646080b486570d94195835d1bb90f463ab888d05a2337c68489e70572370c521890b0ec6080429a84db0c462d4c5d68488876f190c60b886f1926218446f8db2875f076c53684a50f0e16246b389d108de311c212840e86db24f44f88663006e27b44fb875706da122c1858a6d0f0e27c43918589111a22c46b389bf13a2273c4e5849103ba079c0f283ed0cfe0a4c0c2840f084e10b43da8e1d0bb10db621e878713e21c8c2c4888d127a22c46b389cf13960db43b286c50a821f5427d884f10a204dc2ae84d30cc2186c1cc86ef0b9620dc35a436d93e233cc21e8723127a283467886210d06110456c84fb1a422a7a175c9e713f22432170c72309de05545058c19084e1772168c53b1b9909e64c58dfe8457189c0aa865b166e0ae2095cc6713e2314c60d8c0b1706104c41d812b13d90666213842d1031065e29d8851106106464678d7082cf05fc0c84159884a0f4207cc4d3106a20dc07c412b95862184095403793ee114401b40c78ed622c42d080c6818b2834062829481f3187460940db89f61fbc3e740c7982a0a52062c5010e460c12027c5970b2a2df44fc803f8e9e2d8201bc9f7006e013c01f8a6d077a0eec1d589f3085a24f406240bf8ce229dc352403f93ee031c01b804f007e27cc216893d184a103c3bc8cbf030a311c05f89f3141627b406d80f9094a27cc50589ed0a7e267c7098a3506da1ce43a7822b0b6903e64f7857d0e52140c45d8a390f2d036e388853f133e24f44f8867108aa1c8c18d8ad91c2628d4336836d0c4234fc68340bf93e6267c4f6853f0b4219b4647876b089627bc7098a3506da056446e8738807f27cc216893d087a375401f83ab07760ef420584c907ba27ba01fc9f3085a375422389ed0e2214fc4cf893d184a103c3bc8a0b188e338401f8cd7194e0db45e881b105ae0b6c39c84bf19da0ae414b834f0e9e142c65b404f93ee0e944448c0b067202940058c5318be252c4f98037086627dc5c1841310aa27b40638e11085a346c49e8c25081e1de465f8c93188e306c2ba883b1872316c63b886d193e2e8c02789f3197e10b42078c47030a30945058779086624f421e843508760edc4c580bf094a076c26e8afb171a11f45e48c4301b6098c07c8664817f262c4f8872308aa1a1c7098a3515b20db468384fb02cd013e33189f118d2076c321827f091e305c6918d3d103a25744b8804f1a5e34dc1798c4f12ea065c1b18e1305a202fc1ac41979a5e198c63488891b4635a45e48d731b1620bc6cd88cd1756337c2578d03146a0db46858ca11b56191c6bf830e809f06144f9842d086e110c61982ed05d20ebc0cc8197069e0a5c106804f052503e64c58bc9094a33cc39184550d0e28d42fd836d12ca342c44b80f909f6140468382950c360966308860c82cf2ae43e740ad8e5227c428f862702aa26cc2a6858a806f27b44fb89f3085a24f42c4888f015a0eac536803713c600f416589f313da16240ac40b184b602c201bc9f7015a102c06389f3085a24f4458876b006e00c416782d305c21ec201bc0ad13ee1d2415e80c713da162444783bd09ae22c444589d114da1dac1d5893d04f227b444785891162222c4e8876b191e27cc216893d088e096401b8d83141a13ec3eb8167157109e63e587d502ae09e417589f089bb08d42b342eb99be360c26984a713b509e64dd8cff05d5096649e844719be27b4447858913e226ec391862717c6304c4898769141a05541828ad505d6162c5cb84dd0a7604942de40ad93da223c2c480c713ee27cc216893d184a103c3bc8cbf1416061436980ad133e14fc3888cd713c633b43e185a1194e))) (q (q (ReplayFast.packedGroup 6 0x27460d8c0b1706104c41d8339184630e40cd89f7127a00dc0218da31afe27b470881ef01f2311c51d40f985da24f417481db0eae2284168848f052e0d3c53e80af01f223040e389d481f3140c45d876b0aca03e441b87df0eb2178c277827e8563121c672427f9826191428d41ef98160ce40528c6113da2e446298c5b18ee21b4321875711420b446b4800b12962224697833d10ce198c3b589ef173631a446f8ac304fe21846498439076e32ac22c8bb91a4a25a440e8d370bde31342a489731ae620bc0c889b1196a1e143c48c130a6a19da0cdc9f7018e066c6238425081d066e0ed84a515a102860ed8b8c813b031c02180370eae27dc49e809d0336214405081ef10a2153c45d850c83df27bc0518389192e2f5c27f88a710ca14c426b82b1105a126c0f7807d16bd028670888891afe302c19c8c1b1846368c052800b1a5e219c3318c69067a27bc5cd8b0f014602841728c93107630e41b68a8f18c2285c68c8d691296327c4ac8ba312d234ec2f78d5112e60c3a0cdc9f7006e010c063809d03350db62168779081e061426c433d917629c2187c8890eae35a46268d891b362eac25782b118a6190c62d830f08ae228416842b1933e142a123c76b11762c9209ac42d0269066e49e819b05da21946238a3a838f22ec3b5893d136223342848b7318262c6c2aa89e70c460a545ea8a0d128e13ca0cdc19b188e1094207419b8ed6219445e862f0a0613ec4f789e7146a076c247853109a603e430e8509185211ba0c8c76b1362233454a8cdf067a279a04ec9f7018e010c01b875713060274428853103220c2c5478a35013602bc4f78729038d064642888a914fa01f40cd817904d2059c0c8831509ae28945884191946a0d4404d80af0b5d02764fb843d008600dc49e809d06ce0c2c5478a35013602a405789ef0e52140c29384450eca15540b7824703220afc4a3409d93ee02746238488838f140c39e416f8e5218ec5068bd517f504d601c8dbc813b27dc21e8043018e260c21d8435006e24f4432826903b6059c57d848308fa0ac403e81c700fa219445e87290a06027429382bd02de344c2c685550eda04d422282970146288414941c793de28d459684bf070a14c45fa8a0310a62b2c13d828f0396071c15a82b305260614212840e8563209c51a835113de02a4123409d90ca22f439485030a4e1db43af8765052e28340c88c210cae251c15c8165057e091c51281f1013a0fdc44c424790ca22f428185270eda0a5c1498185084a103a0c8c7291176140c503416d8a022faa0acca09081d031e49e89f10cc60ac4021803713ee14f44f882b10086102c547836d13ee0ac4021843d087610d401b893d03220ebc62389f1136a1a1c4c5840b0e461d5c2078427085a10ac063846d08c227c44da868708161c8c13485570a261acc3148d1109ae00b4584815906fe229c0748a2300fa03f44d789ee82b31ce458a816d0412091c52e40c7818e056425e88a7117a13721d7c43d127a27c44da86870e461d5c43288bd07da309c06381590a9906464fb80370562175418a8c4713e21c8c49e83af07d2309c0c880c51a2228342888a2506d2135a2eac3e30b6914f621e893d0a7a27c439186710ace267c185850b09c6102c2ea8c27018d14f64f8840b151e14f22eac54d0f9e22f427d88a70be114f64cf850b13e21c8c3388567081621941a888bd144e153429b80c68a1714f46b744dd87da153225ecacd083618c2205c0af014629721d7c93d184e031a1b6c9f70562010c21e89f1006e1d5c49e88a108aa33cc063836d131605640cb854d09c622f43e784ff1a3d0db64fb836d188e1094207436d87c616d219ec4e30a150b8607f8a86856300dc4f688a113e21d5c49e8cf3018e189c647876b13760b840628b2113ce2344452415993e21c8c3438945141a2b62063c9f10e461e144a38a0d0d0618843298ad919d1013e6cb84ac808727dc02183a502fa10942074043806e24f41d78043018e010c4fb836d02b200dc0278367061608ec4f785930b42223445a83950d36222c4e88d64809f27dc02183af06da056401b888d146601f42d089fd0d36267c3f6893d0322013c50682950576265c2f889e719be18741d588cd147605fc623820f13de0ac4237809d19f230a2063c9e5133e22343ab80c7116214dc19e862f106213ec07c42ef93de1ca445b8ada8477028c05a420f8e52371a0cec61d09a5064e10b820e813f2ee469d404382b20db4021826903b601ec618404393ee0db40ac83af006e24f40c989f706da056401b888d013e27bc45a85930086262c4e88b4d11161a44347869a808727dc1b6803702b20ebc04f89ef0e52164c45a8757127a06741d583bb077a102c66f80430756337c4f787290b2622d4446875700fa01bc416874910a2134c15d85d50aaa20d45a985d88087010c24d8cc909a613dc2ea83f50aaa20d465c8b53141906764fb836d006e05641d7809f13de1ca42c988b503b622343ab893d033a01f45bd882d0936123c23a8c47069a1adc213842d0476076c330423b89ae00b43d885050f2a0fd417780f8833b05644fb803706da027c4f787290b2622d42218437090e076c6be826919ca17f46238347069a00b435b87b101e610ac26e41938f0e2794458876b0c5e2c9460a850509f627bc0c9819d13a2376a0cec8b103b6) (ReplayFast.packedGroup 6 0x103c4f78a0910c61ca429082bd15ee2c943ac82ab0e7232cc0db859b03ee07fc4878ae70a5106de3ac89ef159a1ce42d283f509fa0a540db88aa96572cac43f89f7085a1eb4150814c96571e1c4f94a4793ee182452387ac964f27dc65f842d0f5a103c5ef893d15ee04f2592c1dd0936255c23847d3984a1e1c4f944db89b61f4a591cc5513e52c8630e877e95b72b6c4fa4af783ba136c4b0846e930b26ec57b497f930a25fa58fc99313322812038c07113e9211e4d8884696271e1c65f89f2836f06dc68b432f9b2628da038c48b03b627d403d832f066201c404b80529623054c309820a8c2f185c30884c89617125c151875295fb0e9419f440980e6076410243b588120ed415a4ab7894a02821fcc9ef0efe0ae42a783f88f27096c55b80568b2327bc27e85910f250cce0178afc854b00f416640a793ea0a945a380a7066503f607e80f295b70a7c19743eb873e0fac1e54a59885a296256ac1db17ea082a54dc70315361bfa565c9bb0aa220fa561c9f714122a02472c71111ca1384277853913cd2afe01c89f2955b27dc21183a514e92aa65dd8292954b22c44d8876b10122b0254fc9f308463292122c9f7085a284c58c4213842609143e64a8783aa096c3784a81884e103a538c43508762d0a536c74d16c1294e49d8c8c80cb27c4032801d00a501964f88727056a1b84032822e931b24ec60948018d1e133a159c2990565150e458857a821f22c42a140278cfa2632011c0270046043a3a1c9570e850c0e1368073141200ba17ec801194d08e6447807e82c308dc11c816105fa0c0c15a473b93de22dc2b885551429006e4f9842d0032006c39d4a339546160a3a2c5970b2a03be27282950a3a1d1203bc07701dd12d625a891e944f109419a405b80b61df2510c80916992856506874285eb162405782f513d9283e38f872b0805281e131820a93fb188c264475382a21d4a2e2cdf31bd237dc6038e0b0b8927ae4e88ce4819b316c50b8c770199198e49d8662914727b429f888f09c121f6057834e8e3b228c5e741ad8826216c6118c3718ba1c7443e81ac93cb28346df49d58fc21f424dfc8c10edd260e1b3823a8ba719ec2e9496b890e0e8423849598c7e18224a8c179032a22a220fc41f082124fe4a38896876727dc1d9862c923733ec70048499176153c42448dd80de1faa023c047052521b64f78b9b161e061a1f7c39f07de2b3a363c6c7026d122668c8488905f152c2e9437186e22c4a413c76713d5207600684b700e6226240cc9f306c62d2239ac1dd0cfa28f236ac26912d510be3b58ce286af10bc1ab4647884a27da18fc78f16f906b6209885b184630dc41d86470daa314c39a831f035a21ba3f7c8bd071228e23f6c1bd154910863c38d6684df053c02940d9884209bc06c47eb82a22d723cdc37b14691e5e0a486e08f2b135c2f4476d93da09a46c6476183b6319a13cc7ff04f11d7e2f789728e6322c4657888a8bfb004c00b85fc8ddf0dac26b823a8bfb0ef42fe46e397ae0a4a369ca2506a11b3e3f98993109e33221c8c4a307220cea01fc8cf007d09c613682708d8b263c2f846bd9b2637ba359c9bb164118d6269863505711a964f88b9716d5081e393820680a71c9c02982b4843b085c10e820a84e32f94138467f944a0dac1ad43018cfa30120c6c5f109a60c020c4c18d0311181e1d886068cef384442c406b83ce01aa336c1e708e119ae4cf8b0480a701d402946618aaa20f230ac913122a3652214c17d18910e06214838086431c94190460589ca2d8202ac9ef023201520a7c237029d17f62238b27031218222facddf1c0117a61c48cd083130624149414f829e1b822f1c3a50f59177646b8b1a8873321c21c45d99746385a05fc0ff0c2a02fa2eac9ed09de178c47244ed93da161427645c38bd203ca2c6c03906d603aa2b6cab31905159e6a889708a7b219c68d45318eae334a1b6c9f70a7a27c41b685308a7b10941d28cd28a6324fc3138da88a27109c21684f3976e177226ec8cd090112f61d28a3a8927220c44086fe842b27c431381550d5a085435a44899a5e219c473448193e226cc313856d163e055410ac18b042911b63678b230d01115e1b58a3486db27dc536845706da0c641f185b488af1fdc1b644458ec22442205c63d141a1394302432b86562dfa1fbca8705710ede25c8e0e875f134c335840286db27dc0a6432b8ea229f210ac90d042a073415c430f942a2e4a14bcd231a1904ae4f78b9b0255036624980d884ff18845be41ef90862aa442041c789ca2d9a0cdc7110b120c6a0c8c129051d05962718480829b00dc1d2842519a503e6277814d0b75031e24d898f19c902764f887230ce2159a021c9ef0a0622ec0b78a5d0f362f5201bc9f7074a27dc01b842514e900de4fb83a5008600dc3ab89f7127a031c04e89ed1142066c07c830b03b6122c2208a37171a123c46680d5032e337c0b2843703da06444f688a1032e0c2c64c82b915020cac51a8729150d06464f78a3506562c2c27789e282cb233466f89ed114206446d8839d16361e2415c8623052a13bc27d8b2f0a6a376c2de85c30dbe1b8c0b284cc81f327dc07c8c47147503e660583391836308c04e8b83082620ec61c8037018e27dc02180f913de24f46d18d7f1c22066c0f78389069e0ba414b88c102fe109420740f9818e)) (q (ReplayFast.packedGroup 6 0x544102807d034922fe39489cf136e22fa20fc437083d22fe49c88be9893311c6f74b8f93ea2e3c0a64c4383b611c423a8c47043a135a620c14b165521be1bc886e985701ec08dc11b006603ca2efc5030bbd294e4fa8cb51316294a5c7c2af0e711e9e4fa87a710560abc5c7478d8f1a30aa4d7c691135d2ffe08c8bfe94a7294c39c409593e600e4216836b012930fe2b78a14986728242084c29819a327a5d6c9ed0b122eb2424c851109109de1b8835084af09dc12b4c1d886a10ec5014531874a14c202bc019003e015a60acd0f10c116fe44785be97f71c3c38a8a0497d31dac49d8c1496ef1dac5bb4027919a009a4ecc9f5062627625f3c3670da5258e24383a108e925764ae8963198e34ea5a2cb4513dd1a9631086a48ec3322c3b08c7485ff26ec17f8792916f26f4412483b916e1d9c65787ca8d8f104c41d45df9176177a334c2af105902fe388853f133e02fa09bc7dd0fb61b1c33481368e0b16243824be58b1230fa5f1c1db13e12f8660e8c1697a3384c4f948e58b522392549c7f315250fc6098889d07e220825e7cc9f03c6324a30bc0df01c6039c3478616978b0eac1d88a94977724f452340e993ea18c438e80e8976f16542cb831f164d1d0603e8740976b26c43fb897c97671a1c46f89f0975b34ac4f64ba5927a312a5c9c9f50fe618c25aecc7519152c46533884293bf054c4ef8b10908b314c32188448c2b18544fb47918efe2d7230ac44706f90d0e48c861d0b4d0c3e4f789e70c2a37ea123c9ef116a1ca4123830f0a061e443c7855502de20bc14a424d8ec60934100834296bb1c445ae421d827e051410e4adb927a111c4838763141a314253cc1570fa91e4e15c8a770aa21ae2330c61d041d1866405866082ef0d8c6cf879282bb05740bb429b853637b212cc61904b10cee221833a94df0a5434d8a6e949f01f453c433b89460cea437c9f500f6122c56d48698e520b820d7c8690c8621ba05eca4f13dd02ee05d8b01017a227c4fb402f82a200ba033c067035d0bbe28182ee96cf235c3b38ac496bb14e453c4b5b927a10525a9cd5905712d364f983790072270a14ec29d1bd91fee3fb87fb1bdd069662081a513e52d2602c81aa967f2ed44fb4b35927a291a49bc76b136e24dc4874b339842387a56ac9ef0e52164c18740b9852a251c0b640a193de0e245b780b3016e1d244098a7f13da28d443e80b912ce25bc61f88c704da1fdc408880f13ea27941a08365091627c405084a315aa10dc5234ad582a22b524d3c9a708011d4e1508752821f1e3c08741498292005c6c9848700b10c864f788bb064117b60c285ec83171ad40c586ac94d726f44d88a6a93730c2c4dc4a53855e11422f1c9f70846178a004c939001124ae45d876b158220f42718555128e294a1b9c92b06e50236282804916b1012e046804a965b26ec3b589069657076c3704b27852a1d946484b1783ba19f426f4b1393e218843918a7708952ade53284e294e7109c35b4a6f971617f2536c9f10ad615444dd862715b2055415c89e70ec6244210ac9f1137608521aac38506ba0d523ebc3bd09ad051e149889f028d03a64148a7d00fa03a20f0c94703c10a963c888b10b2e202415289d111150a9649d82a489cf028c51142a58b2e139c4f987910c7a27dc448876b116214042168102845308a4113410393e61f2c3eb810305f20a923d2cd7b1b31139e2cb8a6d09ce27444048597162e1e443b588b10f4a049449d87d694db038406e8a0c93fb154442889b50fee29bc5d249898bee246a4c1c011001e14142818cb70bd924be4de89bb0a4a27c22dfc5bf13122f9a2edc8a1133224bc38a85da8a630abc298463793ea18c44a8863691570c2c4c1482f8a0624ec288407793da132c03b82b489a3134453c8827807a27ca2a9c2690aa51abe0d981950d5d0b2e5e882af059520764fa80fb020e134c3fb882890070a5427e8a18900332b44f94543810e150a3c9ca870f250ce60528c0b06711f4e06f89fc865727d4450832a831b06344fa40b183aa02c2262c7f909891cee1c488bd0ed6149a367c1db167d06b61d88ab683132cd40d640478312011a0b2c0ff02c902fe09180be8c0b0394302416f82de27ba363c2910d8d1ac60f3881c8d3f233c41345fd919e29b22c6c5fd13ed10863f98420885316344f64321864227ba0b6c63d02d90df621489f684e70df413945c58ff229ca168c2d113e9142e28589f486ef24e41bb4401880217122eec10b1a15173666489f48b37173423745998d6227c2261c63b1001112e4f8844b0d690e5636789f4871f200c2ee41d983b22cb21a6c7f919e50d263fc839486670dc41c741c9804200740e441b98c5206e432c41a589c209b40d24303807603a2122c4c313e906ae1e68333035507fe618830300ad06de4f382b90ec62a52053c15103fd010602089f10fa627b4442834d015e091459389f30f161a7c61389e4808316643e989f7036e27d40ed8a3713da1de42168c190f86076c4fa8885069a0d24057878f0f0e1e44053856f16da1cec6e988c1053e01022ccc78713e514b614f8daf13b91486296882e836f0d340db824513e212940ed8ad0848b221405787230f0e2ccc12289f283ff10c42cc41b796561f4c4f6888510f20d34438887f015e27dc5238b13127a0534157878713e61de42168c191182) (ReplayFast.packedGroup 6 0x235430b425991a209620aec1d702b917f645a8618805702dc0154149801e05222e2c7850d3d05b63c4816c8b7719d42e2458589ee02f22c0c73d16650bbe17789ee892b1e2c40385fc865b1e1c19644899022295a235c94b08d50c8e64f832288d730a4191446593e231a4321894c85cb0b9442d43cf93e2319c3618b5c873715644dd8c0c86671dac423402589462fd2011c023004a068a13ac93d087e194a0dfc63b037d089e31d8862837f1ca441741b5891227ca0bdc30d1bd504ee4f683d5197603b2084c851030207ba036c42d186500fe01f83a513ed00fe4fb803f136204ec4f685810b0a1394036855f052a1f4c3b58589151a02bc0bd81b513ea0c2c1cd89f3128e1814084893b16ae192c30e81bf0f9d087e4a38bd0837f1e843d189f30f5e1f7c271821f108206040bc85ba836b2c6c4f98b89141505ee09d89ed0b0a160403682950abe00fc27281bf007e1bb44d8813b13da16042c284e50dee01b42af897d09360a543e98589015e0c2c1cd89f3128e1dac4f98af116ce06d43b5863f02f506fe4fa8b1b183227ca0dac8ff0c3a09d20bdc425079d04263b583330f3e160a036c63b007f04ec4f685810b0a13944fb803f00da0ec4518406d807e1a3c07381bf13ea1fdc4fb876b027627b42c0858509ca26c4523814d055e01b412c8ddb1316335c3748bc9103a13ec668406d93ee291c49e86230a460f5c64e403f837e27d409d89ed0b0a160414a84e50fee2c6c4f989f7085a00fc2348317063d00fe4fb813b13da16042c284e5037e27d43fb8295163627cc216806d131600fc3a7876b0afa27bc2c489b1015e21f469688bd0e7220fc03e8087021211ac0f3831e821322f421680010ed61254504831f143e0ec42328749120a17b40bd8629021206d411343cb80fa1252036c13b13da16042c284e5037e27d43fb8295163627cc00089f70ed615f44f78589136202bc1d285e3167e121c6238a09159e21f40f3806d07ae197447441bf827627b42c489f7015e0c2c1cd89f30fa60f043b585810b0a13944d88a7b0d0e06fc1e5862513ee13940d68b5687971a1c272862513e627dc55583b1079627dc1d8862c87971c8c49d8a6d084a0f2a555c4e50c4a2d5a0dfc55f052a251c57883a5037e24ec31b861f084a0f2a53dc13b13da16142c089b109ca1f4c4fb80af07821624185839b13e627c40d681bf052a188c2728b568d63004c35841bf8ed6203c3c2893b037e18da518c62316ad24c64988921089123b62ae8a0512621f521e5c76b09ca22941f983ca91d328c454a47d3827627b43e98ce09027108c0448b648fa727dc62384bc8e8b255c4a985fa896f18fc51d4353884a282420c42ad83b6053a13ac76b11ae2c6c3c289f5078218da0b8c4ff13e905061b58352827709d409d89f7055a050445e833513ee0e94212840e8277204c404880f0fee157c5ea89f5027624ec4f78e1318de1cec4f9414193ee109413a83a50ed612dc4d8883d02e21d140a0840f052a00045044745936227dc1568275096e0e943e98744837f243c0df839c8fa70e9451d8a7b148d1d163b5883d02e224ec21287cb02760c7c14a4335988e219218fc0011412103a156c9f704ea0e9425b89b113a2164c2ca859711622df418f874513de1394000833503ba19f42a9848702a20ab44fa4335839e10945048b5b055e1dac24d88ed066a0f3c37186e58c3a18de53c8aaa84eb26c446c868f04ea2d8c4fb80e701c60e9449d87d30c46054c1ce88a507e623a421283cc84eb27dc46c876b136202bc4a989c9139a274437b86e912ce2a3c4fa8275074a109453a42759276188c28888a50cb613ec0e182750e5e1b9445e884106a60dc41b5863713e5335e2128a7494f7311c53d481d8fee0ae4269881d02f22102664c07b09162d7a02dc9f313ea0aac185805a96bf07945af4b63893612145da89f48a132d8c39344b799920c5c43288bd015e12dc4fa8509010e01aa668cb350a21332625b89f50fee26c40578b77010e0c5c03544b7999222c43b58cc91012003400984b7136202bc41e808700d53326057800d00262cf246ec015001a364c46e4cb7855e2aa21e7cb5b079d092e101824b0d690f3e488890507e60f3a659cca703552f2e4788bca995b24ec06241479412051a653c099078d32960ed8ad099430abc0a64c9993ee0e946124c91941a386a647ca750f5a282c49e8154991b27bc5ea8de4956b1b5c55a837106b1322e157875708a11816073855f0c091c263838a910e111e966b588f10f49321e4f784fd0e5202f244bc8cf112e07ec58d4a7994f21f2a2a6c7870a99197645e85a30ed6157c32e44e789ce27b247ac8f50a91320e2458479876211e2462c54919ea331c4624b7986d608ea437c86f13e928be4f78ae7145e0ae2570c537171d2b164f6806f0ed9183600a860c8cdf079c6c9860d85422b8224ac0b316f222621e5c3cb02a6183414a855f158a12141e742e393ea01cc337426b892a09ac1b282e2827f0ef409f4c77913e28ea63acdc513dd278e4f6858913c531564de89b10b3531465d88baf0262048461a4c4b815e02ec37f46cb8d9608f44f84c4386321fdc23849b793e227dc388826d074a121c4db8185188526de4fb83a5084a103a158c9f7074a0ac2298c4250a6110161dd85e88593076c48d82c904be08d420241a5884a))))) (q (q (q (ReplayFast.packedGroup 6 0x157c3a34081835a27c202fc05f13de020402e418993e21c8c14640818102038407280e701de0abc1d88001185a27844fa836313b20562040c3b1000202040f38158810310b41d880811c2627d43fb83b10ece00044c5877902b2291c4608317069e2b1469689b1117a0f2c5c74081993a0f640c4405f80ba017c040833d13e60ec4000877902b2003424387f083132b4418b831e82e30dac36940819276140c01f805d07621d9c0ed89f10a3e28a404085cf1832149c4f940818a060c8202fc05d07620f8c523405d81c2039c1d2805f0102017c1d2805c8103157c3b388d70f061e1461289f280bb07cc0f5876711ae0004040893b13622d5c59f861d031e18dc18b805c810307cc0f5876711ae24ec4f9838f02ca27d405d83c10931017e10d83a50426203c02f82af01020abc70989f50e9e2a2a040c9f30b8a13fa02fc76711ae24ec0fd89f1074a086c0b881db0c862d5c30e89b1101e35fc649824917360b9441d8789142e327c4f682131b460c8c5c18c69183634bc00080e501ce18143c2821f1c2227cc68d89f51ad230643cf8c85111217bc4b9805f0f0a27cc4078001095a0c5c0ac405f98a6316c6388c3b1a4634dc4018d891b362eac257805f04da1c3c38a8c0b0ef205642198a471182021418b8899029a34b41a7808100fe0b4445e838d098230d434089530bae0b24410818880bf34bc649883b18b631c461d8d231a6e27d44448d6916ae18744d8803f1be6306c2b48645185e017c38f872b13ea24ec2248953139229f44258a0f0b8224c464e405f8e02255c53e8c7309a6208460f81870a92361c6b98cab1b0a239c02f44ff884a334a02fcd9711de017c255848d1bf2269a256c0e501ce07ac10f8a3506e22c1a109c76711ae0384073851d0f1e24ec4d88b5711621b920fdc9b30ae505c610d88d70ece07ec45e81711162039427f80a313ea05040f089f282e320543fb817083f700fc49d876703f613ec10988d70c9a2d5a109c21312ce25bc3ae864b0dfd084e46b8767093107ee10d83a51276235c3b380e501ce149c3e587cd13e632bc0fd821f08ae30644fa88470af62d5c4288213010e18a431387b70e5a1a8224cc93b108e15ec5ab84490c3a14a2124c21b074a24ec3b380e501ce140c39488bb1a72149c3e681fb043e27cc60c89f518422ae44d88c00843727bc45d80e5127627bc281868501c21d9c31583a511ae000469c85270f9a07ec4f98b3f0c7e311c10d836b0ef21b4a10dc9ed184a27bc0ed8503127600fc3948c210f021d14124821b0d1a1cda0c4c1891a4634dc6f98c53108a190c47a8d731b1625e447388f10f4a12646ce84ad00be12bc2468de9132237e46038d908f4b2f2c3d248b793ee0e94580487d8dee361c098868090c31d344a2458193de140c2c08b4490b7228465a4419885a10623cec79d14bd1f4e2b3881f0fa5215e672847108ee077445b48558afa1ca4509484181522cf2230c46110c920f66058412846f08dc631483b983620ea413ce151006207e6638d36901727bc1c48b68805f096c01748058526227c51342cf93e6108c16740b1830602c2119c9f5100a08ca167c9f305e20a9c16747b588060b720b0c63b103d00d601a816113e51bf64f683670df913c627888268f17241c1b98cc48827104c61b8c3914961b1a356c8b10c6d1a364de84a5121d181e01f8c3c8873372c61d878b0c8610e21d7c367138907160e28c36809b01343294265909e2cdc1d7420f8c7a083a06ec8cd01ba27c425283ab0b6a27dc1d58c47084a103a06ec2650d1a234446780dd0c0e32b2346c55713f1181e1d5862c8b6f1e2450b44bf8c7a0e4a22fc4a503b6320a132c2650756291a21dc1370f690f6e4058b7684cb23342db83db07560f8c2cd89f50632117c4f989f7087a0fa447d88f7067a27bc18b8315107a22f413288a113da028c45342658d1a23341d583e30b3611d424d83db13ea0c644f987570e7201f44fb843d067a27bc21d84350a6a27b40518607090612fc13288cd07b60eac18a8317158509962bb803b09ce03c41b0826518391a364fc82bb028d16de47e88f703ba0f240ed454d9162153222fc8cd0d5a0f8c47e88f70756210422f83150b6e0aec4fc868d184d21061d585b48d5b0eac46683db062e0c540ac45b783ba275c1e4443998ce361a0acc15913ed0f264f887230d590566216815885230f3452d83c8851b00fc34386fe851727c4634864318e210e2143c93f0529009e4e6828d05160a1c14885b7004d0bbe4f7859305dd20ee1728c23187220be6058e18903b27d43ab899f0ada2e42235c94908d50c8e39e87891296285c1914811887a2b6a401cd5318991f7e6a98c4e8fa7354c4b847af9aa2313a3d1cbb912b91e865dc8d3c8f3f2e8c4ae478b9912305a19cc33918c1002e19c800a814b029462f4789814a318239ec0a50015113e22788568def113c43046ed889e3172209c41310a906be209885a831306240d7452d8a5a27ca036c06d13ed087e657821e8d9f31dc4fb468581ce20ea062c6850d06031234fccaf164d078607381e08ceb19e4589465d97aa200a262c7870989184e46c8a30883f107c4fb413f82fe04fa25ec4bd13ed015e30989de803b007402b462593362e021d0c3a10d9d059607d81648c331fe45f9417b816605ea302c0e10c091836008860c8c2f) (q (ReplayFast.packedGroup 6 0x337c48b8d03077227cc70943b99276233466f8449122e340c33189f10ed6184c0b6851d0abe15bc3628b2f0a420ae427184fb09de1f3446f88b9115a378446389c90b521704333851a876f153c2f085de85c727c43218c6918a62e0c4f684ad19562b2437b887d021620820e6c9f513da07341b1842d05c627c40b386ed030a18fc1db84bb097227bc057809b0e521d6419e83b9127630821dcc9ef0a060fe449d8d57153d07364f983db039a059c4fa817b13ea0e7c0f98a47052612e41f383b887b70cf44f742e3885a0d8c22a86ed146a06140bf84b8839b27b44f9816d014e14742b789f10e46309c50682e28393306c1ed81c903990f6e6978c1b11ce36b40e643d587b632bc49d89b5101222c41ed876b1016246431b43c587aa302c227438f826e160a171c93b119a29b2053c0a7078a07744fa8c8113ed029e4fa841505560f14347869113da0d8c17189f7092e24ec05383631616282444f85290062260c4a380b9071e1d9c4ea441593da0f1434889f30d1e02e44a389f7074a10940a889f5092e0f1c157860483ff10940a8849704da07fa1fec76709ca24ec0fd43d587aa11b21e2c9f5082a27dc1d280a6861b0ff41e242e393ea0c34171480b936a24ec3b5862709ca244220ac9f7082a0e944fa8b0b06161af40c28572882b27cc4fa841513ee2c2c19e89ef02f60e945048425081d201627d83c10c5d10564fb89f313da05b420a844593e2189c49d8804882b27b44fa8497073e2b3c1f98b0b084a27c439189f302da24ec31389b307ae062c20a863f1412055456b82bd057213942224805984e148a200c9a5080111b66338c7113e230ec23684388fbf0ce450b479b92ea17443bd8de7134a37dc705879a8f97288c5ce8b548f5f1fcc0c6438b87160ae23b0c85f0ec21f2a342c7af0fbe1a123e9c5670fa61f7e4338b9e8fa327bc051880a831f1dac0c7479b8f021e6a3e5c75d065110fe4b98abb0ef610fa3cdc79b06511ede51288988b4722ec57485a28f4b27dc0be85728f3721643ae458f934a1e6c2c78df28a7b34bc4b4853d0f3d1e863b28af88f3b23e4703448d891a26523cdcb8713291e466c489768e7b1cf44a6400b801625323c4c73d12951e0e005894a8f0338f44d547619c7a25023aece3d126908760eb821c84cb212c132474f802621020f9c1f313ed1d1e21289f686430c844fa41e190b627d2072c0e503c10c2618489dc845308a44f846ed963227da227c413089d09ae215826a827f079409f46c98c7e1b22209c4130dd91cde03a82f68e0f1c4433c84b085ef076c24382f6886317bc4ba438f88620e3a372c0cf022515e62bc8c908d9f1e1c51a46cb93e226ec0998ab68d8b184c05c45f993da223c4f14499931217e424c46a18f9a2ac43e84465801611922eccd1913e634bc43385d88a97272c2a54273885609ca346c7550dad071e4f6857d020e071a342c7af103e1f7a300cbb10c022eba337cd2f013e174a325c03908620a846b64645890e206a315cc7f0d9631f2010c021003e1e72312c0fb01fe36aa30fc10b024636aa29bc9f509a614da2e9ce150a7a15ea2a5c8930c4914be2a5852f0ba5055e3c48761179d050e0ab81430f5510fe5d58e3d1285106621f83b1083117fe4468b9287b726ec2ab83da8a6f14dc3fc88a8883305f420c45f789ae0e822ebc18b057109de44a82768b1b23146b94405844a163420241c598460712099c9f1137604ca0e3c10b038d0f6663483d913e115b605d8926850b0a146a5408393de028c04142c993ea2284157856d160903be2c480ee825327d43fb82c880c304a403040ef93a203ba2decce10b79173e1b183dc8af7348c2bd45bd8f3616f22e2c66f1bdd016e1d289f30846016a1eccd8f07b1162e5608dd68af71e84413457393ee0e9457f403d807200f45d6452993e60aac4e388048a3f31e44f841199b023844411411791320a4a041c9ef0106046408b406993e20064034451d8f0a2182279ca5913e503be40480ee82970a4c50486d480cf052c03344ad93e231a43218da0893317dc2f985ff12350f6663883d58c8630ea1e5c7f30be10ebe250849d14050e3e15582d486fb164c1c9432180f62cea18fc9f70026003c0bf86ce85931b144fa413b93da0f54078813b007613ca112c9f7088e291a026c505009908861108225021909266c98490843f110c501421b8e0e17ec2c541f3884a07ca109c3af13e907ce0c28b1883d7311c58c41cd8d8e361c6558d2f11ce31441e1405f8cfa386a02ec05d00be32544f9405b93e627d4242836300b5071e3c889ec831f22ec4c2405f80be0e9407080e7084a157c5b38cd281df2254196405f80ba063c07789ef00be0394073821f1c2621844f9418f93ea1fdc3b380e511ae078464a89f281df0e94077860500ba1e1453a842d13e503be02f81eb0e9a1d3c4f989f506160d8c1ac88bd1a710206692885c80bf038407280e701de017c4f8851d11ae26cc0e388e312761e3c3b389110c3e1ab202fc05f03ba22c455289e113ea0c2c3b388d313e61e3c02e88d7010224f41be408194f2279c224868d1905017e07380e113c227d407280ef11ae274451088e3035a24ec224405d80ba017c4f9838f13ea020402f89f300ba26cc31386870e46063c1c781ad13e9063e46b893b0ece24443c2816501c2039c0c581cd0572) (ReplayFast.packedGroup 6 0x28d41b885dd13922734523893d029a0abc53e884b109e08aa090c9f7193a183424385e3127615cc5048109188e079c1e984788213184c3138cad01c2148a04fcb9b13de10e41e28bb1175e04c4090868080c301844f7809f067a27ca04fc0a700c227b44fb87f713de1ca42be8503074a24ec59f8c1903760b84600895b12c22152030c9ed014e0184348868f0fee25b404f80e513e5027e4f8809f094a27dc1d889ed014e12a403086910d1e1fdc0ee8aa102ce10b42198a470dda10d46238a3506be2fd41f4822e813f2e0c6298c6900c225844ab896d18e627b40538aa10d221a3c5ab861d10421fdc3b5893b121e042448a815b173630544fb805d0ade0aec3148df31a5e20f462d81af014a033414589f10c8606d404f878908b214f43e9888902ce384c6b4866f12ea039468d8d231a6e368c70888df027e06b464984d71ae632ac51a8d7706e22eac5bf84af0c4a239c47885d10fce061c200410980c2255c4f680a713ee27c43fb83a5021106b66498d2f18362e0c0d682f2836b20f462d8c7118762ecc64941ad98161b1a072c0b90eca03920b3c589111e1cc20adc8c302b5018603088cd13da029c030895512ca0eac4f889f700ba059c4f680a713e201844aa87f7075604220b3c9f31142121c4fb81db0fee237c0b184ff193a14c4362809900fe00fc1198237118e2c2c0ff410993ee2cfc2f1848703b605343bc8753188e23040ac8d2d010a01fc44c406193da029c0848167131627dc3fb89f111be06d40d6806113e605b445087570a3a08cc1438a0d0c2e17ec68389cd139213ec0348667099906d66978c53170620f462d81af014a03341458c6918e227c432189ed014e27dc46f8c931876027c3c484590a7a1f4c0b388890fee384460d8df306260ee449d89b10dce30144f98d1b089227444e68d23122a302c6d18e131a6e056c3638d6905e6200c5cd8d7312ea07246bb88f117561744257848d0fce382456f8e051bee061c6f4406193e212944fb83b10952237c0ed87f7085a10cc60c8a470dda17ec21a8c4713a227344e4895b146a11e41af847d045a3074515800700c1061e6bd84aa82cf27dc053810913e201740b389f713e20e940848b3f030e311c1d0418792760e9460c8b57089200fc31483a5090e076c09f8c9d0ea610cc6238a131a4e0ffc4608ca513a2097c69a802482cf27cc0b189ed11422d5c362803f1362187429a861912760e9464e84250f72282c6dc4163874227dc2128c470dd9056e3b5893b13da140c2be88bb10921f3410087bd04ba1dfc15c8bfb02c504264f889f713da029c396872b152e1c7c08487f703b6061c0d6815b13a227244ad806100d1056e053810913162ed2034c98b13e605b4450875714fa08cc2018287125a185c2bb84ef1a0d01864f889f702ce076c252806902b60ec42548433085a291c3768417086a311c0c28a3508f20d7c23e822d183a021c042837503de056431483e504ca0acc32c8aa9056a141416382c5039601820c3c7f70e3e1cac49d89b1180a11244e489130b82100c1ce88ad094d0426084848713ee0e7c2128acf07ae1eb2084c1b513a21ba436f89c9030e1c7c395872d13da029c49d87f716ae26c43b584490c52187439784d3117a22b40f7865f010e0ae4114853b021213841bd835908cd06d60c3872d13ee029c0da8425065506d63fb871f0e562d5c49d89b1176a1dac30e84491302261c39788ad140a248464e41878e522e6c38f872b0e5a2e0c0d78c53014a20f4066878918b60a2c22c853d18d231c44f8864313ee27b40538d2f183618943008add030e305466c809f0fa60f6c4e889c90dd6324c2568d251a6e15243428d7f11121e4455d81b503b6121c252806907dd06d66d18bab1bc61dec4448e111be60f5465889911c122b7c7028df71bce17446c28d731aea35a470981b487b727c44fb88df12760f6a1f7c00307dd0f562fa84991236100c44d83d487b727c40018a970e5a27dc1ed874706550f6e243844903b600fc1d2870104da054459c8ace87ab1fa445688ca873b1fdc396839d141e1aac0f743b780fe2b4a195c9f102ce0e7c0ed8c9d19a612941d086450bee02640348c4700560ad2189c93b119a337a0e6c4d30655029e4fb81cd014e27d44f6831313de1ca42be845505c20edc3b589f113ce076c2208bc5146d0c4e053831307aa076c33189f087ab029c18989f5039a0f54709848b06161dac4588be9127611cc23889bd0756263466f86231716162c56086371822153465784f3057a00c45de4313839a0ec44fa83d50626079c523815900220c444ee83df13b50c4e4fa81cd07aa0ec4245847106220c4c0ac43d593da07344fa89f3061605b405383d508be198c28f43d59276122c4f88c270e46198c4fc84910762077423b8a6d07c625620e6c1cd13ed08c62be8729076d073605389ed039a0f6c1ea83f90461072660d8b830d8e27c43218c6918a60722118c8cd127616244fa80ef11622024224839d19be091c5f4876b13620d8c2a18415127627c40ea82310e5e000c6088727085a2d1a20ac9d118da24ec552872f0c6e13ec3c786a10ade1ef46f0897a83930b8c0e443f993ea0f544f881ac87ab07344e889ed014e1c8c34383f9120217ec31d83d487f3029c331872107b707344f680ef13e5073605389ed039a233449d89f50892))) (q (ReplayFast.packedGroup 6 0x27bc4f9800513da00bc03c83b9080a27da03cc9f301de27b2017c9f704d60c2c24589ef13e600140308389005e27cc07789ec805f02841a78341016602dc3a48b8d148e2cd42218437028e127c5fa8a03147a098c017827b00f21bc40a2833705360ad40e58190828f23344f8814703f61d340fb8b60828f309c506801a80af125439285890c4e1e345cb839b047a28f403e8b4b052a27e450684c91a4e015a095c25b01762322093c1510409045e4f788b51471042649e8cde81cb22ec40787a0819b1e1c1a740cb874a3392058c30b064e28d2056c385015900164fb800502fa15ca026c9f1052a2e5c310844a803b1754522826d003900be11a8a06803b01f4569401b93e21a1c4f887230901001603089f700360134002839f087a125c0ef8b0b06a50016026801b13ee00bc002801d13e2189c1d58b56805f078c640401d94820132002c06113ee013400d80b1075629a406581d5092e27b40a8818304b6237c0bb8a8703da1034017801d194627bc44a83b5000a0694590890a8197006c026806113ee02c41d383a9165229a42ad8383070e075424b81510306096c3e0826b150e00bc6518bf505520c32058ca41009902b61ae835a808b039402282b480a3153c2d7404d80c227dc05889f70036013464081e7161628242b9404d93ee0e944f6801b00c207b402689ef00c2006c4fb83a5096e01444e88189161605ec504857280a309ac58583a509fe10940a88389061602941a08051002607944e0817f04c60d4c06581d1043d0146212855b06b20c9461880511412103a052c3891182156a026cb0b02a21ca424b84b7166a15a41368a3b14120af420489f1015a2fdc272401b809a27dc00d83a5084a1adc0668627137602946238dee819b0e9424389f1188e3392052c1dd03b62daa026c9f700c20294319801b13ee0e9427f82af193a121c4fa89ed009a223c3f982d1019a26ec3138723074a12dc59a81550cb6356415c81c110ae311c51d40cd803627dc1d2848713e233946238572814b0e9427f8c9d013210940a8848703c6060c12d8b48813f282451d404d9ad22e0c0d78c53014a20f40668c93193e11ac62d8c1b18161b1c04f87a30bde37cc00d89f7074a01844f784b7173627d46f18da307122cd402689f70036045a026cd191a4615ec44489750ef604243918627009a35fc55d8bab1962049c4f783a5090e076c2928ce50446088418a8317016e051a093c12b164635cc6c28e110f3504264fa888913da27cc4508d191be6006c4fb83a509fe0abc60d8b8318161b1c6b48de318a627c463482e30c86076c5918d7f0ff635cc55d82d11b0a2eac2e88cb11bce26946fb8af30ec238143ce85f30956180456e818681cb27bc0938bc280471fdc30980e48037006c011845513d9006e4fb83a5004627bc39489ed0afa27c44fa89f700c212dc0848a410ad209b464e84ff03b61d1404c8ad304be01fc393837b1142006a084c7f713e9008e4fb802300c20e7c21e8a4681630e7c21e8a468047008c4fa89ed01620eac59a834d021102c6011862716ad008e030831f13ee10940a889f513da27c40588487193a0e943fb803f097a076c1e384b7004627444478b3503d60722011c9f103b6121c1d28185096e054421283c7007e27d43fb8c9d0712311c3f88b350f2a28d41a7860d06e227cc011896503d5008e04c89f103b600fc4fa87f7090e05446a481e90046254c0e6807f0006081a011c9f103b6312c5b688630e5a097c10c802283930abc4fa87f7111e0b444e8809903b600fc2438d4903d225ec2fd870f0e5607220f5c95512da2db41db40b1863e29041d380b0804727c40a880230e4e121c10541e9936227d43fb895718e601fc5bf8d5d0e6907264d887f7176a2db44c3825f195214220d6c3ab1209061e1e188ee82ef07544f9849702ed04862df89ec814f348415c406193da029c090818713e601840d6834d03922a1433141ad80c227c40d689f6839324ec062c897141a03120c3c1c913ee04840c3866300c206d44b541c98242061c03089f70cc60ec40f38a47127a10b450581c902b2000406241c98cc60ec40ed81b509bd0316331872301ba031453641b5885a07aa0d6c2b1188e15ca0c3c9f713e201842b98c4705610086010861f1935056e56b85d6818303042954121824227dc1d28425141504864fb81870e46048403083a5090e3274212815a8243029c03083a5090e24ec31389bb0ed60554090878b1939061e4fb89f100c20e942438ce5084a311c207415b8f5a103c1e98c4708ed04864dd86b30632310c67281dd0315045e1d28423081e121c3068159188e19b2034cd2f193e32142e98e15187618ac1834061814e27b44fb80610e4604844f9816d0fee0d3422a80ef02ce0ec408b898b0a3a26b450680b916ea185c31089cd073201a418581ac80d327cc0ad898b0fee2284683866700d1045e1a689f700ba283439189f3017218841cc82bf02ce0ec422a88a102da1a1c29884ff03e6058c28c844b010e07a40c384d7069a28343fb87230e8a369c03f89cd1392099453e8b0b1b26230408b41ad93ee291c51a83270299061e0c18425081d059e0b683fd0d89056e4e485da824327b40538061069a0484331872113da029c030834d13ee1a1c3fb8121131611543918663076230642fd89d11c262f2421686ed188e) (q (ReplayFast.packedGroup 6 0x24ba0d0c64b13e5064622c853c831b27dc59f81851bb106263f98b6e830f27d44f6888f0fe616245418d0682cf24f452340a7814e27d20abc9f5133e1ff467b41299a2a20b2082c4c7165e2f4a02bc9f713da0074258863f00ad03e61658828816f1e3c6824057885a1bb2010c021102d007600e805703b502c6140855c80af04a404e816713e604a400e81dd13e21c8c36589bb01ee2094313893b016e1dac0828da313da3844058881d1bc627d41a684ed111214fc4508d690d862e0c0d78c670e7a219c6978d19116e061c649883d01f215d40ab80570be6134c15c89690bb21fd43a88c45096617bc6bf8699087e13244798df2830f27dc1d2842514e902de05889ed02521c444f9803f016d04164fb89f313da04a40588589020902c64fb89f113da27cc0b3872308aa04a404e830b0d862e0c0d78c670e7a1c444338d2f003a077468c81870f0e1e146d18e1115321dac4dd893b0c4e309c2a88947141a168457a8de3100a12141d285f3116e19cc6bf8a4719260c6c41e8575007e055c4b48603190a0f8c2b38df30f1610fc51f85d9016235aa0c3c9f113da27cc0b3872308aa04a4388801d03ba1dac3658583074a10945058af5078103e64f681290e2203e44f9417b8c1e130a0bbc2411875059e00e89f7097a27b40948c57008e076c4f840478c7e1c44023831a82c324f422384dc828f27c44dd818b127a111c0aa8ad913ce2042094c005003a076c4f88663016727dc1d886330c5a0182056cb01141615a2017c41318e10076017801d01660274056896502c618745ab40ad93e60074017812913ee02744f68689103a167449d876b015904a61d289f6813f027c4fb410593da225438889f50a7e1fcc5418531031902960bd89f0805f27b400e8711016627cc4fb83a5005e04144e88aa112ce25944ad80a500ba051c05b830b137204a425286c5067a24ec299852113de05841bd8a3482c32a0c15c87b9193904a64f9801d13da04140a389f10912059c4f9801d016627dc0a389ed020a27c424483a50e2202dc4dc830b014a01744b289d1005e1284506831b08aa02e405d868b06aa10940c1812902a6095c1f54147807e0412052c0b3020a00744fb802f13da27cc01f83a5096e1c4405b89d113da315c18f805f13de2c2c05240b793da27d405b853f11422a0a082c9f7074a10946f78c470d6d00be4fb83a513da007405989f302ee27444e6896512b62724017830b090a041457d803f049a05841dc89ed063e0e240528b4105460adc0a3410593da27cc00e89f702ee04144f8417b98ae12dc18d417793e6320440e416193da27bc0e3872907ed051e54a88e513d900964fa8403004904a61b2826106ad02ce4f680b3003a1c4430389f703060e94323840e820b14740b681610abe33ac05c40f793e2154435f8598816f27d44508128805f27d429f802e816727dc1d28573188e37ba056c92f06e63272050c9bb0c4e1c8c3c9407993ea134c450853f14860ae418c80c7188901ce49d876b19be18741d58c551319015e4fa853f1142300c4f8809d0cea0d340c6874b0171011e6238ce0804b113441540238e461c1200ec01d13ee18cc1d8862d00c100764f98023067a27dc1d2801d13ee312425e401d93e6011c012802313ee0e943fb89ed114200144c588cd0afa291c084801d039901264e68732808f00944f9802313ee0e9402380050882233412689ed13161fdc4508757032e1ca44fb857d148e10dc084863500e60b82023c9f10d0e28b2012c02313e60cf44fa80a10b3e26f44fb804707760ef41d589ed004615f400289f30e52093402489f3000a27d4050859f137a122c03c804707560934011872913da15f402b802505c2045c4f382b90c3a182a024c0a5117624ec1188cdf09f100964fb83bb02f6282420f859f07760ef4135830b091627b40bd88c1136e1d2405680490f6200942788517147902864fa844113ee01e402383bb077a0eac4f680230afa00144f98729049a028405288bb04620c4c27c40a188820eac126872913ee15f44e8878d116a125440488bf17f215fc05088df187e1f142fe40a185c2045c15c8cdf0c2e24cc537897f18e901e64f886630009011e4fb89f513e600144f68a37077227d40238b8d000a28dc46689bd13ee27b401189f3148e10dc0848729049a333c039c9ed0afa122c5c6877f00e60f440bf821d042e09b45278a3c80e7128c24f8a3704d60c2c002838911be01cc18589ed07122d045c6848b00061754522826d00fa374c51e829b004a0d741ee40738572153c03989eb116a202424a878d187e14544d740738682156c05280251406041407b829b04c60a3c0e58dd2808f27d451b802313e21a1c516402f93ea1fdc0f0402393ee0e944fb80231bde311c2b94023800a00bc4f689f313ea22843ab898b04662334011402f808e27dc03c89ef005e28dc1de83bb1182167c4de89f3000a1dac1e0893b1826193c293404793ee01e40be89ef005e28dc1de83bb1182167c135830b091627cc00289ed03da111c13b80b5083e10441ae8047004a198c4f8404793da28f4039804709e206845fe407993de27dc0178a37077a0eec460859f04d60c2c24589f313da01841c481ed04ee02d41ae807902f6127c2518bbd1412012420f81110f6200945ed84f114aa28f203cc9f10cc60012017c9f70616) (ReplayFast.packedGroup 6 0x13e1d28723096e0a32003c9f718ae1e940038d4f13de27c439186710c4e112c02a80f91156013c31f84bc809f1aec31382170e4619c43848713074a013a02ac00713e21c8c33880f90f0e22c4365876b0b05001e4fb830d0f4a03e400389ef00aa19f433c867b0d3602c42c98d65074a1fcc25b872901962c9407881dd14d603e445a888d00021d2c2878db7010e01f418f87b7013d03c663584eb09fa08d459a81ba8163015433e8d6513e9015662b87a5000e03e405889ef00aa1ca42c98425074a22343f98573148e282c0428a13127a053438483071396273c157870d04ae187402740b198ae001c4f789f500aa3592042ca3b030a02c202ac3a50e5212dc3bb4007800e18fc2b9404f93ea1fcc59a8a470cb6064c0a6400798ae1e9407c804f00aa08fc10b83a513ea1fcc44680a3071211fc186831f166a291c05a8083018e10dc1b08085139622144f5847b18122d0c0038267171e053403e853f055e03c41228a4d0f660954201408598ae1e9407c804f00aa08fc04183a515360df42ca8597007e339423d8c09168609ec08880850a0a1b8c2888a62847f1dac3c388b112761f543ee87db13ea2d6427d8217074a0c3406382350c3a0b9c1cc81c3038208fc4d48af70aba1c4c384423f920e08fc4e587b511d908fe3b58787116224ec3ea87dd13ea2d6427d8217074a15cc6238b17018e1c245f882350e2615742018507135224920c9c2af04ca091209ac59b04d201ec245813481070a2419d405580aa18fc2b94055809e315c02a8a9b13a2359202ac03f1ac9013e02787290e5a064c1d280830712028c3e8847f061a291c02a823b13d610dc1b0808508f6302404f8b4304ce0a7411f82b483270e940c989f50e5a013c0418a970e5203e41c480a30fa211fc1868a470ae6015411d80c7086e0d840428a09053a0ad41618235050a27d43f9888d0cfa00fc4d8897d132e2b84272428599ca11ec6048b4304ce08fe11f82fa82e3114c0b841939156013a09acbd9028a064c09f40b1863e3762041c4430721013e07c871f12761dac5ac864d0f0e22c42c187db0fba058c14283a50e560c4c4fa844d009e2e1416484fe809f315c07c87a50e3e24ec3b58b590c9a1e1c45885830fb61f740b182850e5a1ca4282831313ea020c3f9872b089a142c5f680a318361c8c2328c93173620ec3ef8c9f032235a46bf88890ebe02c46f18df30fc2192461788671a5e21b41ec866f1576114c4c881d506521d740ef8cb1009e36140648aef1a3204d40e785ed05420bfa189cc5701f21c7c3b58b590c9a1e1c458858302c61cac6b280b18ed622c449d89d10c0e202419985a70e2602c2142c54b050a304a186cc470ae50c1e4f784f7197202f216dc9f713e605640498a1a81f303e40e789f2836b15ec5778abb01922eac6c281b48597073c4f941d19832066a0e7c9f7074a311c59f4021819200842c641b58ba2073a0d1c1b513ed05c64c8804f03a104ce4fb83bd0ef103e64f9813313e627dc1d28c1918ae068c4f887a50e4619c416589f305b61c2449d815513ee00e4211862701f104ce0d089f702e20e943bc40f982661fcc22584d30d2603e210bc9cf042d0c0e4e8828c85b727cc01c837913850b2e4f9803913ee20644fa41cf895e1f9c24681ce83a332c40e7c1d5059504660e881190651068e0e789f6809700e4051836b04d22a2c2438bff09ce068c153804b0799073e4f981cf05b60dac3d2835906a2115c45e80a9015627bc3a48729183200e42168b35148e0b346fa85031aae160216dc36b015e0d420e7c1cf13ed0b2e0ef875d0651073e4f982cb039e1fcc01c831f0bc60534150836b0cfe0b6c4ff410386d6040a17fc3a50d79073e0e783a5090e3392179c63d174d073e16589f306d600e44e8867d074a1ffc4c789f304022ed40e786a30ef22f7415e818505250b8e10089f90d3d0b2e5a689f4858f27cc1b5803919950b1608580a0810b172c04286e4856322344048b7d06590a8e45e88b102810a3e45e8c5881ef27d4338893b0c4e26ec3b58a9908961b2c07b81650d761b042c18793133a22b445c8839123a11343f185f0851727d44cf84fb0a0214dc4d68286850324ec3b58537106613ec293422b845627da13bc9f7083a10d43d6426b8bd60e2a0e4c07d0b620722130c55514dd037649d80dd14d908f6313823c84bb26f44c640f98d2a03e212dc8b11a3908d611a89f484af1ebc4fa424d884a05446598ace84832e6c017cc0b005d08f60aa82fe846f2e2c2978a6e846b22341e54233911235da0c1cc99003904ae4fb8183025508ae1d28b3e845327d44f6877f09a2134c07c42238e222f02034cc9f00d103065cb80c1052905de10782ea80d319bc0bb8068843f087c3c1422186721e0a10fc83d067107160e28338842f22cc1bb420b93ea267c346420793de22ec2c0420593ea267c66f84d4840322c45f4405193de17840284081810216320ffc84b045507ee333826483ef368c45787e683e729dc15c861b0d7107ae4fa810702161fbc053871d06b107a62d585a50e7d079e00880150f91078e006874e838b20ec17281c483c3382c33b41df9c1219da0eace110f0107467088922839b159c4b941cb9b1e330a0e4c30313d9071e2de89ec814319c4050412b83aa04aa022c04513dd03e645480f8821310f408441a59362)))) (q (q (ReplayFast.packedGroup 6 0x32402a869b008e0eec14f82b70ca2193462a8c12808f27b45f58a6e804b00744f68133008e0094670857d062a00a44f74025804a0074023805113ea21440c180fb0216041c05089f113ee04cc4f687110a7210b41d285e3039e12dc063808500520e240e382a103ce2ad416b87a905f902164f687110a7227bc38389f5021603ec08389ed13de17841148c87098d014600e89ed03da384c59888bd00a1011e0128a9113da1c4429c804680f327b43888539112a161c11b405f93da27bc3948116808f21cc43d888109c206c40c0850c804b27b404289f50a7e0074388802501e2011c4f68a91111e2a0a023c1cf19c203da012c01d13ee00942b98185074a18cc0e78047015a25942e24047817e27b4042801d0c2a060c4fb8025039e33846d18c93170620f42b980470fbe327c0d7832313e20e9425b85e31bc61c443198df3026627d429f8d69085a01e468d879f00be00a415080cd03cd017e6498b83107a1f7c64f8c6913da27bc5cc8b1d0692386c02f802f0cf235fc5f080a4819b0b5c17e40bf830627b44fb8573008e27c44e8809c815b27dc1d28b351a92327204ec9f7003a073c24380ca811327d43f989ed111e14fc4fb84d3194220b2012c9ed010a0074388813313ea14fc2d08025011203c40148001062a2cbc07b4089810a00744f689f5011202fc30e80250c6627dc216809d01720eac2078c4712ca033204ec085003a18544fa8089013a187431989f713de0d240ed83a5039e29ac05640f7946a0dc45414029803a27dc2f48795188e00a2078c9ed13de15f443440cd97c611bc3b5825c8173007431989f7026610b466f8109166a10441dd8c470bd102b659a817681130214012801d13da20742d089f5133e14fc4fb842d0572370c269808917920be410583890ff21fd4263871d13de283459784fd059a1eec4a7402593ea267c4f6881d003a1c44319853f13ee10b4548888f0fe6228c66089cb139e061c3358a83160616a4129884f0c3a0bf459b82f90c721b440128933040a236c16c4085803a27dc21689ed010a384c49389ef015e353c3888729074a02b46b240a593da27bc39482e10be619cc15c875f0ec61dec4c881d506521d740ef8cb117562aec2bd8d1b1276251c6fe4085810a2a444e889ed0e2227dc02583a50149021605c801d0c2a18cc04286f50df61bac6128ba502560eac66f823d13e10216042863f097902164fb89d113da066c04289f0819300744fb813306160d8c02a83bb0a5a291a05cc9ef1a9e27dc4e88085874a0212044c9f5133e27b415c84d317921d5418c8c7a810327dc1d289f5003a2e0c4f689ef1736205c5d78131113a0fc4096812f056a213460486690111018e5578df31a3627d44448d69010208cc0b88d7f1b09015618585ce809727dc00e83a5084608ac1558485078e018c0c6400b81f2002c19e89ee801735fc07c88671a5e001c6d18c570f4a306c64980a300961b0c338872300aa02e444480c91bc60334633809d001603c402580cd013a03dc07d810b014103de3d280cd013a02e402587230ce2001c07c84e3137624ec3b58c27104a03dc0518a8e81ef03dc3c28947141a055450884d305721f1c2a0875109660c6447986cf17de0dfc34c86970dad03c66f989bb0d5203c45328b9b1a3204140e28575079e25a464f8c85039a1dec4c881d506521d740ef8cb117562aec2ec8a8f1ad10336064804b019a26ec49d876b02220dcc64e4111809602e406686a917360324444805518ae1e9439180071b4603e464980f1022203ec16241119bc635fc6b28d6910ce34bc41d82211a3215d44b4875f0ef624ec4dd876b0c4e37cc082899103aa0ca43ae81df19622eac55d85d9193e044460d81c510762b7441781ca82231e2c64e410592761c8c2f981550c7e15ca078c76b13760e9405182a30846115c5658c8f06322f1a066c0551509032605c804b01f21e94064805500962a1433140c98b42309c44b8cac8173001c0518a8f13e901563d2804b0e4619c44da805d00aa27f405c80ff024607cc2ab80c88173015407c8c570f4a017402580b9131e1fdc3918671127600fc2dd8cad141a133c0aa831b0d3a0942064c17b195902e600380a3151d015600389f501462a3a025cb0f1afe03e44338d2f000e368c62b87a51836324c4f88055111203c46f9833d17360b9441d87df0646327c4b4804b1aca35a43af80b91a32176455d8bab095e03246058e18819335a462b87a501f20cf45cd883b1afe219c6978c93019a35fc07c88671a5e2e6c1728c5719261e9441d832312d235a43af87df193e31a4373881d036a2e1406440cd9bc632c42c781d506521d740ef81e11c02380c5718929080e174464d83d9052d03261208be08173073c22b404b81e21dac49d89b100960d0c1b98c9c8097315c3d280f901e20cf45cd8055000e01744f881111afe22244338d2f05ca324c41d832312d235a43af87f7131e142c30984250fbe327c6f983a518d2028c5878da3019a378c3bd804b131e19f40b6853f1142041405c82810f4d012e5c2824117c219bc55d8bab1962163c1348151193a13fc02580991a322bbc0648d850ba22b8c0f081191c0a17cc5f680030e6d044600380a3151d03c60b189f0819b1dac49d898f0fee142c2718dc30516059439d830d019902c60d1845680ab001c0518a8f13e9) (q (ReplayFast.packedGroup 6 0x6242a8819e806f24f430440318122034c06b8a02805f26d4310868b02a6092a012c0a306ce03b2011c48711b900764fa83670641001601080048037327404c84fe8013002401080b2801300840028023119a009403089f7003a002400180f1071210b42198133006200f44fa801b0042001400180f113da00f44fa898b0fee00744fb842d00c2274413c888f180a27c4017863f1832104401b807f008d00be010806101e20e244fb8005000627b401e89f504f227c404189d1180a1a4434781dd111e085c3fb8031003a04cc219842d020203fc466803f136200bc03e8047166a291c2078437008a00046ed84e909ea286443c8041016a0d7c5fa873508b608b411780870c5206e4421890b0242212c6f04045803a26fc0ac402f93ea008400289ed15061cfc38787150dba100c4998cfc803728d41a780450bd20dc41af8c19166a291c207801b086e110c025802117ea076c002898b0fee000c00e89ed005e09b401b829900fe28f43ba845b1ac208b2017c03f004215a4541872d00fa28f422d847d045a280c07a82630cc90026011801d00120c5418b846902b10026010800500462334012806113da00244fa87f713162f240178051146a02e41b88b7e80a300744fb8009005e10b401189f50fee008400288cd007e26c4012806113da27bc39481eb13ce06dc54a861719be04243b4893312722cd436483bb0ad201b43878715057a100c14a81e9190d012e3918154808f0e244fb80830062007409984330776117446083dd06be27dc00e87350ede2fd421b806c807b00840308031003a27dc099842d000a23341b185cf07760a7c14d830918322cd4523840f05ae006c16a81db0de500be0118021000a002446689b1005e279c3b58a94801300840028023119a00fc4d8802500c227dc00e89ed001200840118809003a0d8c00288cd13620084002876b1276026c2c540099c262cc402889ef117a279c0db872900122a5466f8933085a140c36480bd0aca13342b487450bce20d40e082dd17f500c600e8133006100be4fa87f313da223c0108005020e042c0534023804a00840308023003a00bc0998030805f00840028663005e27c2018c9f7003a311c66e402393de27b445d85710aaa140c2f280f10042001411889e7037e018401189f5003a27dc216893b0266011c18c8c4709ae104415d8ccd00620b7c1438cdf126e0b341b8803c808f00840028663005e27c2011c021000a198c4f881db13ee007451b802307760ef402a80f080470084002866313e2076c4fb801d0046110451b807307560eec1de81b700aa017c028403d804200144f68dc31a0e0ae43de87e5163d00be4fb8029890e032a012caad0039008e00e89ed015e16244934021803a27dc01183b100523064010803f004a178c1eb83e907c62a144b1848703fa07740fc872301ba0a42014c9f70046106400e402393ee00740148423074a282c49d802513da008c4fa853f004202bc3b581a5090e00bc33886630c4e1c8c0aa8b2d0cb6070c3c984d31252090c14881f918861304094402f890e27dc010803f13e20c34065402993ee00741d289e8804b27b4010857d13dd008e01080af004a249c00e4021807a060c4f68711003a27dc01280210762306418d89f113ea14fc21681a30266291c37680c7162e0f9c0c2805713de28d41b88b8f07f62acc0f88cb70dad0086011802113e1008e49d818313da1c4400e876b0c4e26ec18d890507563062010cdf3004200f44f689f50a7e27dc012801d074a178c18680c7146a0dc45c787f7090e032a010c03d008e060c6498b831836087c41e89f5111235a4012801d1b46008c69781af13da27bc5cc80f114ba2c746a7823100520cf463485b7005e17cc68d8c9f00d206442188be115de302c0108233175612bc4c881d506521d740fb81de808f2ab400e403d93ee009400e89271c2602ec4f78d4f1aca00a601189f713da017433e8578804b27b44fb801d03060e940e889f10f860272011c9f713da008c1868ce0804727b4388803d13ee008c4fa801d074a060c01288c7096e37044f784230a7e178c099830d0052000415081e7179a0332022c9f707760ef4014403d93ee008c4f68025003a07b42b68e13166227bc1c9863f085a0bb42084023807a27b40118539058200744fb89f510a2223c3f985f919820b4439f84f109360abc3d483a5102500f6011810b01f6041c4f685890e22009402f80a113e204ac5f28c3d0cf2012c03c80c88047011c4fa87f313da162401289f7003a060c5f283a500462f343a58b03039e2c92011cb83003a185441e81af13da009402381830046324c1918c1b0fbe327c68d879f0e2227d429f803d13ee011416783a51bc631a44f886070b12223c54185f311461fcc4448d69085a291c5058437088602241c981230c562b244f78b9b1afe0fc43af802f187615ec0318c0b010101164f68025008e060c01189f117ca19ec388858913ea228c00e853f007a17e43f9888f13ee10b440e8157133e19ac6aa8a0d030e0bf440084bf0e060b0c17883450e5a0b4c0224047803a27dc21689ed0b121c440128633010a011c31f8572808f315c023408593e22a64613862713761c2c338872304461ad465e86c90ed21a9a023c02513da1c442c48cdb187a2f941c98703009619e433d89ef003a18cc4fb81330616) (ReplayFast.packedGroup 6 0x311c50483ad19ca000400a8b0b034207744f8890316f62d3c391816b0406013410d824e805f00740178015001201cc04380a300aa01ac504803b10e622140198c8b162a09a401c806305261d240348bbd057e0514523840f150216d40b5847d090629bc0618199027603545a14055801200ec0178873110a00cc645826901460d1c623830b12060724289840f0fae00e60468b088067322c58a8269014627cc04a842d06d600e4099876d17fe0b340cb8773058600cc632893b01b500ce5eb86ee805f00246458269014600ec039803313e60254216836b00722ffc01782cd023a047c265805500ae002400e83810762068c13b808280af015c5eb8b790dde311c0334057800e09a402b866310e227c458a81db0ee9015e4588a930eda2dc40ca88351465015601c836b10ea2c5417a403380aa22340048c8b007601cc24a8061092a015401d8009000e322c5bd826918ae028c03988ab0c66015c4a88903106e20d40b58033141a28543b683a30a8a0e5c1df8723169e189c37f8a6f13f2221c6af8259121223840d34061840222c449d876b098a1e1c6e88a6f0faa283412c87d90572134c0bc883080ab00ec004800719162dec13481dd15a500ce2c485b3118d00be00489f308a200e40428428803b0c3462b89d1084a0e945058055005e0e9400480a3003a001c00d815108fe121c13481db00f20ab4652826f1656132c251803301d603bc01a405593e21c8c146402f805e00240398087014601ac00e8061161610941d28a09081d00be0048269003a2744051803b00e6262c6458057032a20d44298833005e05cc343868f12da27c403c8b95047602dc1588caf176e27cc2c1888b1546247a017c9d1180900764e88009014601cc4fa836718ae001c185827300aa0074037826900f6122c15789f102360cc43438557169e025c222802f135a327402d80ef027100be4f8868713a22d3c391869f01ce18ec01789e500ed0156051838d161900ee404803b03ba20343f985c913e900ee004803b00e605d40038c57101a1fcc403806f141a27c43918492807700ec4f787291102220c62b8901044e2e2a01dc9ef0e52220c43b880d00120774404800700760afc34189f100aa1fcc4fa403b9716002403981751012315c0ee89ef0e52220443f888310ee203407082bb0c7a13f432e870307ea00ec2d6806d06ce122c4e98bbc80db1fcc4fa405584d227bc2458a3700da01541dd83f5177a28245128368810b08e407940738ae618fc039872318ae0c0c2b98009000e008c504801500020e9462380730e4637bc01485b503ba26f4509827f0791020e1d785b480cf019c09f4081830a02ac5844073834a01cc4068b7680e72b5403989f080db076c1348367146e122c03680550e9101fe5388a4680f327443f98009000e076c1348c5706d622441a289f3074a1094652848704be1fac2988a0b042208640678b150e86044a039c009000e01bc3f98b7680df028c13489f500de0d9c615407188562872037c9f506ce01c2036c0ab005a09a403d85c3140101a651b848f13f5018e00a8d9280c327844e882a51bb5015e2e68abf01d101560378317015201ac104821908e5002662b8008802f10940a88ca7159d005662b8009002200544e88749148e24f454889cf1396000402a842d0c1a282c030843d00c6076c09a89f50fe60b7c458876b123e005c15780930b6a123c4de84a7085e015c39c8c13109a05ac30e862305720a5465784fb132e040a00bc2e9002e004400a8bbe80c7004400a8749148e1834030843d0cc627c2030c3151162004400a8749197e10b4505860d0072291c49e80010b6a26f443787f300c2004400a8749148e24f42da89bd11621fcc1b58069002200543a48a47127a10b45058cbf0f0e0bbc05185b5137a0e04306826900020b0c03182b3094a127453887cb13e205b43918b9715ad01a62a688511621018602b836b059a018425284a70ed6304c608819c80c31fcc45889f10e460bcc5cb8ad714c213ec030865703f607ba030c7230aae158c3294057937a214453381ee80ab27444e789cb13e601844e88011002a1d24523893d044a10f403489d1002200543a48a4700aa089400880150e92272c4e7805703b627d43f9814d012637ba034cc9d09fe121c25b81a5012637bc4f581dd13e21c8c313805e80c322c43c38011002a1d2400b84d70b6a26f42438def019607744f880611049018e00880150e92005c26b87870fe6291c49e876b0b6a26f4609861d0d5901863b5838e80bf055456b818b16a5015e4fa89f30eae0e5421e87f3111a24f400880150e9200044f88c2713761c8c3138a0d028e304c3b1836d01262c942ff8acd03fd0156008801513a21d2452380170002276c5ec8b0b137a0774528805f044a015c02a405f8002004400a874918ae291c4f989bd00be27c449e89cf1396109c4968a7514161c8c56c870900aa153445885510b320fb436681a9026e074c0d9886b15d9017e4f88311127a005c391866307660f7c55482af00be27c439189f30f0e22c44e789cb0aa20fb42cc886b0875017e2a68ad716a206f202bcc271419015649e89f10e462b6421e82150ad6309c3138abd0aa22042020c1430caa05a4020405193de15646468b970fd9012e4f880e70d49011e269828e808b0e9419f404182be1eaa01ec6af13e2))) (q (q (ReplayFast.packedGroup 6 0x464da8047154d003e00189f10e461a1c4da8633148e058449e8627184e102a003c01500120d9c185800503c628d43a48a47127a000c01589f08007003c1d2801113e6000c00889f3074a32fa001cc190006058c01f80068023003c4f780110679003e1d281631362000c4668b351b620044004800b02c601740078003119a00fc59a861319be004c28084fb052a15bc30c82b88027002401880150026002413481db0146000c0078c8b13161fdc00a873b08c2229c58a8126802727cc1b582db08ad0046004801500220c3453f401193de058c4d8800f0006233401f8011057e0ef409f815d0c522e840168729166a337c107890d120a244c48a87691bb615bc14a89c90c3209ac2c287be802300240088c0f062e052a008c1db13de058c00480151362000c0078c8b13161fdc466803f10ca356c1c1838715ca00641b8836f162a0e940a8801b00221e9401383010026272452387290ed20c3c5b9401184d208340088bf48037003c1d287f7000623345758109148d0066004801513de356c36980010776003c3fb8163136227bc5728003119a00fc00c8aeb0212291a00cc9b1119a0894009c10113de1ca459a84f702de28ba008c437148d003e3d28009002a27d4185800506ce000c00888ab03c60d640078749117a0072008c05d002227d41858009001601ba008c9ef037e003c31e85a2801f058c001803f000f27bc394893b119a26c46d88206800b003c0088be68007001c4f78c570e52000c00f8019074a001401f8075096e15a4136815105ed000e0018013000e27bc57e833c8027006c00183a5148e058c62b803f000e27bc00989b10e52001449e8ae7067a26c40df892b05da0c6440488648007006c00389ef13620e9400289f301f2016c211836b0fee121c156877d054e0ad40018c010bc627a449e8c2080370e9425b4017800a09a41264007890e001406c80a30062001c4f980f906d6005422b8141181e0e3401a80170295001e01f801b13a2001c185842113e9001e00d89d1007e1084002801b1012315c4e88487000e0ab4051803f13ea084c1b388ab00f60aa402e820109960cb42b785b9118d00c618b81d8803700140518031000e058c4d887f7003500c654789f4803724ec3b58487000a0ab40ed83a504d2109400d8c9d02a22b1c15a81ab06e6000c623833509a6358c6524007800a001c005830d14fd00be5eb84d6805b26c449c8048802725944b68862801b002400680130152136200ec9ef0a06306400e816e805727bc0728042803b14744f9401783ae1e5a00ac01713de1e9400a8593048d0056004800704d2315c00b89ef0e52164c01d801d193a10942438023074a054425b8cd3055e0c3400a87770d0e255c2b481dd13e209c402c808f16f60b1a00ec009000e09a424383a5003a0774569802d02a2002413481dd00b2154c343802b029e27c2016c30d08e100ae03e89f5007600243a08a53096a27ca012c72704d23104029401d8f4a005c4f78c5700121ca42c9803b00e6291c59a801d13de18ec31e8c1904c227ca00ec7770dfe21cc43d85550a9e28b418381db146e27d4645801d0cc227e4084401d978e134c4de8d470c6100561d28def096e077437f8015013d005e03980870012028c00e8c57000e09a4012801d0012028c0398017093600bc01c80330056155c2a88a89006228340168b0917ae1414087866307622eea016ca0d0c7a0c541858009000e09a401d84d70fae364c0a2813f16be1dc423a8a4715022eec314807d0c820f8407f82ea80570024003826913e2076c0168009000e27c40ed8317068e09a40518b090056023404a82db08c60192016c4d70fae087423a402593ea0d9c1858cc904e62c34245807b0d6201bc19889f10aae00b43a48bbd0526276c0ee806300022c2c06889e50cc601fc012402d830a00b407e8b088063007401980730ab2155c3d287230012001c1a38071062a0d2c01c802f1916005c24d80a3010e00c431385050df20c143eb81668063020408a810d09ae1f5c6c9811f057e051423a82e30dc2107c0184033807200240038073010e028c03580330e9200ac5848017093609a401b802f00660ec4331403793e2076c04689f3012a022c0294033801200740398087014601ac01780170936123c67284db164a27c4019800903ca00e405180011b261b8c5848505006e043a019c0330aae2832019c7a513e21c8c0048039005e322c62b804d0f4a27c4391800903ca00e462b80a30c46062c02a89f10e46062c35a80e301be315c3848017005e26644c980091916001c051803b10ea221c2c4803280ab1bfc43d8885002a018c52386e3161224f42828ba8809b2df437f8873110a00540318a471502056415d893d149203042e34039802e00bc4cc89930012322c24d801d000e315c051803b00e6021c31f8185188e01ac5048749177a000400a8ce509b62c944f8872317be2d3c2fd870910ea221c2ca8b7d0c461ad40c5803393f2074c26488eb0c221c5c52687190e361bf42b085470db20e8c0fa873f0eda106a017c0170936002400e800718ae109401183a5141615cc6238a0919ca136c5928001002a27c43918bdf0bf61c245be82830c461ad413e81d31342268c36d8716802f15cc0178009003a001c1d284ff055e121c00b842514160544011826918ae028c01d8073030a) (ReplayFast.packedGroup 4 0x554280801b0f4a2844282800b0012000413480230102001c149401b972e2b5c0c5815b09c6134c3a88d411939005e24383a5001218fc50686d5002e00046c98020803300240178a7e802724ec61380c4802327dc002c015061600241b38a3513de0c2c0048005002226f43d2801903b6004a00cc93b037e27c4313831d195a00043b38019003606b2010c0751be1004e00481e300120c2c24580050025002e4fb800b004100a601e89f4804f01444f8402581be012a001c0030011007e4558008801b26ec28740038006003200ec0030051006e00182488033000c197401380062ef2008c00313b5003600689f10022003c3b5801313de10b41b580f9012a24ec28187cd0f32121c0124013802a0b2c22b400d802a0034008801313de0b2c22b40138d52063c4fa8319146e00143a44011801e0cf44f7862f0a0a028c00a85ed02661362007c8bb0eb60a8a001c9f700060e940be8425081d000e62b8002800f121c1d28149001d000e00189f1009e259400189f1136a189c003893b16ae22941f98c9c801f05fc00b40078012005400389f3000627c433183b10162291c49e802a800f002400a800713ea0e940078a47127a000c4f88c8b13161fdc015805d0cc6028c61389f113fa24f43918687141a2b64271801109f61f3c13a8621128d)) (q (ReplayFast.packedGroup 3 0xef459a8007001a000400a800f13de00641de8b35028a002464b837119aa29fc6238389014609a461389f10c4e002c00280030e46322c53980291826010417587630c7a0ae40ad830512be04f40928512800f001c64e84b70ce2017a007c9f10d520012006c001087a0ec4523400b800a00044f8872300120c2c00f89ef0ab2356c2c889bb004a131c0068026800b00144fa4003808a000600889f5001627c43918009184e1e9449d8001000607740078c19002e0ec4331400f8ed627c44dd800f107e1aa44f7815515ae2a7412d831908ad000600889f50f4a27c4005893b0ed626ec61386270e4627cc00980171422) (ReplayFast.packedGroup 1 0x27dc0008003188e0072001c3a5084a103a000c9f11376000c00089f10e4600240068627002a09a400789ef0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000808000080090000000000004080020084004000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000808000080090000000000004080020084004000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004080020084004000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 86, 91, 101, 115, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004080020084004000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
