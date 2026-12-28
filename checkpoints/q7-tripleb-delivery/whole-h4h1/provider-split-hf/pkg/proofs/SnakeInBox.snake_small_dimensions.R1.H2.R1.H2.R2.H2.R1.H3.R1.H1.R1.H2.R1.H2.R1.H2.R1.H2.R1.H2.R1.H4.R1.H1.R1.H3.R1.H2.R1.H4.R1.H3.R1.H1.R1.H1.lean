import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc838e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xced96242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x103e00260)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5702e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdcdb224a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x20238440861)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1cc2a835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c416)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc758723e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c428831) (leaf 0x1458da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c4f897)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114621440)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd259d338)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x19626c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdfdb824c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11161b434)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbbd702de)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12c8a8)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd9dac248)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe16c2784b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12266)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcad8e240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda1341680d)) (.fork (leaf 0x12622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1308b0)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762726c)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0xda19431845) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb0d5a2b2)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1941a825)) (.fork (leaf 0x11e23445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0xd219c23827) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12689c)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee1cc33863)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619430)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 2 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb8d6a236)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0xfa1d42a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf15db256)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd7da8248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde19c27847)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e41a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120810)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61d439863) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2dc578a7)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x115623444)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233464851)) (.fork (leaf 0xda1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x3343684f09c1362484501a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd45a1246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a264)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3585b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c437869) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128649276))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbdd742e6)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x85)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14266)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x121892)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x18624c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x102dfe260)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31843) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3ac728e3)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1298a2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1ac2582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122814)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda19416825)) (.fork (leaf 0x19226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x131832)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xde1a433847) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc32863)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf21d42a835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf05d9256)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x124818)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xea1942a845)) (.fork (leaf 0x11518d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d418)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc7d8830e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xff5f725e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2ec4e89b)) (leaf 0x114195)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11a804)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x123816)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10760740c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x108a0f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da3345688d)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c436)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b846))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc33857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf45e1258)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12589a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x19e27c4780f) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613266)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61b435863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcbd9031e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0d40e815)) (.fork (leaf 0x18622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61dc39833) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xea19431825) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb1d5c2b6)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde19c17827)) (.fork (leaf 0x13623c45883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04406)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1bc33847) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x1021e434839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23bc758af)) (.fork (leaf 0xde19c2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xea19422825) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb9d6c236)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xda1942682d) (leaf 0x142854))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd8daa248)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x19e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1338b6)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x20220438841) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61d439833) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1368bc)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb5d64234)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd55a3246)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722d41c835)) (.fork (leaf 0x19a2744888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10960b414)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc658523e)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12f8ae)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x114a27)) (.fork (leaf 0x1021c437831) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12781e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ba3544e895)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11d88a)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdc5b124a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc2d853)) (.fork (leaf 0x14224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcdd94242)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1035ff260)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c738c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1378be)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61cc29833) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x129822)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcf597242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x15226444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x103e003fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1bc34867) (leaf 0x13c848))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5b036)) (.fork (leaf 0xfe1dc2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdcdb2362)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd219c32863)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1348b8)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xda19426845)) (.fork (leaf 0x11318d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10a60d264)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758730c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3785f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe24e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee35c5b897)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e2226a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca19431845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb355f2bc)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439865) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1622b41882d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x111e1c268)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbc5712e0)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc60881)) (.fork (leaf 0xf21dc39857) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf3de0258)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12581a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ce12422)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde13c1780f)) (.fork (leaf 0x14622c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x101dfc260)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61dc39853) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11762744c)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xea19431845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd159b244)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0dc17827)) (.fork (leaf 0x13623445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x105e04262)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1bc33863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdedb624c)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x110e1a268)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1b432845) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0xea1942a835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf1ddc256)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133836)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433829) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13683c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233448851)) (.fork (leaf 0xea1a432845) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5563234)) (leaf 0x10f19b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd4da2246)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10960b264)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12f82e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021c437851) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de33c5788f)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x113e2026a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3646b857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d80a)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf5de4258)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb035e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x12223c46889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10de14426)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcd593242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x18628c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x102dfe3fa)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec39853) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13783e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xe61ac31823) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe95cb252)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d639471863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1318b2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da394668ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdd5b3364)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac33863)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110619268)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 12 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfa1d432835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf0dda256)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124898)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xbe15c27847)) (.fork (leaf 0x15e27c4888f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc8589310)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc2f83f) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17e2ec4f89b)) (leaf 0x115195)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11562326a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c48851)) (.fork (leaf 0xea1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb4561234)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439865) (leaf 0x159eac292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123896)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1328b4)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021c43786d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13583a)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x1be27c4d897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf4de2258)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21bc3382f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdb5af24a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10d613424)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121812)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x14624c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e634c59873)) (.fork (leaf 0xf61cc31833) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb255d2b8)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd1d9c336)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee19c1b827)) (.fork (leaf 0x19623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1021e42c839) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11161b268)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba56d236)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd95ab248)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xba16c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10c611266)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba1340e80d)) (.fork (leaf 0x20220430841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x130830)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39833) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec5b8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x116e2626c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb6565234)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44888d) (leaf 0x15687c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x109e0c264)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c145) (leaf 0xc6d8623e)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfe5f525e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c434851) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12789e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x17e2dc4f897)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11462126a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4f01e)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b1360)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c2c857)) (.fork (leaf 0x16224447889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10e615428)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x116a2b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xce595242)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61cc31853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c6a8d3)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a62d26e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26340b4442f8cda199a216cd6704ca35a21c0cccf07023342045c08b127d10a66548cba84c7341c1318d08883b362420e44258e26250a13bc2771b25107613b8d90869f0d3c4a543d787ae252220dc51b0a1d105e28789990a090e9e1d3894c82231354088434f869a26941a744159a72119c69d44119afa14b46bf42779b1a09dc6c7440f8dd21b9c11c440590521012206c9bb074d101e0f08238880b209c11c416f82de25021fec9430e2627c438543e5874a25321d4c3a912990f8e48b891b12b50f8618883ac87bf1d0c4a243dd88ae26ac22c43db92920b844d482dc85c30b844a443d58dbe253a1e8c509129d0f2621b843f01ae118c11d43bf9286247c38443b7821211421ccc94f0db2243c47d439786fe0dec11d416982d225021c7c3e90a210da6428836886670cc4199823686d3215411e43679286150404481ea86470cbc196823686430c8c190823686cb0b9c176823a86c736bc6df4285850a308a1afc28518410d761428c1e86b70a1460e4359850a306a13dc27b16750d5e13d8b3886ab09ec59b434584f62cd21a1c27b166504360868b2c86830434595433f821a2ca219ec10d164d0c760868b2484ff09fc587431784fe2c32189c27f16150c3e13f8b08861b09fc583430980162bfa183c2ad155d0c161568aac86070ab45554301855a2aa216bc1af15190a4e1498a7c85ab0a4c53d4299853229ba164c29914d90a0e52f82c905062942169c2c914990b4649e867c859f24f42db410f9276043a046c93b0119013649d804c858f0efc4a6429b865208da145c949097a0a2613982d8850b305c0008c18850322344478238811717dc045894284ff2c0c1228b04821b2c84591810b821619ec08689428217042c4a0427d9622261c589427b965e095c59841b195e22bbc4c08ac88017002c56e8aec80170b3c0d882ad15620a1c551829b15260a4c541827f04fa0a04142828904f6002c6de8dbb1425002e0058a2084f709ec5174289851228e2142c285148d0a061408a5684fb09f4533427f851629d20d8c2ad050e06bc1498299158a2b1c55a8aaf153e2a8454b8a8f14fa29bc163828304fe293c5288a4b147e06c451e42c794be0b1c52d42cf855a0a1c0d78ad915b62b241668ac1155e2a845468a8512f22a1a166cac9156625fc55a42c9859228ec11f8a3c859309fc51f42c78c6a24fa156caa5049e2a9a143c1af05362a420d7c2ad058e0a1c141827f14c2298c52d8a4f14a2292c51f81af14790b1e14c8a70855b0a4c53f429b85360a641458a7285370a4c540429994d2000c535429394ee090453c428b84fa0a1c532427d850209f452a4281850a0a04522428585120a1451b428985120a2c6dd8db914210a2e0058a1e851309ec516428784fa0a0c529427d850209f45214281850a0a0451a4285850a0a1c6dc8db7141d0a1e0058a1c850b09ec515428384fa09fc520427d850209f4519428185020a0c6db8db514190a0e0058a1a850309ec514427f84fa28c413f82811b6636c450442818016285a13fc27b144909f613e827f1b6a36cc505427f8016286213eca2704f724ec511400b926e2852004c00913a2002a13cc009139e002a13bc009139a002a132c0091396002a131c0091382002a003c0091342002a002c00512d6001a12bc00512d2001a127c00512ce001a001c00512ca001a000c00112c6000a122c00112c2000a120c00112be000a11fc00112ba000a11ec93d1272255a11dc93b126e255211cc939127a254a11bc93712762542119c7a3000d08c63c28002845f1e0c001422b8efa002a114c7790015080e344800683ef1a1c00341e98d06001a0f2c665000507862e9800283bf174400141db8b9e000a0ebc5cd000507162e580068387171c00341bf8b82001a0dec5bf000d06ee2c880028367163c00141b18b16000a0d7c589000506b60038587000906ae0038585000906a600385830009064600385810009062e003857f000905fe003857d000905f6001857b000105ee0018579000105b60018577000105ae00185750001059e001857300010596004856f0015058e004856d00150586004856b001505762b0800882ab157c00441538a9e00220a8c54d001105062708008827f137c004412789b60022092c3e30011048e1f0800882430f7c004411f8512001208ec2870009046e142800482330a0c00241178502001208ac27f000903a613b800481cb08f400040e384760002070c2370001037e119800881bb049c00240db824a001206cc1230009035e090800481ab047c00240d3823a0012057c11b0009028e08c80048143045c002409f822a001204ec0e50001026e071800081330384000409781be000204ac0dd0001024e06b80008123028c002407d8142001203bc09f000901b604e800480d7026c002406981320012033c0970009018e04a800480c3024c002405f8122001202ec06b0001016e033800080b3018c002405780c2001202ac05f0009014e02d800480a30164002404380ae0012016c055000900ae0298004805301440024027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14b4620435d8a9e313a1adc54d18b90d561aa835b0a5a30fa1adc54f18990d562a68c5a868b0d141aa852d18790d562a78c4a868b153462c433f867e0d142968c3a868b153c624433f8a9a315a142c285067e1594603433f8aa2305219ec35f067a1594602433d8aa2304a187c35d061e1594601430f8aa23042180c35b0602159460043018aa2303a16ac2d506aa0a6458c833e85ab2cf45a142d385a60d1419e830f162d0b4e59e8b4085930c04294853f05aa0b24169855e8bdb222c33786d90b61175e67882c719dd0c1628e852f0a560c12073c245026a040c0734561999e334427685608bab09042eb85d480df0904039806e877f14ec1df45e79156133c4a445e5848a0fb407680e68a07090428144e5807a1392242c8d7090a116a217c245085d178e120808900dd136612084d88487000412583eb0485002600489308bc31aec0c38af115de195c06585668ad30dc44d583728987130c00483d30ab215a2094c25708ca03fc0b880f3025114360a38983029114264a7850d137a14222efc73f1289029612780a48bbb1a8c4a045d98d522502282c505129d143e287894e8ba71c444a145d18e1a250a2e7c70f1285173638589428b971a9c4a043498692252a2aec0010f11099613288e084f309e42ae43af875e25321d6c3ad12990eae1d5894c8b931d044a245c78e7a25122e2c8371295170e419894a821f042c087408d811602322e0c001048516fe41a894a8b7b1f844a345bb848a039a1a3c34712950d2e1a5894a869b0d344a5435186a2252a2dbc24100dd0ad615a8946805f08fc01742b38566251a2dac2570251138e13284e280cb000c03245b1848a199a0f7c1ef128507c60f8894283db07b44a14235800e08d20f9c1f312850b6e16d8948857b0af44a342bb8576251a15bc2b7128d16be3ec89468b5b1f6c4a345a984f224ba171c2e312910b6616c89488b4f23fc4a745a591f2253a2d1c74312891686480894e8b3f23f44a7459d91f6253a283c507129d1666320893e8b2f09042ea45958c8a24fa2c9c63b127d1646321893e8b1f18f449f458d8e8a25122c5c63f127d162639f894486271cec4a2430392861c5c1fe429986260c0c57c8afb03622b745718acd05322acc55a80ab81562532181cadd0605161e39e89448b0b1514084827e8b072dbc35a8b7086a70c441cb835287e70fcc11b458180ae08ea2bfc8ab13f6228a2afc55f14b90c0e1818ae6882310446c1457d8822360229fc53f151114a62948a988af7251c01e8059056d15e614789488aef1f744a345759aba133c6af4573839a26240e844c9899212d44ac457181ea03740e742ef99160bbc646456f97821c745e1456d999e215c668456b928e0ad408a82b68acf1b0c0c7823d000a08ea2b2cbfd05ae2fea2b1cbcf17a22f045e18bb5133e2eb22b0c85d12b5137e3848942874b25341d2897d075d105e3b6873a877f09cc22d42b9928e0af44b782b886fb0c441d5437990a6213c4ad4309818625bc05f430591fa207c4a542ff928617d41df42df898e04bc24b42d7928a1dcc49f42cd8bea18ea156c417129d0a1e16f894884ff133426f427d847e164a13dc8b9110e22920d7c37d06f22562086cc8b05fe3232005c27d0ac209ec0868293163e09fc18282d7001606bc14382ad15fe2c04166830915662bbc0568a8486132a345508309156a2bc454b862d127d0c265578a9d155a2b0c56a8add15d10b5e16b8abd061206c45684305861206c41828ad515d6002c5804561967a2d1a13ecb5916ae158413e8b488ac30a4c58d834106ae0c5e59e8b4485270c5c2b0830315d60a4c1828ad68ac32bf41818add15cd0c0e1498ad315a20b3414cc28315710a4e14182d7157d0a0e18185610ac60a4c14c855f0505158e29f8a8a8ac314a454d455f9292157c49f8a5b0b6629622afc94114b6012c52c45519812001c605454f98860014622454d929231444a682a518a5152667d83d719f9147e6a984891aa910462088d7f0a3e35f2208c411129d150e6cf82791b410c1e6d380091b510c1616b8ac3060e14a41438a9e85af0c142a1853f05ad150e2948a9c8a7f2a140408a868a5b30dc13a8c3483d707ac4a14215978208545e14529952a022c54b4525818e08ea289c51f11ca143a285c0010522092c1214503904a17642ea41c592821a8c0f481c5047907a64a0848703d21a8a27fc9410eea19e424344bb9286151425d84af928612bc043823a8977250c08084ba89db333c668838110ca252a168c941090e1a8c08581e905a113960c7814289c3253c47c8a0111fd0a6e192829a83eb07d44a144df84e6114226ec883110a08e219ac335129906560c98195046d136e09780f102e2052a26cc19500dd135e23184650475135640c881b047913464a5883513ea20da265c0a301ba115a262c831129512ee0fd81f2895f07ac0f880a3095307f411d449f80fe02ea24dc86110ce08f224ac8b90f662292247c1cb12ea073a244c4af1182251a243c69f128112161398948890309ac231847f88b6263422a447784ae119407981870251113e4a28757089d10466be8d7f082224444a5446b8d4e275c35244698eae1cf222ec7b3111a2292227c9450c1e1db439f42dd85ba2522226cb75171510ce5e08201178510c641c894a88370fa420d416f8a46073a0b4c94102de)) (q (ReplayFast.packedGroup 6 0x17362e689eb09bd1d7e45f88a4881b25341d783a7053a1afa1abc3bd081a0ea2005c70306ae002c0bc8b5a80170b5400547059a261a8468a4703962203e458945758aea2522380c7010e0a252a2ebc5d70e06251a3aecd9d060d1d6e030805f017d1d362c18b488e8b09cc19cc4bd08a10cde019849d008b03dc0a2403186720cdc05d402f808a00c4017441b929e14ec20d468f82e21a3a3a1c273079e0dd23a0c033005d070e0de81c30b1d1cfe4a7891f0b3d1b1e48f854706e917ae4a185eb0d8d1cf64ee84308e6b12fc24b472191721c822bbc24d0ca908ce2bb82330b59195613785c080e3021403846538caa194c4ad4733929a0a84398c3cf0749036e06d823a8e5f0bd411d45118a7a1442041c08300e11ab6356823c83d7022c0f5436380fe1c52169c0ff08ca0f72141cbc10e4a2f0a0d8c28303620b4a164c36300820b22396cc6918fd014605f8051017501ee4a5807b06fe0d3a0bccb6f02f22dc21c6cccf071a3342395c23b0cf600e435547298a8a09cc1b589bf06ed116622a89a908b11c9e6908d2e8e4701e426b425d9296096449b825c8e431224386471f8a8e14ec2cf471b972e2e7a101c941128619dc2e5820308491c6601986aa8e2b03dc0e447138a3a14422aec88d0ab91c465e087291785126e667849b19a11c3e066823a8e1b03dc21e470b917e22922aec78b0ab91c26151829d046d1c1e5b786bb16e11c16612825b184d1c0e67782a919e11c066128259184d1b2e23086ca8dff2bc457780d18196034411d45b78b6208e2271c27108fd06060c084e2838b32dc0dfccc719b101c603885b6832306440bf81bf03891a5602486948dcb34946988d3e8d97117c4ac43a7929a0eac4d883a68d932e7c5da46c78e32173a2cdc59b047116564a186770e2e174a2c5c59513c2162a362c003031e1b1a35fc0a7015208da35ac0a701521a0a13ec27d04711ace29d85470b491abe228836b0216022c1fe46ab828e26140a646a9928607ec07e81f4826304c411b46a7929614ac07b8349039209340ca46a587da0fac11b46a38066127a350c8910806253a34fc0eb020a16ea343c0a70d0d136619480a709b11a76075812b0b7517a615b89a3057517564a181fd0b2f021c0f7450d8bd217521f9c175007a14320fac94303e625ec0fa4295852a02a42cb43f187e20fca24fc21d093d1a5601980a9025a00ba348c2710b81106e20d894e8d1f03cc0a546898ed2250a0d0c1a1033e08da343c21d00e602ea342c1030b751a0e20083ff046d1a0625680f70cfb050c4c881448cf705c40ba823a8ce301fc1a4466d928e095425682b489b3022403984d88cd3253c48588810b39165e01a8137005d0f1e30a859685530f1c437894a854f0a9c15482368ccf2224445823884b309643ca89468ccb336466d8381198632b46594663928a1d3c2d146618426071a29ac4610a6a116a328c0c312ee02f2327c545020e1142301c07b017d17fe6588cc48bfb32c466045fb991e328a180c30118f517e66328c7a8aa33194640454d8aa215322fbcbc717b517ce5e38be08b73150c5d8456797362ec22b2cb9b176d0d0e1a18b8a861b0c345b3454f969a2d9a296c30d16c10d665a68b60867f0cfc2b28c90867f0c042a78c7c860314b4180833f06b230b2296c52d18cd0c062b383010bfe2fca2b3c55f0bfa2f722afc5490bf62f222a4c5430bf22eca2a1c5430bee2e722a1c3430be62e321a1c31d0abe2dda18ec30d06862d8a186c31d061a2d3a28fc6bb030e159a1ecc9450eda185c39d4341925616e2116c9290d91069611681a4809f0f64027428385060d02169c28315c60b4c2a18af6863b0a0c18e851f15c910462a48410885b10b4301464d8a92180a325cd351a89192669b8d428c8f34d46a146459a3a34aa321cd1d1a511906675835e8c7f333466f463d9996337a31dcccd19b918e66658cdc8c6f32a465e4633990e326a318cc89193918a61ad8c70850b2f9c142462397d20a1230fcbbf17a518365de8bd28c172efc5ea460997262e9a303cb951751002e0058b8286af002c5c0434195c60c72141c34105062aea1a0cab7159d0c1e6cb8306862f365c6cd429385262daa16ac29316d1002e149800b16d90a6616a8b508527181c18b835706820a641498b1c8c0f0b545aa460585aa2d4a183cd99060d09de6c58276882335ec20846039af210422becd770af918066ba857c885b354421645499a9e10b229fcd4b0a7d14a66a4852886bf33e41af435d99ee0d72131ccf504c61524680426384c634322b2cc790a9f14b4631435b98660d6a1aacc3106a90d1661783448a9b30ac19f452d86b215342a78c290a5a30e22a7c54f188d15362a68c54850b2fe4142433d97ee0cf2187cbf5061d15465f8830086b317fc1ac855117de15945ff45518aa230322ffcbd90bfb2f142fdcbaf0bf32e642fbcb890be72dcc2afcb5f06870c345a5431d95ea0b4a186c5430abe0d0c18e8b1515e60c322afcb3d167d150e570851f956e2b2a164ca4b05910d8e52482c8860f0d8c18385431b490c1e1838dac86c70d8c28f85431b45147e1838daa885b10b46b2851f1ab510b62168d6e8a7f14fc6b1851f1ab114fe2168d6c8a5314a46b0851f1aad14a62168d6a86bf0d7c2a48d0486bf098c688435d86ba1524681435d84c6343a1adc35b06ba) (ReplayFast.packedGroup 6 0x1d9c3f982390cf210923acc4331795146628c82788e5f322c646810d0e5d13062ec85cb0096130416c474b8e961d644ad406980d21fd219cc339097a20e6057845a906f222c217483582120d420ffc1ff03f22562419c4bd0bcd1d8e3a487630b45135664584d5191920c62678473115520be08586791282133422843b7899a0eda3c7c80f0b4917163c788590b8919165f6822517d50a4e3228293105a2d92149c29316f920b65b78b7116ba26545ad482b9942203c64f48298cce16da32dc94904ce0dd408d82e08caf195c32d823c903714bc27385a6903301fc10e81c9029b265c0e34029805a00a40a64817928a1d9c18943b78a7a0eda0bbc6150c2e08e20b9c17702e625623fbc10708a901de03480770fee029240ac27f099a09cc409c9c308a520465a4854f16f22dec0bc8b5b06b10b1e1638946830f03c40c3814a8e8f183c3a3404b809624fa407c32b129920365e0820f1785202e48586108c3f1da418944038a76100c13f460b8c3e182c5e08bc317722eb44cf8baa8e0314bc48585628c23253c2ce89f10b410d7e30a86170501014e21d814b028a014c26b434586be1842187c30f06890b5616a8b7c8c8b0a4c5bf46118c2219121adc6111a4d0d561aa870106b631ca404c35518dd1fe61aa8c6c8ac30e044a5849b0d821af42b044cf899e25222bbc0150ff10c6614e83190aed19c64a5852b0ce1002646980088eab1d443aa4575928a1db42ba4807929209cc2678450900b25341e7828f07591fee1f585768abb1ecc2ae46d58daa176c1e3469f82561a7a14fc29f0ff51e663cc894a8a170fac19282710a1517a62f489468a9f157c2a7480386221d0a2e6c5cd12852006487859e8fff1b5c2ce47fd9216253a3fdc3fb0ca90d76673835c8733253c44783988ff31a0c32a46d1929e207c48786d10e7d19be40f894e8c8719bc2d845a9922616a21fac3f507ee08da2ebc4dd114916ce2eb8642863b0c741a1844d02f22d6a025c04b0b6625023fbc05f00c607323fac0790611184e66a82638c26339413146b18fe60c4a03bc06d01220732034c06900ee0732356c6b10d591fce36e86db04711fc6010801f0dfd1fbe3b4893e8fdb322c17e8c8c85f3323464582f912910bf617e89488fd725143f4c7670b451f9e4a285890b8e0b5c4f781f08fcb251418989e50b4517462e789e90ba11f8e232810108b10a9615289488fc31b2c06480cf09ad1f7e08d823a80d7072403581ce8fbb250c5d5856f0fb72ed45e547d98a5601fc0e946e58c522f8c319833d08520d5431c8c6d0bae320c3218c970c8e329c3268cb704ee331c3ae8cd9083a339c300835d0a7e18443724777807205d40a740098eee0022254c1fb09511f5e01f821d01711f361dc80a90d451f2e46688d306f1158e4a7853d032e142216ecbd10ac62eac5da418d92920a1c4d382dc831306240c689588af715ac2bd823a897f18446924351897e11421a5c94b04a6252c1a8897706951f2608a82f704751f0e3b484de894312843e147c78dae243c48147c580060e1c11d47c3807e05123dfc10508a11ef607587bb843a07223dcc03b04751ede3dc8944844308843db47b98ece198a3aac755007202f23dbc0eb0f45101e0dd822f080d1ec629e854b0b4d1ebe4a3803f094e0ad218fc94d07720c7c1d3418f817601a405e414796de2dc40c3818f0475034e0a280d3028d03560e480d50399047e08f823a8097012c4a447ad9a5a191c32682771a6234fc29f8601083a1d720dcc07700d2071a0dbc1b9036e10da39ecadd0361144628e8510868f252c03f83470a5626dc1a447038a420d22320c25704790df64a683e113660df2302c94b0e7a170a2bac60f0b190a663818b5d12822d240bc829916ca2de2208c5750821175e2eb86408a5315d429442638bae098a2afc7030c091536380854c868b1c041a242c98e060b242af8be086ab1c041aa46298e0218a216ac70305a91eae3818298861b0b24381830c85271c0c149430185921c0c38083008b731c0c16485b88a931c0c1648548867f0b243818701067e328a296c2c90e0614b2382c2c90e06157c5ed43438e060b241a1431d8e060b2418e41b18e060b240d845438e060b242a18bb68c13002c30446078016181a326c5750c9910b62ba842c8a7f15d429f46458e0a1912321c7050c850d762eb835c86bf175c676835e8c271c1468c46118e0a346a12dc6110c2608e212cc25904b6252a3d4c6110c260a023d3c94507b21db411c861506251e9611d84d704a610e23d1c14500a6052a20bc41712891e8611d84d704a210e223ec47d0912229a3cfc94b04721e5c3c584c48f3b10cc5e7479b84e60daa060c0c112da02fa3ccc5c313e616fa3cbc823104a08e23cac03f043a1a023c8c3bd006a02ea3c6c947006a17a21c4cbc104262f0a1c1c383071225623c4c291052e08da1a3c94b00fe14ac1a34787929e1b7c48f85a48f0b1acc2a287838dbe250a1bec94d07720df21a7c94b07720d3a0f6c9430a8a04240f6473b928a1b7c4a287690e751e064a0876d0bb11dfe17482eb12b11df61b2826905c51dee03f808109891de605e897501811dce03c81fd03a11dc601f83c5093d0d8e29583628edf25142c485a30c2e103a3b5cc771292325c64c876585de31fc62f8c6887c325341dc83e08ec309dc300841d0eb9))) (q (q (ReplayFast.packedGroup 6 0x253246ac793112a25d40eb84c4915f00cc11b46e5929e14741f4853b129a0c9c1d185090d22066c35f4681871615fc4b781bb046222143f987a7127d0e2e3b3857f12de0c4c11887b50fe50e161c2838b12b1178605084588bbb00fc46a439b929e14ec47d415582aa0e541cd870f036a139606687e08897113418e85e116dd0eee39786e483eb0a042bf41b5888a110c232811e82bf251c01f83bd12fe25e20a2cbe3067900de49f8947129a260428580f712ee112c0a283bb129e251426788a3114e1a84446835f10aa23042238037129e1da436f8312806f260c0cc840f0baa135c01e803709ca057c34081b503e913964a0876d115e16ac27285dc9307105c4a084cd129100de460844b088e175426b803707e622bc4a04981828a133c4b74145929a25dc1528978806f250c07b844b028a014c01b8194877725dc267887d077625ba4bfc6870f1125f636687510b910eee4bb82a512f2253210fc5530776087a220c3e909ae1102454c0f7115125ee3b3897a915f0894457497b8fe61f924bcc947007e249a4bbc4ad128d25d626e88aa92e32de447142b385660ad24b7c8a7140a228a4b5c4dd115521fe14d887e8897112c22188c09017253c440880a90fb0fa43b0451f8a3e2dc2197c32f10f925a6256844086470c8c2bb823692cf324c47c496580f2071a1abc28f06ad258e1c3886195e22bbc37f886104ae195a159c2c3056525861ac844c86a701fc1a9495f854a25524aec19b033a08da4abc52f086125564a683270e6101c605380708e631cc44a645ad808200fc2d642a5854a2532237c46f1a75254e36f87e48397072c4c181cc92a311345d046418afe2154453457d889a159a294cccf19a20e34320441d8a5215f420e493d98d631fa320c8670c8124ee64988f919650bd664582f519191aee48586ba92732dbc5b88147049e1682391cba10e4524de0cc8197128624d64a289338ece1f9246fc30f17422f7c391cbab0fba2ed446f451997be0c3a1bac44d17422ed208fc37500ce047a15dc2bb128d0136025804c84db09b42e042bd80b61c2210fc21f0a310aee15e8971057511c6256876088df11bc238823a8e1f1de401c87230181086610c822307051a16063870e8a1b1854286419f833e1a12498c199062524be0bb833e8bf717c436a433f8eda105c4f6858886030c0419f85fb125b0bbc62f492b878209e2494c5f90bf5249e4a383bd05691ffe4a7890f0ffd08165e08205178524964a286df0fd524864a286d70b8d245635484ae8b7703bc2dd49138dc6244633c85b08f8b2d6c3e28940921b19e443147c58a5a1f120f9c1ff03e5241e03e823a91ff0e3411d8387999e0e1c66847c5889a1d3418e46c3999e33441c687c509351aee3c984c48b431aec361823c8a97152c29e85a091fb2f041098bc291f70c9c15648c781ee224a300c6010839224e297890b086d20ae19387328f3b08942e34665918e1992372c82b118e1b9218ec79d11260c723d6c8c70f5917ee41585fa8593224c3ce82c88c6f20ac31b4429905610a2186c89306190c06449879d060116e6449879d0b711526449879d0a9114b6449852c8e0b224c3ce87048687224c3ce83428363224c0d8444d8f3a11322a1c79d1126150a304c79d0c11002e3ce800b17262ea213bc8c704ed1076463841c91f320ac65248ed8f3a2e42471c79d171d10ee4158ca680a710ec471805291d314bc28e859c91c7111c2ea444181ee1474220476181ee147421b433f8f3a20ac4498c77067d10b6463842d0ec123862198baa8d13065c344831291bf2f345cb8566917722ec45248358a8a20d246ec20b12b117ce2f9830e91b7042c24348d9928616144a040ed807e03b246bc6e7111e1e3a076c0ed11ab12b40a248d19172220445248cf86ca17a2213c42708560d22465c947095a0aca464c0f710ad1e0e29d85450f06253a463cd850a8e361a303c79d1722181a462cbbb05b9230e45f88aa840b1c7410289428427084c107823a8d0b03b4342479d970a06645c346e192862eb45dc879c833325143708199128522be4a288af0b11230621f8989087522de1548946916b015411d48b18eda1dba457c76d127d04ce25f8d30826304cc09848ad8bee15321b9c37312f60dd22cbc5410b2d22a628e81ce912f03dc32fc21d0ee50eae4a683ad13660eaa1a3c3c5068d19765788aef0cbe19744ad40e781de039a39ec73d11272acc0558ab48eb32e845da875891231fe4641470d893a1c32444c7b30f6a08e2443c0f7103121fe11b887d81120daa43dc36504121dfa3dfc68304e61efa1a3c94b04aa0d1a320c38710c21902016c039005a050a2c3c9450ea2161a43bc30f17962f7a322c36b136e0db2187c645061d1536322854c867b191419e46238c8a188a142c64505090c063228300867f191419f48758a5603dc21a89c3086d1906320823a90e71db42ee40af84e60efc05784508ca300e432845ed8cf217b2372c645174a182c5dc82850e361b921a8c10b0cf20d444a0406786ea019c1b548718a76151c2d3486b990a1daa431c8850c851d7607a8465087919966598cc90c7e16cc323864d04ee1d7420e86010a7e34fc69884bf06ba3364332885f8ada32fa38dcbcf05ba15bc38d485b864e143a42cc38d0936000c26b48578a56072242ac48911261a8421b48519286) (ReplayFast.packedGroup 6 0x140e3a88574890706c41ac4445992e23b2159c3270889076e15983e902aa076c1cd894c888f00fc1de80ba8567251c01f894d12920ef425682b2888b14ec28241db8906076a101cb97173e159410144438906076a167ccc919b1076e4a481db12fe133c26689410afe0b3c446888f11f224fa167c94d059e08c44a143418aa21bdc63b85f8859f25140ed86cd099a25044a687670b4621cc013897f099e15fc32086ef0f6a1ecc49f85fb0bea0d7c428823187d214742b141eb8dae1ea42c341db929208c41f4851d0782111c221844510fa25344de81db18be25fc4a284cf1a8e13344a0857f0c820a943da87b30b820b3c2bf890d126e14240fa840f0fca1ea40f58502859f0d045eb8b490f560a4c5cb8ba3099a2d6c5b28ac90e7a0d644718b9f17760b740a287f90016182c18b8c77190618c423284630dfe147407b821d058a33843d987b5054a2504696841507d2347c26787f30c0e1d9c189893f15ba196c1af835b048a13fc6b98563046e012c39187cd0e821464656813b18d21dac2148b6f18fe23b41c585f9059d0d064a18563081e223c3d3893e859f1bdc33241bd8f6a222430c81e50c36121c2e58341037a0b3a0f5c2d703d508c64bf823112890e2e5cb8549115a23843824231899e25342bf86a102aa08c44b7857f110a222444186dd0cb624fa118c9430a3a158a0edc97d128a25fc4a6879311720554267857f114e1a8411888850f6a1f044ba8949099a250449f86150f4e0e2c0ed870093071b3449949818a42158a380c9430ac61c0429084c492ff133c32082a5128e2534256897891bb14c428a850890f721ec103877e842b2f045e1821511b925a61f489690a3a110c284497d87d211c23dfcb49115a1c14388851f8a3e2dba344cb6f0b422dc232ac3310ca908b60cc822c8c6f004c00787be8c4702ac0cc86888b8b252c43485c486ab188c1aa4285850a0d52314c6230c510c5e142862884ef09dc18b443b887618da4bdc43b197123b621d8cb685ab0b544764293852623b219ecbe50679238e5bd88e286a70ee41a9465b8cb62512497c67f128924364bd894491f324bc4a2427984f2253246bc8f9129921ce2de89448deb1bd44a246bb8d76252a39ac97d12890cfe19f89448b2f235c4a7458d8b2e250a2bbc87312810dfe1bf854506220f3c043827306ed0046008857689630f9c097849d0e69068e0cc81a287ef16344a2419f87ee067a113c553044d087e258821e90631b3c4864759891220c218cc3eb06311576411855c859f012c167430f861e1c8a2fbc7590e4515362fb854c92ef2224453496d8dfa1bec3cc49618a422062162c19d00e60722161c2c3058a0e92168caf115de0b4437f48fb843a1c5247cc31b07720e9a3f7c7ef0b911f0e4a185f50f85098613085c0825b04b409582368e0b1c142a6446f88de34e22dec7670d9a0c4a225cbcb0be50c3e225875885930b2418745af8b7a27ec2d748d58a82245238ac51d0e292166226856490ab159c49c844c8bef16e421985f6838b10ec0e2835c8293052c4b6814885330a644714811879e1ca23cec81111c51dce2d189e70b8d1bde64a88f88b1b183c3b4897c845b02ac35f858d013208b237ac60f067d1b963b387e48dab253c14087fe8897112c5e546c585460a7443f43b5929a0c441da83ac86af0d5c4a6468189021caa255c101047510fe048836c86b711341ad8b70878310fc4c2843884f31c244aa42278956145c1e0822704f119fe366865a857f00fc25683bd0f120afa32dc1770c3d14ce2f786d488fb243c4a7425784ae1cba225c56f17590d6e5a4844a82d305a42a642d1800a195a0cfc12b033d08b611280ec84531bd437b85be83db0d6c69841698afa17da029cc61128e252463b82ef125100de29983d080532d244a08b5d02f22582013c0370cb6009c49f8199099e15fc446888f0f4e25042668948804f24fc014865b006e251401389430a8a2524267857f111e22340bb86a102aa03dc4a184cd0fc625043d3876d067e1ba42078589111216ac11288a708fa21cc0f482d1116623043b982290cfe118c11d822d0d8900a632d84cf006e25142bf888d111e1a84013894300a606644cb893f01ee250c2a28177082e1e74189894105ae120409481ed010e19ec014823a80a724fc0138037128a196c0b484cf0afe223c44681770d42055407b89430a8a1e9c3b686e90b12222411288a70912014a0b4c941099a2522014c02902d1196e013894d129e250c1f4851d0ac519064b788a7091221f2013c027099a2522303c7ef0675009e4a280270dbe00dc267857f111e22344a08767062605dc49f43bb854a1cc44a4433b81560c4a158c0f70956149c21b42038e4610cc5e541b581560c4a0aac4cf110215fa013c94f07d223ec01b8945129e0fa429d8d73197e2d243d5829311da181c2678d4702aa15fc5eb894d19c20c9c20a80f70a3a190442a85090ac61ed41528199033a02645d5894918ee0c8c13984cd079e1d0c013802512822d6c033836b075a196c1708767102e2d94045886f0676051c1588203195a2de462f88e31a5a235468f843908ca21641dd4155929e0fa429d80f70a3a1b944a6850902aa00dc4a284cf0d022504266894882ab10e44bb819b033a154c193893702aa1a444a48237079e00bc0da4977928213344a448fb8736)) (q (ReplayFast.packedGroup 6 0x2d944b88359089a080c5cb8549059223842f9402f805e0a844a643518a7a0f42017c421129e00bc3a7835112410d6e26b826908b50d4649f8421129e00bc3a789e706a2208c3b7435186be1ffa16ec3cf008e012414d811e805f00bc4a6429f81ea119421c4137929e242c09b402f805e24fa111c6a904be1902105c5f700ed00be1f38585005d068e24c855504460d6a017c02f0842253c39d8942805f0f9c017413581ee1eea017c93f0842253c01786df0b0a250a017c58506a200bc1948716805f131c210894306a202ac1e782dd0e6615542ac86b904e6185430b81a30416124c01783290e2d00be2108135098e124c1e7894305a6185430b81a3005e1ae4399829f04e602ac4a7847906be23042ce878511260dac08f80ef0749082e4f3894f005e0d7c38b847907be1e1403988c1044a1abc2b9820b0d950d46210894f098e250c30b880f0a2a1e5c500881f079e0b4c1398421129e0d44017835f08f221c4460811f008e0a2a38bc02f037a0f3c210894f06be1e143a28105046e012414546b99286253c1af8786892710844a181350c2e253c01784c7101e14543cb8a01103e09141e782d304e60d44139829f015611e41af88c110e20dac08f83a580ba1c5a09bc6670b3904d609a8137079e0a6c24983a48d67065c4a1466182160bfa32bc0790cc118d61de86bf1009171e3ad87f500fa0db20dec325037916e610e844684bf0b9c12f4591885218e2210c94d0ab6255217bcccf12c6334214ac2e705da0a52172c4a905ee07fa14ac20d10f5097e13382e2821b259c32b82f5021a23f4456425d92861fcc3e1402f805e0a844a6402f87ce00ba03bc4a900ee08ea017c585005d06962c889e70b1d039e11b819501cd068e4a7890b0d7100be017893e81c7041414d402f929a09cc2dc894f12861b7c3b485c7098e0f3c30382d3005e09441de829505ca13fc1128357100a1fd42ac85550536031c064810501c500be2dc8943129e1b7c3a3860709fe158c39d822506be00ba071c6cb08ad00be1e783e1098e0b4c13985b9129e250c36f878711d21acc3a2848108b60414210883701c60ca414d825d0c6a00bc12f823b034a068c035483784e6131c22d82d3079e047c023828a8e8f24fc26385b9129e250c36f8a01129a0b4c1e7881f101e1cec1af8273098e21c422d811f008e0a2a2e3c7570e8d0d4641b888b10e20d4212dc25b0b8d21ae06480cf047520064a786d7100120a635f83ac8fbb035c0e347db841a071a172c23b06ca011c1724635826e18d23dfc74f0b450836108820d04751a7e0cd869e8f5305e44b840af8a7602ba037c19d00dd1dae03c80c28ec31fcc32d407780f201da3a0c04b0b251cfe46a89428e6b2e7c3ed8518859b1da416645b98b722532391c135033604142dd46378a7618da38bc02f046d19d607f846508b117de0fd85f68c8312bc02382ed031918d609a82368bef03d424745b98542156c4aa429580920a522b1c6d70e9e13fa28ac80f0e6113fe2e389e70b4512865e5833c82bf057c2668948806f145401b4473911e25da0e2c7f9097e320c0e243ef8cea19ac41443cb80d608ea1d5c60f0e690e2e01f83bd01790cd62fa85ce85bb0ecc1e583aa858b23cc2bf42bb8036006400e872a84db325c21d422f929e0fa429d83d083eb0e2c2dc856f1159076e10e84a0837b0a74136415f9286133c4a281f50576057c0cc86df0db61b740de855b129906f6320894d111225a44a3415f83ea076c19a8941128625143b384cf129212f432082a5002206f44be8473048a22142bf8759129a24cc0af41bd845e25044a18767036a351c5a487ab16b62d945d582930016251c62f83ef0afe1ed46b9894d19c231dc1898bd71266168c0f08407159206f411284dd048a13fc39e8d2d1a3e18bc31a8359082a147407b8add060e2bc442888e30bee2e843778ba50a322eec16e8b97058a182c6348629028a158c11b87f90cae1f34641886b12f632b4318843b0cc911ce320840706250aee38b894903b607d419a82bb08e50b0e38883890a3d0aee4a6828f05860ef415d4717929212f40ed84cf03ea0fbc19a853b07d20ab2382c5ad018511ce23981db03ea0cd429d83e905591c0602e836a88e7251c0ed81f5099e23cc2bf84bd129107d64a08943128a1d9c0ed894f101e1b7c4a681f5129206d41de880483eb076c4a78825128225144a186df099e251c4a484bd03ea0f6449f4443877a20121f7c8f30afd076e0ed894f129a110c1f4839a83b711cc4a1870103b612241f784cf128225143b386df0afe1174189888f02ee24fa239c1db095a251a0edc7011286076c35083e90f0e25120edc473129e076c3b0447388e6076c3b04473918e1c044a1873f0dbe25121f7c3ef138e11cc4a788c70e7e1b7c4a246c186d21b041bc4655853a1952022c21d00891c064a28943004e0fbc4a786df138e11cc4638611111a223c4a087a7127d1ae633386108a4f1d4c2d1435b8a4e24aa183c93f15ba0d6a13bc277060d0fbe0ed83ef093a1d820edc1db097a252233bc8091905071664b81c484af095c26a461b928619dc38b861a8d6f278c2124007800e256a32bcc77129231ac1a08c7f18be0bbc4b3432f8a820cba30dc42513c6165230cc7dd0a311706578865715dd15d635b86b912b5158e2b388ad07121efa282c12512b1) (q (ReplayFast.packedGroup 6 0x125a4cec07f0a421ef60cd87bc9337222438544fb8e16251a1d4c3ad09f60ea24cac015001a257422645af8b5e251a0e9c21d01ee074a221c44312991cce4a683270d5e1cca375c6eb0ba5264e33d806504750dee06e848e8697252c1bd834a86fb25341e7837c871f0c9c1c740758d7e01d24c8c93f0b561db42c54857812e0a6a37bc07f10ad17e637b8c770bf11ace17382ed0d651e3e4a583c50f1d263e26682888eeb250c3ba867905fd0ede13783b6931322941528288889f2514227802f1281261e4a7851d045d261603985b892ff0404232845492fb2514373841691bf0664055841690bb133c025828890570ef440247c581560c4a392c2a507590806392820112851bfe667885d19a11b6e4a7881f10011a7e63b8949016618cc49687f88cfb1c24021463184a208ea1c2c4bf07090bce17982f0851325241e78288866b247c19a45b592822d6c2c1893288f7150c0a24419929a0f0c1d344018db616c21d5c7c50acd07c64a1808706e207c2141c2a5091211ec4524269808608ea0dec11f08b5069e415894c82b709a423187ba816b100434f40b38c6231dc6414029969224fc56e81b10f3a237c01480b512fa2b740d8879d11be251401480b3127e1db40cc8312816b2e5c0cb8b9f17ae250c5d58bb50a322f2c141880d05a20c7449b8ac88167252456e81b116921e7446f802907d225144bf83ab15920c1c1ac8b5b063a2bbc055894d0d2a257419981a7016602d40ad81bc834f253414e83cf0759056e3f882470dfe19ec07986ab0cfa056c20c81a70b690eae49f876d0755097633c825c93071cf41ac49818aa6155c4ac497f801e005c4ae497d832e250a499cb6512e1237e0cb8bd711bd19ae0b3816d02fa1b9c33546518a5617da2e1c94b08620b1c2e14505929200840118932872f02f42b58504835f06bc1cb821b019a1942069c0bd031e034a4b9c9450dae1db40da45c9928a1da42e44637899a18da4b4cbb9179d258e021811e8837253c18a841a86e3018c048837092a72224468414b8622052a12fc3cf04bd24ce1e787c29257012c1528273079e133416c420396ba25045a4820292431b7c2d34783854a088c4a3469d8f0621c2263c4cf098e22aa081c1030d3924364a48c770e5e18ca2c5c58b127d080e0bc82028f87252414787c29037151c40d45dd81ee1772348c51b071d19b64a383c5007e19b2130c24704c1138e348841909c511a6234894492031cf4014486190c233421c2cd310c920e12259c4b308be1eea470c0ef002e257428e806a868f0d1c4a5438f8a760e3a358c7670d611b2e1f486cb0879237627f893e863f207c18f894a8f7f25143b485258d9a1efa09fc057023a149409f485b929e155c42d4581833213fa282c18f0b0217a209fc13f0a09096e12d894491ab03fc11d41db825e076a09bc94f104604da463c281129d230629784eb0b4d0d464a7851b07d20d422e1c5c30c0a020405d477d8efa08ea45dc1990dae0d8a39fc10b0212137a359c6b30e7d22d6140870a9163151443f45bb8d4a16ea449c94f07f2156c1cd4363843a0d8a0a4c0f302e2052243ec94f0f2e1ffa43dc2730c9d1706139836c8a231d744d1829e835306ac0d485c1127d0c1628e8305129d09f611c85ab04f90b5616a8b6f05261eac5a4899316e1088e111894887bf1da41ef4343832e1442187c343061d1b9637289448c6b18d44a6410d821a25223f7c0ab0fdd11e6150847884bf097c4a445638ac6251201bc037129d0b36166893e8e47100439145038a062512159c2b3129d149e293894483d707ac4a245bd8b7a2512437c9831289219646e894e907326044a7459d929e169c501859c8ba317444a1428d9202253a121c28d04851ade4a186b70ba506960d2893e8d2b0a8c34a44ff89fe2512118c231129d19561ff86548bf720842fd4837803a00640a348358046007c0a3436d8a8a0db23a8c9450dae1d4427f4817844a1d44028414b872e0dca06dc43d01b6052a3b1c76312891f8644086ce80870b8c02182d88a27151c28943d187a2253a3edc4cf11551f0e1b282e192920b844b982e28ce722c44a2466b8ce619ac2db47bb88b6263c22b47a983f604a23c8c0f70a56053446440db8f46036a3c7c94b04aa19c230fc9450dbe02ac30f478581f2071a272c7e109ca031c26b475b92a625121d5c3ab12891d1e10e80f7008a26440a1471b8d7e1e4411b4717910222ea121c26f048518fe664863f0b66191c32682770c0214fc69f8d31097e0d741c08cd88e1b14bc29085a68d9f22e44524587928a183c2c346b990721142357c55b12990d6e1ad823a867309cc19c43c9847609441e4430f861e1462320c389028d098e66b826285e30bc40ff407580ea03022e6c9430ed217322f9c8171281085e10b81ce86a30d444a745558d9e24422a4c55f12822d745b287a88a872e7c3708bbb0e350a2e025828a8a4702ac1f242c790de0b1a1f7c16707dd12661e7849384e6019a23cc2a5051e23444a3442d8a461f6a042c085046d0c3e39e855f16ca25c45d08543061e080a1fdc27107f620d21c2cd3f0a7e10b2003c85d070a219400340e789b2039a226c073026910861f384d70e190fc630a831281cf0fc407343df8d9a0c4a1e8c6df0b49034e35580d311690cde10e8336874b1a9423f42c986361e3a101c73d0abe) (ReplayFast.packedGroup 6 0x1c2c15f809b0089032e065893e85b72d6c292428d9a5a18fc2f740cb8dbe1b5c4a6803b0e6e1ce4055894303321dbc1af80cb0912209c4a4828b928e00fc10e83bd051e07741cb8979041614bc205854b0fc5063629180f198ee31fa065c35f0076229445582a5129a251c01f8949077a032c17385e881971b7c36b89471292253401f80ab077a08740c7838b0e721cdc3b7882712860664254823b01e2073c297854b01960f3c1d440cb929225344a1828d109a211c221885d06c2163c0f780cb095500ee4a680ab051600ec4a68059129100ee4a3803b077a1de40158057127e0d7c2bc82b70eb2063202cc6e90dce222439b87390dae066449f876f06be117410e870b0afe1224267803901ee0d8c0a1802d129601642ae8275050f0a1c4d882da8517183c49f42338dd21b9c44488b508ba12243a341f18bde0fa46b841dd928e0b9c0f841d5828a2242052c27307ce157c05284d7097a253415083cf0085029603c894d127e224c4a683cf0542151411189410516021c12783e70e8a042c139855f096619ac0cc81dd03aa130c4a2876d0f02237c2438899113e13fc3f2822503461394052830901861fd41c18041046a08cc2d0466b928a25341e782a10a8a088c4a0828b07ce1d14085876d090e22743358897129a243c36b87330ffe167440784988cd7252c1bf894c8ccb0ef44a6449f8772127a27dc2a5051e13ea1f7c3ef12e2238c41689828bdf32b44a58d2d0cc9179e26c87888bcb1b343db45e3807617a22e6c8ad028e15f22dec85910ee12e421984de8b770ee4338458782f225c21dac3cf051e0ed212fc949051e097a2b3c8291299159629588188abf12f43dd454f8a761e6a17dc8530aea1b02172c2e505f612a2178c1450d3d0b9617882e48a93260c2be44df975615f20ffc9430ece137a0b7c95903fe05ba21cc43d134610e20d8c1b112e2238c41684828a4b0b045b288e30b6a2d2424143b18c120ec21f2c44908f6182c0f983e4861b0b041864523993223b228ccc9912f510ee64c843a89d7325c4bd40b3901202ca269c8091909131e3fc80b2867b2f3419e44b9979a146216ac2d5174512be16a8ba480170b54005429385262e8a23dc29317491126149800a863b0c742b2440d863a159a1f9c31d17410fbe39e854e878f1cf42af41b18362153a1b3c5e713110d663be894880eb26344a48289020a1c2200ac01500e90d0e2928944862b1ac44a24307802616ea13ec17704f90af637183ee82f70c54348413782f604da142c3e9068504ae09584c683b7222c33541938bde1b741e341038326040a0e0c00f11c1067e0cf8563127d067e0e08b5d05aa0a640cf8bd7050a051448082bc838307042b1893e8383070439e879c83830fcc5a487ab05262f5c0cf8285028a0d9c15e81c1015616f20e0c93f0382251436b858683830874564873d16920c1c1ac8b5b03b60704223894c87e72d243d58293128a1b5c5eb81c918c21cf43ce819f050a05141b389350ece21cc2d180ab0dfa1bec37c8771127e251443986d707b20d7c30a855511121e7c3ea88a48763182c1d843e5828a0a121d8c47b05090d9e5d286e0839307245eb8316839307245a487ab0526067c39e879c83930724149873d0abd0b2e4a18bad086618320e4c00b03922e8c3058bd7062d0b1633d814e858306c42af42bd974a2e8446241c997ae0c5c0cf81c90e7a25145cb86cd0f6e152215cc943175a10cc4b44223821220520f9c943175615bc4b441f184a20ae20e4cbad1286002c219860c833f002c5d2860a82b30b545cb800b1746182a07ec94b06361e3a05bc3190d7d02c6297851d051900f649f803c8113089427f403d929223dc41180b7101e25240588245101e207c47b88f308922514044803d0a7625344a483cf04e60dac27e84f909d61abc3b982c5044a133c22d86b9023e03dc02182bd039102c61f480b0816f1e5c1f483d90cb62362058c94d079e14ec05883e50a46187c4be88d881630a74151895d0e2502264a2880f103e14ec4a68949079e09cc1b5808b11e202c4122808909f21abc05b8585065e250438489730886251c16284cf090a010c35c811e81632514411880f103e23dc3cb8177016213e41ec892f11b10226122853b129a0f3c139836b011609e404483e9016f250c41785cc816325341e7823f07b224bc189894112860b5c3988541053a06840cf8709081a21fc35f836704ce03f4058403d929a251c10f8949079e0a3c0ac82d70ed21db44a189410a82065c35486b3044607c43e1875909a6099c25783f3007a02dc15b4159929a1f1441540b7879e0ec411184b902b207ca058c709053a1a541e7854110fe06842f1808305820b2c05880b71325131e08285e4889324fc4a6881f12920f3c349879712be150447988f7104a208c407894502ee22dc27f819707b20c4c34b894105ae00bc26384490f062292349c95f11e623dc49f8949048a15044a684ff0d261a5c2d8810b09b21ccc13c88ab09f2201a4afc94311e623dc40f8825101e25143038949088611244a348b791ee208c32d893e8ebf1a2c2ec4449929a0f3c399875f117e0a944af88890afe13e427884cf0892253412284f109f21ccc33a88b6889325042428807015e11244b148b7877e09cc16e898886130c2445b80be93431d9c3ad499f91d61f9224bc49d0262))))) (q (q (q (ReplayFast.packedGroup 6 0xa440e940ed8a3a03b41e441f3929e0c9c285895d130d074e01f84ad0496249a0e2c2670a0901d603a8223129105ee193832b0cd102de1e783e080eb01d42b1893e80eb01d44a183f7127d01d64a1893f0a461b5c4a4893f12861da403a894b04aa253418883b900f602dc12b809b0bd603fc2a38814816f05ec05b8d71082a0e0465f8b490f560fbc5eb83e508f607cc0a2869f195e10a431c8c771a8e07144a58311077209541e788b90e4a22920e2cd1f19c2110c2d98c5f038a1eb203ac943129a24fc4a48273121e143c2918511079e1b5c438836b0116338456e80670ed22d243d58ac907de2f5c1f2847b03e6051434f8c77099a05e46a38cbf082a205408580ff020a109418182d101361f0c38e84c3128e317c30c889118d209b463f896700ea243c36b8871102a042c45c81d3102a041407f8273099a06bc16e836683a71ffc275816712a501d668f82f51ae206bc16e84d500ea147403981d2835f0fa41df417b81560f7a05bc3190d2a0f3c13984cd0c6e0fa4113853b015e0efc05b82371006191422f805d035e155c0bd4523911e223433f43c5976a0fcc1e289508a230c9c19586108a1f209429945038a3a1442076c51d0eb9034e1de803f095a03b435f80d2835b2f0c1008bc08047008c010809a82ff05fc0c580ca835706ac0d680ca8037006400d809a89f7252c1b484ba89d71b5c321879689bb0f9c03d868089ab252429d832709620f3c31b82730e021c22269c63704f10f1641a82d084ab251c01f83c504aa19b44d688ca85db0bb45da44c392a20fcc2968b4916ba1d3c49244bb8bb620843cc44b386660a12258c98f129112ae42c8340892717e4659449196ca161a243c6d7129d0d565d6835512850bb60bc8950857f251c14782ed057d0b7e15082de88df259c28c44579172137445243598cee0d620c6cc6903190d564a88354889b254442c42238a8a088a21ac2a109f5103629d83e90a1d102e2b1894e831b134c0c644078d4212444514131846e04c419b43b5899e12f445143978912127445243858eda198c5a483ee8707138401e890282d3250c5d6843302d10d6622287650a450d5e219873486ab2ed41a0c43310ed0bd669684eb0bde331c1c0863b19b216cc1ae838485d714dc298895885cf15b465f8cc2859701fc3814149893a0522153c3e9090101960ba804700c90a360f98b970a850a2e10e80f7093a04bc3bb4275854e12c2119c5bb129508664a286d70a0507c66358550839f114c4e4845681bb03743ee41b7881a15f43f8851e825714ec24940cb89aa251c177894881371cbc4a4405988ca06da01dc6df0dae2e5c30482cb128610cc5d686e90dce06646a387390e6e2f5c065894b0076251c62f8889062e23440958b5b05aa0ae42a28145098e24fc3b7835f129a33842ae845d0afe09d4244828d099e252463b8b9f112e0f3c02c8891176a135c43b8453013612aa095c93f0076251c36f87370e72250c0cc876f0c2e253400084d9046600cc095823682bb0fbc2da8b48807700ec1af893e80771ba437381f1054a22244a6894900760bb415f403b8076183c49f403b8dbe00ec37486e703e225244a68889080e0a9405586d703320d5c4a4894302ba1d64145415d877a252413989430a8a0f3c12f82e3039e12ec17580870b8e057410c85c0857f0ef42f141f19146133c01d894d129209cc36f89430a8a06641e7828f04be010c17184bb05d6073c04385c1127e02ac307866506ae057410c85c6839f010c1ac84d7036f040422940cb8dae06641b140b1876a253201dc03b0c1e24fa04dcc771292105468f82f502b609b41f48d710136317c6348c7f12ce14642f7825310e9026e01080230af20d6201dc6df1286032c37486e711121b5c5cb8bd708662eb41468b9f176a21dc0e788ad013615f415f8b5b021206dc010803b09ae1cdc39c819906c604ac49f894b0ede0d7c30b881f000215742bf823304ea133c0198453046e151c058844c81372f5c36b86df128610cc5d68b971592032c37486e711120a345cf8bb510ee073c45683c705260ae40a2809b18be31a426988d1007606dc010846f000a008c30482cb06aa131c68f8ce10e6e1ce40cc8d4703e2160c0bc894083e32d241b18179129632b44a084290d1206a426b840d15be1dbc1af855d0afe09d44a48c77099e1cbc63f87bb088a259c0f8428d87de2d2449f835f0e15073e0db80210dbe1b5c5cb83c705260ae430482cb17ae05141aa809b18be131c37486e7019622244688d1f007633844a684d7039e35c447a83e90a3a1c8445241cf804211bc0118d4718d2134c2a88341087614642f7852b04a60d4a0dbc6df0dae2e5c1e38293057218241658bd7028a0d5404d8c5f098e1ba437380cb1112234468f803b19c2250c2198bad0332351c0db846f0476051c32885f7195a14742148d71051a2e7c5da887718d2073c0db86df12861ba437380cb111200ec11d82bf0f522d6a0e7c4d302d2073a15fc93f13060d7c3858b48851b0f1c1f78b490f5216d20e7c5510682148c659828c836f1b7c4a186d70332225a04dc09b0a5e1ba437380cb111214ac4a5881f129a02ac2dc81b7114a0d7c49f41b78fa21f543bd409b8dd21b9c065888911a200ec4a680ab0dae1b7c4a18199043a00fc4c285b9095a03dc10581cf04a206dc21a86a1023a) (ReplayFast.packedGroup 6 0x53a269c947077a00fc14788ce897f1f8c02c86a10fb50da61b4865906f112de18e84150875126e1b485c281e703cc23285e102850f262c8818d05db16cc0df83c8831705fc0c582ec87930d741d543c582160cf21d5cd2d082a0f221b3c83d197d001e46688d3090a117c00342ed997e32b44a581bf06ce12fc294417f995a06343968cad129606fc1b3817f09350b461ae85ff05d909a63f1835a836f05745ad89410a5a06da03ac4b700ea20d4168411d823a09a2168c70705a106de269874d06e906a65ad8483075606a40db4321864221da1dbc04306b50b9e16782e7076d0c8656e81b1078a24fa131cb5b12822d241314301864222b2131c61304c6333c668838d0bfa219c28f8300801712e400544df895e002a25cc3f7095d113624884ae868311341a084df09710c86011801b11f906b61ae81bf06ce06b419044dd975a250c2198358883b06fc20e446b89a621da176c61305d910762d9835d07911046235894083e307c4249440d89ba217c1c243c982660f24195843b08190bd61b486bd05e90c860f8849319850bb609987271a7a192c190841084ab09541764411883a104413b451384620a32185c7f30615143e287823a87ef0f1c1fb815c89230b6c160849086433504190443b9a7e0c8220ecd4708390c366a3830c8657351c19544119a8e10421c2c43b070910a6214838489bb10ec31d407580ea231225bc951118911de4b38cb486030c044a441b7836e13721c3c387128910be0808476801321e40044287850e25220e9c1d3128d0af60b682bc8803221433c8400861710bc11c4181896e0c2c0c0450f84a211020fac93903e9095612a815c8a0b09cc1e788b0891b12342a644dd92822d7426e44ed808602bc0a444eb997e0e040df44dd82f21522217c679085d1356288849886ab11140c68023035624e41aa430f878e0fbc23d8075118a05140c68445091a0c3a269c0751769132e13984cd08a5130e3b3859489771ed4452426d969201d45cb826d040511b600c8943004217544c58914887b03dc28e806b097611c219ac335128504662528437087a0464236823a8947250c11c87f30cf21ada0c0c45f094606021c3c7690eb50a564c084a50d9501264a484cd00920a8c1444217870e250a0e5c295039507e60fc8216897f330c00d893a897718c407a85710871047e1e7850b023d0cf62678813100d043622989c308a103c64a08b97078e0a4c0ae854317562e7c5da894316b62d244c1833d18ee22441618c6918fe0434078405580aa050a255c3ed0fed12563c88942870f1b8c3ba41ad972e0e341c381ad0b990b0e5cb815d173e2d6c4a08b4913060b0a086c10d092a259a0d6c1ad101a1b0a23bc1fb08ed125601181ab10a9123601181ab127112060f4849a867b12841c484a1067a1c4428f857c84db0b0c24084ab0e9a09b2240c34105872eac5da894310ee0b0c2de415d878e0572224c4af0dc1109638483cf0759002648d8008883322fc44488a4881b0c7413b43ff828a19da1fdc7790fea1ee2190cd470a7d00c6190803300610fe635083e90f0d0fde0bc893282ff330c0bf893a84ab05e412a43f3858e10c21efcb6511c50f2625f8648876f332466d4385998e18f21b3ccc719b50d66224860c8697182430643378892182a005c00b0c150cae6b8864c863b35c4300430d9ae61932183cd730c010bee2328439013e116217ac84f05f508d611a894482af055c4a242f38976252a172c40d129d0b2e165894a85bf0bcc17242dd801e0c1a15ec17d057907160e28948856717944a2429993422512136c075063904de0b5813684d70d644a4407587de0fca00ac0150446252200ac075002a250c49f894f123e1b5c2fa87690b9e253c36b86f30dde16741af85c8802b0054111894884cf2d241f741b58ea622f42d44015927e00544a187690d9a06d200ac53b129a099c4a383e9044e01d449f89430bea1da4366826b0aae0fdc4a484cd0d2a18dc13f81af02161cfc27286b7108220f400a86f10de61e6200ac3b906320052135c53b129a0c9c1f48075127e250c2fa87690d9a252413f88d70832042c39f86b7108220f428985bf0dda13fa133c93f12861efc3ca4257899604a212ac30d12e108d63a784fe843710a431d4015802a08da0bdcb4907dd05d634a8683076e08da073c6d310c501ee0bd894a80eb01d40ba8563127d01d603a807b07f62534097833701cd01ee0ba807b0ac624fa03dc94d00f5052611d826b037901ee03d807507ce127416f894880f701d44a6821b12960ee418881750dae24fc4a18769025e052403d808906261cac26e835f10360d2a10dc175127e250c4878075129a1b5c097848d0a4614444388481029202243958499129105d64a7817500ea09541fc853b055905d603a894f0ab625320abc385053101d64a480750446250a03ac0750f7e24fa08fc273116101d603a894f023e15044a4894d0b0a18dc13983ff079e1a5443f41219106125208fc075129e14ec4a48273099a250c49f87690d9a0fa40d788150cea14d4085894d079e0c9c3a1825706d6047c04584250e3a099c0ba845f0aae139401c80650242256410d82bb02ae08d2133c2b300ba134a078c0f10a31034e4a3803f095a034c14783bd0ad5092e27686ff0495095e4a785530a2e103212ac3271299092e2ba856083a7)) (q (ReplayFast.packedGroup 6 0x10844f889450ed2064c4a083890c2a13fc2bf8225099e0cf408581e707fa003404f86b90146004c02d805d0dde0742009c3eb01f6042c2bf84cf044a25044a483cf04e61a9438482d910ba00942ec80a10d16244420c400d8a8e247c4a48273079e025c1b58193128200bc2108099128a15fc19e81e7099e24fc4f884ff044a0e2430a8067011a151c48f894904e60f3c04b836b032600bc21080990afe0cf40f384cf001a004c0878113009e01342a3891f129209cc1e7809706d6017402d8007005e31dc0698c5f17ae2b740c982db16b6137c18b844d1282108404c89450afe0cf40f3828d028a1a7c49f89f119c2019c04d818b11221da4045810b07fa2eac49a8ac91a3e32fc21a80e3169215bc18189830641013602682d8811b02340478111021e09141f68093012a1064444835b072e1e8a026c0430099064e0698c5f127e25143b48bd70a8e247c4a48273079e025c1b5808b00ce1b1c0178d1f15ba0b042108c77000e32fc25c84cd102a088c5cb810b01fe2eac1fe829301360d6418b863301b6016c02e8105086a038c5a4889103620a340a2410585c2010c3ef40e3843a15cc4648201129632b43618ce105d9036e4a48815020a03fc26683cf04e610fc384896281a7151c48f894904e60f3c04b806701b625244f880d281b7250440a80ff0f8502662a3891f129209cc1e7809700ce27c44a382bf09ae02644a080d3871202ac2214099929207141bd40978a8e038c4a0802f127e10844a489f1128a1da41c484ff012e185421a80991186106442e89110cf21d7a04cc91f0622252c2108511121e2e5c5eb8add05820a4c2a380e305b60ec42a181450d3e00bc4f88941126a2b2404b8583071202ac49f8ce116b632b468f8c771292001c65f894718c20d1c177889106820bb417b852c812f25144f8802f0a8e247c0718941071202ac49f8ce1012e247c188894b08421444487852f12920f3c139854701ee087422240978ed22f5c5ad8add05820c444a584210a22243c5cb8293121214bc656880f1a3e31dc4a48007197e34b448e8919169206c42a183b1028a1a7c04b8081032602641c3893e81332b2424180db054602645a48b5b09062e5c16082930362150c0a28941082a09cc466833d10ba197408585d904da092c20e40998afe134c1a388350681025e48f831112961084288890f043a03dc297802f1a3e2b744a48007197e151c09a81c7132e025c14c89410092215c40a4097843a0c944a482730346027404b809908a2034c267857e83472eac5cb8bd705820a4c5a481b10762150c0a2869f043a0c44656894b064a0ca414d871b0092317c5ad82c3090633840d64131929204c42bf84cf0d720eda06dc329079e09cc14d86a50262091444480da8263251c17d84d281c7252402480e3102900be49f8949123e0f3c210827313e2151c25e82a107ce0b8c021853506721d1422d835b12c60c4419483250a22252c297890f034601e423583a10ab20e4c4a2813f0262113c01780bf128208943f541318262025c09a446b923e151c4a483cf097a0f9c19c82a104e6116c4b183250652125a06dc0ef114a08743908489117e118c22280db012a0cf4451444587c2259221fc94904e601241d2434798ee2524003891f128e318417783bd03160d1c222880a884327c4447888d0cb624fa20ec26b08390f86031843e816f02dc4a64389928a1d9c189432b8526150c4b48641126507b60f6864b065612dc13b438587d6138a1bdc49911aa132a1bac8770317347c4488cbf031501ee188807a849b252c126823283171cb423783850b66062c1d541ad891a10a42d981ad075505261f786c906ea2e5c0a4898286b30d6419b856f172e0a4a185c7f1071211aa09bc00713e2199c09b830a80ab087401c80550ef1011624e8044856314ac210414989722d6a003c0071291035e28e8994802b035c1bd4007928a001c48f873311ca23bc4a68511079e135413989f10a8e10d43038731088613e44a388bf0fb613b2003c8ef000e0a941da854711de2394139894d0a220f3c36389f109aa147c00382a3053a0f844ae8149022e08ec01c83e90e26089c00a81ae82930fa44a6800705460a744ae891f11ca23bc288854713e2135428f83cf04e6116c0a4803908f20ac400a871287c30fa435c4015872a155c10e84e50e1e031449a8073128218dc11b4007923e2394477894d0a22151c4f884d50e66147c221894704e60f3c36388f107c21cc41d4894b0aa613f427c8557058e2514291894b043a0964218877b0afe1c5400a81b5000e2502291c027015e0524021451f8c0e251226ac8e511de247c2a384d5129913ae24c894c897300544a24281928a1b5c140876307c61f1a0abc2db02ae2b7a246c26b18ed0c3e4a68945061e147c4a7880f002a2504188894b0ffe0e6444688f9127d0c3e4a683270a3d075636687e880eb2d244a2801516b6260c25c815d12822f5c03a81d5061d07d649d848d0925062e1ae84eb031506ae5d589431276124c01181ab03e910762c8841c8a3f147c4a2801512820cfc49f451f8156251c4a683bd100a252228cc21b059e16cc1ae864702660c3421d830704ed062e3968cbf031506f62a2897f0379028605080fb115e1aaa28bc03900860e5405e41f1927a07c4496893a888b203c40242ed8b221114176414f894a) (q (ReplayFast.packedGroup 6 0xb44a380f1129a015c2bf84cf07d225240ad8197044a082c00d8837003201dc68f853d0fc6105403488cd11a600f42198b9718ee317c5eb8ce1009e2eb41a58317121a2eb41128cad128a0fa42b68d2d032e10cc5cb8bd701ae1c54081808116b61e6416a884f10a60ae43a58145169222441f7814913060d5443b8169043607c449485b305ce0b4203bc02b0a3a00b44a380f1128a015c2bf84cf07d225240ad8069007a065c48588b902421e4c25d8673081e089409b87a70416076c001803901ee258424d4069805a251c078894d0afe133c26c832707d2027a02bc94506be0352027c9450dbe0e241af8116805700b44a380f1129a251425c8941009e24fc19f835f0afe133c02b802d129a12e4078893f128a00ac1dc894b12820cfc1af86d70ec6251c15481b5007a15fc27f87cb12d9015e4a48273079e0cbc19383e9013d013e4a6802b0772252c48789450972250436b89430712045c1af893e805724fc4a489450dae12e44a08137010600ac4a4827301e225344a284b9128200b44a383e900020cfc1af857f099e1b5c27f876d043204dc22880770216250c17f80b101160c9c1e7854e8057251425c8941067e0d7c36b84ff0eda1e9c039853d129a251436b84b912821e9c122813712920334078894d128a12e44a0802d128e0fa436b87a7048a086419f835f0afe233446984cf09fe08943b685270c2a0f6409b87631292013c4a289490eaa00ac02b8273050d013e134818f006601a4199829d04de1fec02740cd864e0f3c139832f011d020e27884f3074d01de4a4894508a2041c03482690eaa00ac02b828680e712e44a08943000e155433c86ea80d308940c78033034208940c780330666020c11b404f88a2252c085803d06f20a042d88869045100b64a68949051e251403486df12861b9c37488f50dae066410e80f10a3a17dc016899b057e01dc02787db04bd00b64a280690dbe250c36b8199043a1c540164069929a0ef403484b9128204dc2bc8949079e0ea2034c94502aa1e5403484690c1e24fa034c06900e625341de8949079e0ea2039c94d128a055430389430152029c1fa8585129101a64a6894501e205543ca821d054a1c5c0348607073e0e8c142894280d30a4414b83e90a06257428e83bd00d203b400e80510302044403980cf019a1e24077848f087205444c0838e81db0fa4281851d077a03b43d082ab01de02ec039878882ab250409b894d077a15e41d483cf129104de0558417127d03f606b851d0e2a1ef449b871a805b01e407e803f043a03dc2568143129a087c28e83bd032e17dc0fc857b07d211c421c843d055e117c016894907b60f4c1e6816e81fb03c401f821d01ee12b40a1894d0a3a03f409b83bd1102242c2bc81171286065c44385f7026a225c040857b02aa2342081c10302e905563e086ba826f00f407e894c822f251400386df0705044e01c874682230ef41fd410f81ae02d411b4105921622041c1409381260d3207dc4b90e46035c13a40f5842e05da078c6af034e2522072c84b0b25038e4a286df01bb1d9c18940d591ea105a069c40f129d02ce07b856481631b7c00381fe814301e40e8809100c615a204fc94904e60f3c43d867d037902764a3803f077a251c256883516de051c2bd8251119626b44a44099933a08da04bc0b71291024e08b82ca809f122445f804f128d023e212894c80bb222402e408d928605f412e405d8b3609f202dc61d0c42162a027c28f03b901364368308805f253c0038920804b251449f8bd7009e2e5c0128b5b05aa250402e86df02ba150c0a283b100fe0874003852b01ba0354026802f129a181c1c48ce107b20d7c2d284e100b632bc65f8381016202dc62f82a3053a11e421a84c7032a347c16183c880bb0174055837c80bb009436f83891281016e003831f080a230410b8913043a07ec3c2404f809e00944a086df111a223c3d3893e809f013c187873307d215fc23284cf077d013e0128941000e1b7c2d387670dfa168a026c0a3013e071a017c50109ea1162012c93f043a14ac36f8769099a12e403f8025009a00bc407894d077233844068b97000e03540f18bab0696013c350809d09c232bc1a480e50d7e2f5c07a83e708261e3c20481c71a3e317c10783170ba6173c19a8cbf07020f3c05b8725086a2d2434787ab06261f9420382930c5a2b2434d896915ba2bc4101814501660f22027c4b900fe037426680ff07b9013627384f501a900be00385a50d420b4a012c273097203fc26686b908a61a8403f86df000e1c3410e80dc800f001c4a640138f020f142bb400d928e318417781c90c65001e4a4800d08f200344a4891f079e09cc4f88547000e250426682e1008601ec363806702360414232837a800f24fc4a2876913e20cec4f8893f07b225143b48bd7001a2b741608949123e0f3c210827318ee001c65f8d2d0a8e338405b894b195a242c3088511104a14543cb86c706d6019c22181370dca17b415e8679128e317c27f8b4915922e5c11281b10526150c1d881450d3e00944a48273097a010c171811b04760ce423a848b09b6004a012c15500860b8c26b811b08a60dec0a388fd03ce2d6c5d582c301e2120c2be817f085222b41ae81f1068a07b4661861310c2098a009c1870981003604c8547123e252413983cf012e0dac045802f127e) (ReplayFast.packedGroup 6 0x25220b9c223129104be022800709c203a4041865b127d01164a689450972087407b894b004a01fc1b187910a560ee407d812f093a0a2c1f380450562071c0cc8943086e06e4048800704b20d3c164859703b603a444d88a10c0616b4315825a82b30134382415397ae0c5c0cf8c5e82a3347c20a81c4801712e45ad800a824712e45ad81231692260a0a7c945090e12e44a08943000e130a09dc943175a0d5a091c4b90566250208cc1e30a860ffc1764025804a253206fc26f039d024e3b384a280a30f5c1074025804a037c4a58051012625041f4821702a2250c418812111f224fa06fc02500a2024c4a0894b0636267406b8363049a054c11b40939296146c18d83b9097202d406b807f043a024c07b824d025a0d3c21381c7046e024401982c480a325240a784b9128204ec012894b128a05cc4a186cd10de05c4112860702b20fa42ab851b044e0c6c1dc831900fe03dc4ae87d902b60d3c02880c10122037c091811912b105ce0ac802512960c6c4a48175063206820b8c4b903aa25020acc94b029e12e44a0893f0dea1f320a9c9370f99053e012813b0aae252c28d822706360ee44ce80d706c6221c03f821d01ee09340cc8943069e071c35f823702a600cc3e680c5126a048c06f894102e62564096814e827700940c0894a81db251424384b905b604ec2058ade804b08844a5807f043a069c4a280f7031e25341dc824d0466094c01289430f22065425c87d9128212a402880ab082e24fa028c219128900964a58221129a08cc129807f069e25140c7821d004a250402884b90f2101464a58945031e03b449f89450ed20c4a012c3b9128a1d9c3f289490c0e03040288025120d03b64a5822102e2253410e80f712822f5c3c78c5f02b20c5c5ae894519c208cc12983b9031e24fc055894b0a5601fc25c81c7172e2eac3b4860f00a20f1c1fb88fd04260cac36481ad01d905c64a6894b042e25141dc88b9013e12ec0d3821d00fe08840de87b3127e034c0b88943012e08a40b687a7128212e43534229842e22e404f84bb044208e4122824d0d7d05c60de894b127e05c404b41bd837a085a04bc2a5012d069e4a5894d0f9a087403f893f034e1d444a741a7834e1252110c94d0622252a10cc81711b9085e4a582170622253210bc78f128d083e2c486250b31024e4a5807f0a420c6c1dc809284170f54016831280a7347c4a4894705de31dc0068c61172e250c5d684330afa112c396846f081a16cc1d5835d059e11dc0298bd71159080e4a387950be503b64a58381195e317c68f8cbf0942131c1e48bd710ed035606a80ed0b3d015e2958051017e06e402b41f581a2189c05c4157877a2532037c0a700dd03ee2ad80fa827712e40ab4139827604e406c857a8357151c29e85ce82cf07d40d540158d72073c274801480d31da4034407380e61b644a7407380e6253a087c4b9021d02360b3808c840313ec1874025804a253a0dbc255036d07e6179830e805714e4015885a83d707ac4a741f392da0c3a0f8c1f11291067e0cf894e83db0d6426e41e38a860ec417841dd800e07720edc327128a0f540f141b18c8e06c421d81db04ed078e303894483bb045c1e8415996ba250425c815883b70c7401583068393253c374850c81c7038c4a74007800e253a0e2c02b0a3106f6468894e836b00ac28941b180560c320d6c335129d069e1c3894e801300244a741a3805607ca0c9c02b05c900ee01d894e831f22ec4a741878056261a0c0c02b083505fe015889282eb00ac1a841718c3e253a0b7c7e1129d00de015803682d300ac117415d88e6253a0adc02b10c90556015823082a300ac41c413780560e6a08bc35f129d04463cb894e82131cec4a741058aba253a081c02b055903d6015850881e311744a740ef87c6253a076c917129d03a6446894e81b7239c4a740d5920a253a067c909129d0336374894e8163208c4a7409f9102253a04ac02b0a0d020e447894e80d30b5c3b689151281015e29587a4809f11fc1e080e101d204b43954047843a119414f817108fe0384087812d0e3100f629d82a6805b1da449f402b8056035c4a6894900d2011c4a68945007a250c36f800701e200ac09b806900720a6424f894b020a1d9c027802d128e00641f480d70a3a252429d83cf04e624fc02b857f0262201c3848283086a02541104047928202d40238709096101a601580f701e2035c28e821d128a00f44a186df129200b44a3893f00d2250402b813707120a642bf84cf010603c44a68945007a250c36f806912820e2449f805707d21474003894900020cb414e826f049a03d4082853b079e1264098408381060fa428e802d128e03c44a28245038205dc26b872108b9020e11b803300ee135c0d7407783721daa034c94d127e0fa401580d712921a5405a84cd021e0ccc384826f04c225344a2803d12861da401580f701ae147410e86df04ae08ec03584f508a2198406d403d927e00ac01e894b00fe065c10e8714807b01a427c803d1282042429e827f129101a601e89491282253434a80b5096500f60cb894d128a1db428e804f00d200f41c7406980560d8a027c0f1128a168c01d85de807b25342ab855300561474016894701e2251402b857f099e0fa44a4815b0a7a1db40cb8225041600f4475899f026e0f3c139848509ca145a01ec02b0a3a)))) (q (q (ReplayFast.packedGroup 6 0x2dc1c68079088e317c263818d043616cc0d8813306ba06fc65f85f5005a174440e836703e5008e4a2833f0c2a0c3c30b89e7004a121c23e81170daa168c43e857f00e602c437c87b10b6e09cc1e24011802e01e45ad894d0022003c0aa8943043a24fc015833f10de02ac22380b718be32b45a487ab129a05545d581ed17ae0c5c4a2800f18ee250c670833f10de05ec30a8617159211ec0da85d7028a131c56e87f1071a2d2403a8022805701e44a6894501ee087428e802501ae070403581b9126e188c06181590066096432a823680470c2c0a8872d02cd005e011894d002e0ecc00880f7043a147411383e909121c8423084d70072050c01581888047253400788a7099e014200bc94d127e0c9c00b83cf0759005e4a28623030d00464a680f7043a089c1f48947061e074c1de8795007e12b44a0814301fa01e44a484d3051e06140c185e900ca0ba4175400f929a03dc10e822707d20a9401e80ab00fe00f40dd894d128a02ac15281551286147401289fb0f6625243f9801112821d9c2d1800f0ea61d2437e86fb0dde025c00b8943128a25043b387f3004a0fa401686b70c3607e40ef810b0402213c3e588530356173c0c884591246119c4ad82f504c9005e29d8327079e12642a783ad00a2022c163815f10a209640f084c4801f25340aa8943128a00f40dd87b30fe614740088941126a252406b800f195a0c643e68098801f25345eb8b490f562e5c149851d00222d6c4c183df036a05140f18155058631dc012826b00ae00f44a68945127e18540aa8bd70a3a00444a181bb0f661fcc4a0893515920b0c63b8b490f562e5c1498b5b13060f7c0da814504d627ec1528bab01ee0874049851d007a00444a089fb0f6625340aa8943128a06ec3f98d2d0c2a31dc5eb8935058602ac00b821d01ee2524020804f18be1cb4023800f093e32b45a487ab172e0a4c5ad898307be06d40a2826b01ae0a945d58227004a0fa401181470afa0c9c0158051011e12d40af83b3042a01540224047929a05545eb851d007a00444a1894503761ecc3f98941126a0b0c63b80ab002e127c6568b490f562e5c1498b5b13060f7c0da814504d6087407b8949008219dc0f180d713f60a945d5802507d224fc3d38615048a0ccc11b8d2d04c21954121814718be15f4396840d008e0112049cbc1038e01e404981f1115a2b740d440939a5a2534012804502be014203fc947061e074c1de87950bba00fc25689410bd2050c07e814100f215ec09c8183115224dc1c5812505d62524032c4ad007e03ca02bc42910be086a02ac8ad03e101464a48273079e06bc02184d6804734b401283e90046118c49d804502be0efa027c0f7043a25341de84ad0286015406c850e808f24ec1808492808b338401283e9082a0b9c1ae8345036214ec0998d1f084612144ba4041928a02ac03b860f127d005e06b894d02aa250c4a2803d03761ecc3f9894901560a9407b821d0a3a089c1f48041007e00cc0088941126a005c03c81c1037208441048333046e0c24060865504de0ecc12c84c90b5e007417e83cf05c5005e4a681550a3a00f40198011128625140dd87b30fe6250401c80d701560fa402384a5027a01144a4894d002e0cc432a8247041a08ec1038279011e0ecc4c04045846e25740224047806600e422084d707d2252402380a30a761162023c51d129a0fa411d824712ba14ec07a401d93020072008c94907d20042022c24505ba03d4444810b0a8e077c0ff403d854a25340aa89430a3a25141f480450f661ed44a487f3007a00444a0404581ee087428e8947061e080c1de85dd007e12b40cc814300d604e4454403d81ba2512016c0931285007617581028023007425c80d7099a02d410e803d129a1a5438489bd021e09bc00882610856108c089802c807b04dc4a6402d897203dc1d2825709de0f2a00ec94d025e007407f84651292133434a80df021d00764a6812f02e6251400e818f030212e40aa894301ae02d41f48949099a1a54384810f04de098449f823b005a17d430780510085007609484b9025e0fa43ca804502e615b4696894d02aa2eac4a1822701f6317c5cb8b490f560a4c19b8bd7062e251420a8d1f02f20fbc0a48543028a131c670804700ae32b400e816302c2059410a8877031a071449d872d18ed00760978181008e00f4023818f0302253409782270972035c1f4851d128a087407b801d02260aec01c84a5025a013c25c821d007205544a1822707d21474303819901ea1c5404a82eb015a0e8c4a480650f920042027c07f05d6040c027846102e900f601e823a80ff0ecc43580bc80af087407b807f06c60ee402b81990c0d011e25c812f01ae0fa428e853b008d04a60c0894d025e089c25c80d707d2147417c87ed013604a410382eb008d063e0978327129906060978173129a05541f489450a7612e410e80f70a3a01e40e380190042084c0358199128624fc3b486b7021609fc4a441758aae089c14a4173897204bc28e894d043a03dc29d8327032605cc03c81b9038e0244031837106de0e741c88271018a00cc087417389722534097853b01ae0c9c0c3819907d21474023803d0056064c0aa8943044e251410e872b0476013c0968113007213943038385127e0e543b487e50ef104be4a2812f07aa250c0ba412f825e250c0b941758446) (ReplayFast.packedGroup 6 0x4425c894102aa250c4a2893f0ed205fc4a48343001d00460bf89451292000428e8011099a0c9c024816900a20a744ae401181ae250400a851d02aa250c4a2893f0ed205fc4a383e91a5a2524000832704e60f3c29d81690032066c00889310d2e1a343848615002604c442e88a708220794444401582fe25144a48001002a0a94010894502fe0054152800100a2252400a894702fe251400e87b50f661fcc3038097054a0c9c1e783ad07860c5401287931172133c419896b03ae078444a84c4804325042668050803f116c35c801e803b05544a140158042008c4a08949099a007400a81af02fe25144a08049129213341e78273064e000400f829d12ba061a011c3e9026d0056266853b04e602bc07f84f7002900860bf8945128e14ec4a483cf04e60c9c000827b12de133c24286b9003e0a74151895d030d007e08e82e2803b251c4a2817f0a76048400e83e909722504403810b127e039c47c401d82fe12e44a081210afe221447c893e803316040c3400b804a0f540038109022e1382000c94d0016000403c821d01ee00cc02a8948800324fc00084b91282252411a800e8003002c0128199003212e418789490d9a1b4c4a0894d12860c9c02a837f02d201c42c6852f020e24fc1e7808711f2153c408870900021e2c40e83f30acd006603c88fa8017252400e81990016253400c80e90106007c11189410f4e24fa00fc00b1286252400e8199129a006449f81170415006603c802509c2151c0038943006214bc474859d0041002e4a6800b008a24fa005c949001612e44a0801d0332009424c880f0ffe0e6407487a7127d002e25c8b5b01da12bc5eb82050016054c012847d003a066463b894900321fc412785470a8a1c7c34e86db12862eac0a7828d101e02c404181eb19c2196c3038123019605142218ac915be06dc3198c5f06e900764a48025003a007c2a384e101d2020c4a683cf005212e44a087a7127d007e00e894904e625341e7801f000e008c03c821d026a15cc18283e0803f252400f808301d200744a1822312821e9c49f402980f2087407b81350a5e0c142cf880f0141008e00380250da22004010c80f0931007e00e802509c2001c4a1889708fa1ffc2ce880f09d5007624383d5112e250a00cc02500460c3c03c821d129a007449f80191291007604f87fd005e250c34e81fd129200740cc8572803b027c01640198046251c4a68327007e08741de80790042007c01b8805015600e401480390046251c187894d064e0ef440280a9007a029c0558037051e0f3c10e8079004200640cc853b00aa1ad40ad806900660734075852f06461afc12c8001003a1fcc0d9858b059a20fc020401d9286021c39487e7003a1814312883f10861662014c417128200a43b485c91256162c0688625017100e64a68327079e04aa01bc023128e253414783cf064e0c3c01b8023128e0c3c4a68695007a087401f80290ed2251c14783cf064e0ef403c8021003e2014055812b099a0a242fa804b0e82162c41f883b01a207d4268805b017100de4a0876d12de09cc0958039099e21741718999051e0f3c193803f043a0ef403c8021003e20141d780ab0b1200dc2c586250d0a02e201ec01f0032267429083530492021401e4033838e26640e84023929a22e4012803300462522019c09f0ffa12ec34e816f0f662524069802d84e60f3c03d859d00cd008e0118885127e220c350853b117200b40198327079e04ac49f85f10482008c442888302ee06640cd81970f4e1c244a189410ed2100c39f88470e8212c2019c327030d00b64bb84cf077e00b40cc841f01e900b63d3865b00522502011c02300c201f40238948804722e4193893f009e250436787db12920a941dd8273079e04ac17185570aa601540198327009e25044a483cf0256048445c84bb127e00943c9808700be250c3b087f31062023404486070046210441e802d009a255a019c04700da087402b8949024222e425d8761106200cc2b989990059015e0aa894280ab018c0488046809f013c0318091008e2522027c4b9043a01e42b9899901ee071a023c3270a7609cc1e78376805f009404f87fd005d0116012866f0972121c3ff85fb12820f64463402d82da05f4200802d01f2195a020c03f043a01e4010801f01a207d43eb8621098900f6199806f046d00764a3830f032e197c07585e70a7a087c10e8079007e007c34380bb01721c6c35a80c701920cc4081801d0aae1ebc25380e1056e04fc09387ba8073251c0ab830f043a01e44a3803f03a603dc01881350372250c0cc80c50fae1da43f78757045900de2ab821f064e1dfc01b821f0aae13a40e54033832e0b7c2b9403181ee08740a681348057009406986688053250c0cb854108d9005e4a68955137a110a008c227128a0fa400780d70a3a03dc10e819b126e188c3848017002200640108079037201dc390842d038e02fc019845f04120ecc199801c8047267410e802501ee035c37b8937128a188c4a680310e121f343fd895c801f0cfc4a2894d0156183c011800f0a3a0fa465683b906321a8c4ae853b01e9003e4a6851d07d214ec07a819d03361c24187894507d2253428e833f0c2a185c0aa89430d9a05c4377853b01ea00a400784571a3e2f5c5a487ab04ce0f9423d81b5028a1054696860f0156338410e8025002e)) (q (ReplayFast.packedGroup 5 0x12245eb8057078e0ad415c89330826004a00ac4ab000d004e0a2813b0099000e4a68007057e002405282730a8a0f3c00c8007129a31dc41b806916b6005c5a487ab1266006c0018009197e02944a08001127e1a8400a805f00b6010468f88f9172e007426c8cad0026133c6708b5b095e25043b6802517ae015420b813b005e01842d58480803315fc267833d0086041c3624017800e253415f80a500d2250449f876d117e00cc00b805f00b2017200bc007129a0afc05288bf04e60f3c21a87db0085004e003894d04e615141e7887b0e12007a007c0070a8a250401e84548013001c4a68ce1014a24fc0228b97004a005c00c83f9175a01a45ad80230c1e2b241fb86c905aa0ae401d806700a213641f687090d4215b40008add001218bc42e8c7715e215fc2968c61013a224400780528013001c4a680a5127e011400c86a1004a005c011803b11d200c40408037109a211c424804b0042018c30a84d90d4a08fc00e806912820024000876d04e6151400981a5085e070c11584d30afe00e446686990b6e00b432981f70b8a08f2011c93f00d2250420b894d000e029426c80190d4a08fc1f683eb0d7e009400b83f9000215140cc802f0046001c4a680a5127e13641f687090d4201a44a0876d004a15fc01c885d108a0392011c94709a60ef440281fb02020d840f74019929a001c052893f008a007426c8069128200043b682730a8a1f8c2698023054a1c24083864f067a0ed402080190625008e4a68007014a24fc0348941000215143f184d3079e09cc00f84cf0afe0104022801d082e00664a0857f0082016c02f8009004a005c3b68019004600bc024888904fa16ac4c888b3117a1f3c3e981e906d210c2034c223000d016600c83f080af015c02a403d890a236a00ec0b3000d002e003854504e60162003c93f12862514005800700d22522003c94b128a250c00e8007007a017c01b403d928a250c00e803d02d6196a01ec94b128600fc4a28057007901a64a6893f054202dc055803c80cf2f5c0a2400b801e002a022c00f008900ae007802a80cb003c0e44063801e0352030c00f0231017e007808280b7003c0744057801e077202ac00f01c5001e007800680a3003c334404f801e0bb2026c00f0315002600780088077003c01d404b801e1672024c00f02b9011e00787fe8083003c08b403f801e044201ec00f021100e60078104806f003c2704033801e03c2017c00f01a500b600780ee8053003c4634023801e036a010c00f019d007600783d48033003c0664017801e19ba00ac09f001f003c4a6401180960f6a007c0110152068c00740119292003c1478016801f) (q (ReplayFast.packedGroup 3 0x1db400080090006135c00a800d0016133c2bf86a100be1f8c22a800f0476042c2d580050b9600a401f84d900ca1c243568011022a009a005c94d000e3384006854504e60294000800309ae005463b8009197e01a401283cf16b6002c086826911fe052c04d823b0d420fac656825f0a0a317c11f82a305c62b7408d849106da0dcc26f81d903ce203c5e08bad0892011c3148b97121a1b242508891009e347c090802a801b001c2a28273014a000400184d7002a25340038ce100d22d6c1878b9705aa251c285828f05de0ef463b800d18c200240528941000224fc1398545023e18d401a878d101e0d9441a87e3097e) (ReplayFast.packedGroup 0 0x25244a28007129a029401282730a8a0f3c0348941127e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040040000000040000000000000000a0008000000420200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040040000000040000000000000000a0008000000420200060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040040000000040000000000000000a0008000000420200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 58, 87, 101, 103, 170, 206, 218, 230, 235, 250] 0x4000840040040000000040000000000000000a0008000000420200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
