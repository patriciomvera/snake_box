import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4c821) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742a81d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x1121b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11b806)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xca18c22825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xee1d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc05792f0)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xda1942682d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xea1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43a859) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466851)) (.fork (leaf 0xda19431845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16625449883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcd593242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa33462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x120890)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61d439833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e88c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1de2fc578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ec35863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1111a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c437851) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121812)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61742d84b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e470881)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x10817b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de3ac578ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc8589310)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122894)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1dc39837) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16629c51883) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xe619431843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2444688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6565234)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbf57723a)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c728e3)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b857)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434865) (leaf 0x133836))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x10716f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635469893)) (.fork (leaf 0xea1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a25449815) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc357f23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x112a23)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x15e2ac5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c437869) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f87d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac668cb)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcbd9031e)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0x124818))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69853)) (.fork (leaf 0xea19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61b43584b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1111a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x1a62cc49883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f85d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d439855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122814)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844f821) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xd619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b432863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0xee19c2b837) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x10616f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc2d7e23c)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0x12781e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5d03a)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121892)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc33837) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x120810)) (leaf 0x17a2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639471863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd0d9a244)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1c629c51883) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619431823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0xde19c2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb6d66234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbfd782ee)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b234464889)) (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d439855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcad8e240)) (leaf 0x1ea2f45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c4b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c8a1cdc39b15590e9e2368aaa874b1d0c3968328874729d45378abc874317d42f4439f94ea20dc548439d8bea178a1cdc3c9162a0f2a1ccc7a10f4a2af21cbcec90a1e3b2a1cacf0f0bfa3c421c9cf1f03523c821b8c7d10f9e05ba1acc87b12790d2e466834a86ab25f44fa43518e9227da1a5c8cb02dd0d265388a7715790d1e2708b1509c508de69982371a6909961328aa684c309845534345906220521a1c8cf02dd0d06555833b16320d4219ec87b13dd0cee1aa8aaa867306a4318426b84d62a9a19bc5e315610cbe18082fb02d90cb604186c115590cae26e84e5013e142c0b8432982f21f2c38b8712864f057c27c432595621f2c190ca5f148d0c761358b0b04c90c6e1fa83f102e10c5e5588a5714de0c5a18cca5f14c60f1218bca4d15610bde4c2898702dd0bd655887cb16b205bc4c28a4e85e711fc2f542f1892218442ef42ed92120bb2177c393072a05b2176c90d02e50bae39689870e250aae1558aac85d31e745a6879685cf047c090817085cb29b452f85e685ab184c2ef42cf8bbe0ade1c7838d02d90ad6552823115f208b2159c38106fa05b2158ca9f088e0abe03e80f2855b1cb45528611155d0aae54f8447010603ca153c385070605b2152c35b06c205c2151cf411ea106ee0dd8d98854306ec6cb429f8376365214ec1bb1b250a6e0dd8d90827b04f46554299827a32a214bc13d194d0a5609e8ca4852704f465141af835e3272142c1af19350a0e0d78c98850306bc64b424f835e32520d8c1b118fd09360d88c7c848f06c463d4245836231e2121c1b118ed08d60eb8c1c8467075c60d422983ae3062112c1d7182d087e0958bfa839b07345f5421d839a2fa20e7c1cf17b907660e78bda836b2f340ec81b5177d08560ec8bba84272a7439842118dae206a0f1c38b02d90786395879a83bf2aac2c282e30699077638187051579076e0bb86bb117a1ad20eacdad1b5e06f61728aaa837736340008d8e836f05dc45d88d3155a01f403b41b39312262c0b7409981322a920d8cc7302f231d20d7cc91192605863978aa502c22aba0d6cc8115e6320a0c8ccad032232ba09ecc9f02fa3282080cc470201002e0058c59188e06b400581b903ae316409e8c0d183a30bc0058c5b186e31020d6cc2115d6308a09ecc4718062b84602400b83b604f40eb8c1f037230440ea8c01039a2fc40d881af036606dc0dd81ad00163d3c7a68b808017002c5c741ad835a2e720ddc1bb174d06de0db8bb4836706cc5e241af835e2f520d8c1bd17c504f60eb81b9025607340e78c33186a308c60e8c0d181e30145fe8beb17ba07740da81b1177a2efc5dc8bad027a2eaa0eecbcd17921b8a0edcc37188907660ec8ba902ea2eaa0ecc1b11759075e609817b182906e609581d517fd04ae0eb81d9037206d40d88bcf17a22f245de8bbf17722eb40958baa83b3073c5ef41d7839a2fb20eac1d5039e06f45f041d5839a2fba0e7cbd700062f620e6cbe502ee2f9a0dec1af03722f4a0d7c1b3035e2f0a0d9c1b703662eca0dbc1bb036e2e920ddc1bb037a3d347a58b7e837b002c5c641bb835a2e6a0dcc1af036a2f020d7c1b3035e2ec20d9c1b703662e8a0dbc1b703723d2c7a48b7c8373002c5c541b7835a2e620dac1af03622eba0d7c1b3035e2e820d9c1b3036a3d247a38b7a836b002c5c441b3835a2e5a0d8c1af173e06c40d98f451e862dda0d9c00b170906c60d68b92835f06bc0d88f471e8a2de20d8c00b170d06be5ca81ad95362e42005ca97170500260048b3f001506ae0048b3d001506a60048b3b001506960048b390015065e0048b2f0015001e0048b0f001500160028acd000d05f60028acb000d05ee0028ac9000d000e0028ac7000d00060008ac5000505e60008ac3000505de0008ac1000505d60008abf000505ce54e8a99157105c654d8a97156d05be54c8a9d156905b654b8a9b156505ae546800a82d32a0400541679456002a0b2c9650015058e437800682af1ce400341558e6e001a0a2c735000d05063878002827f1a7c003413d8d0e000a095c685000504a600386830009046e003868100090466003867f0009045e003867b0009045600386790009044e00186770001044600186750001043e00186730001043600186710001042e001866f00010416001866d000103fe004866b001503be32e800881db16a400440eb8b4e0022074c5a10011039e17b800481cb0bd400240e185e6001206ec2ef00090336176800481930ba400240c785ce0012056c2b7000102ae15a800081530abc00040a7854e0022052c17d0009028e0bd8004814305e4002409f82ee001204ec1750009026e0b98004811705c4002408582de001203fc16d000901d60b5800480e705040004071827e0002037c13d000101b6056800480d702ac002406981520012033c0a700090196052800480c7028c00240618142001202fc09f0009017604e800480b7026c002405980da001202bc06b00090156034800480a70194002404580c60012020c061000900ae02f800480530174002402780b60012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfc54f45dd92f61c6c3e5859e83bb000c3da81dd0d2a1a92167cab10c1e0b3a2edcab10c260b3a294ce531caa11dc2944515954e063c2374513954e20c428a44fd94ba298c52f84fd09c91276557860f0a25050e000849c816305e42418149028502460bb80b1012201da278ca5d09e10e7655883770bea0e7458585e88bb30e745584503819e08041448651034209b2205ca21155e289c20585028baf05dc04a8076884f143421342b980020b0424082b88bab05dc03e837900ed00260048a90878300241e0439f80120e7a1c8cab107220b522e9cab114ba25e452342eb82f20baa178c2f1156117463d681f518be3174380853702622a7a0edc6db0f8a076a133c93b1692250a131caa704c62bfc13340cd819a039427045cf956217a458585e2874b261c1d240af82f602ba2e6c5e71561172e2ef8ab08b8f17a455844f989f22aba2e2c7ed15450f161e28aac8b87000442245c18356196a07bc0f7153d16fe40b8aa68b73204c55345b791c62ab22d8c8df155916b600082b88b57238455645a982f2050a1e1c3c315590f1e1e38aac87930f2455643cd879a2ab21e5c3cb1559169e0be87408b4b05dc03b40f181e22a7a07dc0fb153d03ce0798a9e81eb03d454f40f981f22a7a2d1c17500590be600282f889f713ec55745a18a062aba280c501155d13fe27f8aae834b06942d6459f82f21c4a115c22b154908b61168aa48553001c154422f845e2a921a7c34f155516760d58a8886af0d5c555434d869a2aaa2cdca4d156116660048a908b2f2914558459590322a9a2c5ca4f156116265258ab08b07291c558457f8bc22ac22bcc267154d09a61348aa6863b0c74553457382ee1ad22a1c815154d091e4088aa6839f002433040b9848e02e46338c6918be317461b8a9f024e311c6268c3b039e08a661086d9184502e61148c470a862a7c61b8c3b039e308405c8c228acf0c3c18a816c8ac72abc30d8aaf02be06e22b0c93916c224fa2acccdf0f4e33822abc48b02d91546510854f93e62d8c4f544e789ce2f2a114c22918a10e561ca8f148a970e5478945438452314a25ec4bd17ed12ce2598c068a7f3bbc778853f0b222aba2a0c58d0afa2aea29fceef14463bc21b1ce0106c6380a29dce53121e395229cc885062224ea29bc7b503fa05cc29ac00502e114be6b9828d1ae114b66a18d1f1a4d14a648c8abc8a3b20c4408451780020dd424e45158dae2042289c2e30a0514460af850089fb0b3455644f7819e193c13644f594b2295c55e44f38d761af45568a9f086a03ca278ca5f14c62ab416684dc89df2a7c07d8ad101ed13ae2c581850aa513a63a6875502dd0a3641a8aa7051a2a92237caa704e2098a1a9c20f041a05b2119c3531555087e3b3876902dd075e27e8aae8373163c23741b182ea1a2a0d7c7610eb205ba039c073015605b20d6c8bd117205ba09ec3f307de2aea095ce0106de380a080c93d16ca24e2005c1ad09d204f40d781cd191e06c4119821f001604ac0dc81d718de31746388c21186e04046108c5d17e6034c54f410197f6303c0808c2318be30143704101983a302c60d8c311882040462a421f843e30ac61b8c3e846730dc1198c4118ae002c63844e9832232e20d6cccb199213a40d68cba89d307346458285053209360c88cb6839b0934274822918ae07341198c4289d331b41148c51188e31ac62f8aef18b908a60e68c37187d073e0da8c26839b06d410f8c2c836b08a427484eb039a073c27381b489d712f45fc44e989663022273cbc90d322f1a26ccd7f000e360226acdbb000a36f2268cdc9110a372a264ce83074e3a12263cee514163b9a1cac3951e2217dc7874395872a2ac2262cf3103563cca11acf3900123cea119c21f186208d425981b91819087e11984c5097a087a262c4b3181512f65f98aa317ea0cb454f4191995a0644553876b195d089e1138aa489772a8c52e87210fcd12ce60180991809127e0bd8170893b0b7418782b882af3b2428e8eca828b2a8c0ab81450fd1121646d8aac83ff07fc55d41558f2605543cb447b811e05c223ccd331a6a1fec55144779ca639541dd891f1559084e3c9879702c2055410941e3870e078a118c231154911d64f68b5513e911ce2f28ab088e32ac453c897d148903261f080c907cd0ab60b082ad0e5a2abc237c2e309f111b60c785650385119e4b9897502dd118e4128a9f007a03d2230c15d044d1176285850d02e1116e05d80bf02d9115e24f849d02d9115655583a706ad114e45388af02e511465568857129622ec52d844991ba2ab221fc5f5090e17aa21bcec913963b2a176c2ed07c610be48e892102e5109e0a58346884b14340a584e0882714340a584e2851f2a9c147840f83020c72205c2e31555100e2818af709f90e761bb839c87f70b6c20083e287ef234436d8938848334cc1208d34868723441a1402f805e2a7a1efc87702dd0f6e46783da87bb3c5c3108f1887b721dc49d43959e1e3c441ca8a6115590f663cd8b430f310f5e43c898913d90f564c0897f02dd0f064b083c087a7339467d43d191ca2ab21d0c47f0741098e1318aa6878320e454843bf9df2069477d43bd960e098a1ddce5307ee39521dccec91d9627544eb8172876f1d244f843b19c4a38ea0cbce8f032e3a421d5cf1b07550eb624385e087270e4c79243ab8726)) (q (ReplayFast.packedGroup 6 0xa8c01f81d88e7b37846fa473b83021cca39ccaad01020fd41cd473799be07bc67047359ca6101c72a473382e21a0c398c03703911cbe30d82e307c22cb41f6472994be2a8a280caaf03ae2c6428047279d563af2392ccdf0f6a3382391c61d0c1e162238ec1bd07d51c664c48718885f394c2178e548e3728244f647199096170a38ac313061a05b2389c201040605b2388ccdf0f5a3382126caaf1d720e5c32c8ec11da20932387cd9b05a23672386ce77089a39e2382cd9b10b23672374c5090dd11c0e69987f71a6909be13a826f15751bf617380f48df30cb4079413198be3174098813702e11bde2cf816e8de3392c72f407980f21692376ce5f1cdd1bae0cd82608d3f013c34f429989d227b2126c65f09920e4c303824d07560a62147c28f154d166651285988dd3141c55d428f84e20a3a373c313061a0d4a372ca090e9228844f745bf9a22349a279c5bf09e504fe44f813f114913ae2af84ea8d8f1b1c2b9457b8af6154a371c76508dd09fe553826f04fe0c72370caa704de09f42bc46df800607f43df45fd94da17f455646cd8b96184c55240c1817a03040b6422b84562bd411646cb82de1ae40d846c9931206cc10f81b08d5b081435646c593f627d2360c8210e8a206a353c5f50d4d07260e18af103911af655682cb07e20f3209cc13b02722aea35cc75b0eae05ba0c5c18b02d91ad634781b08d67120c240816c89372634558849b13062aba358c84d0b851abe410875110351ab6061867c8d57184c31085968d5329742c1408381062a7a118caa5045e2b8c11846a78bfa160a2abc4890aad1a9655686870d0602041cd46a381321b1c1f246a1857e16b234fc0310182060c2d1469d85c216b21d0c3a115611a6e0a581c68d2716e41028aa48d232ac430985cb0d17082c104816c8d130b0c2d6468783ce07ac18d45bf84e209ec2df468582b616a224cc499092e05b20dfc1bf15f60702341c1e703d605c2340c48f0cff17d42f5467d850e09c40c0826c8807100c557419f8066067c2d1467b8d9e15ca226c44d12ae2ab233cc883127119de72f8e610776391c7148e32858b0b0c1628675955a252c2244673955e142430285a08ce32a7c07d8adb01e919be557861b02ba13e2336c08101ed19ae7548ebe8cd33aa475d429f9d3e39ec14f46679cae39a2332ce2f1c91198e7178e428cc3381c70e460d83aa37c22ffcddd1be113666ee8df689a3136426845f79a72353a2f4cd391aa914de29b8d228bcf3434691452f9a1a34a2149c29319f506460c88cd689ab32fc66b429b83223342141ccbf19a10896112852f1c1108960ea84d51be507560ea822505060a6c6d141d583aa377a112c5e5044a17dc6b345e58bc617a46a845e38bc2179c69d45e18a6e179469245378a6e178c68745378526178467e4293849e0a4c673424f8322093c669419184860644660402d801e00340ba804d065e00b203bc177017601f41018076898f1eb40fa8536898b2a9c3ad88310da620420d5c829035625545098a691511085653e8732836b06d46268215098e3192121c1b50486131462743958bfe0e521dfc3bf0c19197e2ff860c8cbb3b1476b465b9d8e3b5232ccec51da9195e7528eb48cab3a9475946539ce612ca322ce511cc919067278e648c7f394473146399c9e398a319ce251c7918c66fe8e128c5f37fc709462d9bfe3852315c29d1bd106ee6ad81ba8c5335740dd46279a62351a312cd051a31188e6838d1a8017002c679461f801633c20dac61f036a30a230fcc25187908d6794823485333c9c11a42859e523cb2126cf271e5902e605c8cda843b02e466c400b8172002c66e41cd843a330a05cc61f049a0a6414280b9039a323230fc21d198d185e10e8cc4846b3cac11a43939e3a0e4a1cacf0d0729183678583948a973c242a546079e0e152a1dfcee3077d17fe77083be89cf3b7c27344c99dba139a25ecedb097912ce74084b2854339fc15041979cfa065c2648e88832f065c74a452f9bde13560ea8dda853b36ac14e42979b520a5a14acda5052913466d0828283ab0a6c26884d51b3e07546d844d589aa36fa268c4d11b9906ee6b781ba850335b414042459ad2091226ccd6504490a6e2fb829b09b2358c2978d7489b313646c145f79a9a17a669b85e79a42179668585e399f217866718293999e093e0c88cbc8487318c10a4191898e0644149824f190a31841214191832232c2263cc4b098b309461c41d997720762151cbb703b108d61518235098a3cda11ac2351e7d0a8e15184c7098a3cd2263c2351e790efe1df8ef7098e3bb21dfc3bf1e01139e2738ef5098e3baa273c3bf1dfd12f625e8ef3098e3ba225ec3bf1df912ce25984c91d1912ce0cb8e9885430a842648e8a8543065c74b429f853e1324743429f832e3a4a14ec29d053e07546dc429f89aa371a14ec4d11ba90a5e14b829d03aa36da14ec4d51b890a5e2688dd2852b0a5414b81d51b690a5e26a8dc2852b13446e8428385060a540ea8db2852b13546e0428389a2373a0ddc1bb050614bc6be428389b2362a140c2a1050214bc6bd428189b23622122c29f048a14bc6bc424589b2361a112c29d044a14bc6bb422589b2361210ec21d052e02e46448282843b064465a4215842a0a541408245190d08560c88cb283b3089425984bd043a076410a84e68bbf) (q (ReplayFast.packedGroup 6 0x8423b9c8b10d7620ca1bec30d06fa1dca004ca2500111e962fe88528e8f1d1c3d247e98fd22ac23bec0b30ef923ae5108aaf15560b8c2c884f88e3321e438c46e38eba1b8a356c64f0d591b363e38ab10f921b32474c7c50d7619ea0cfc30b033d1a2624082e10d11144655786110a2121ae24b886a860b0c1424987d48d63233c358450f8a4e143a2ebc48906ea0b0c0a1426184c22a9a2d5c5ab1559121605f848481a3080c068838b0bad135630b84d48cdb19b454f48e5910622040b748e394f2162a470ca5f0b11237e249849502d923763e3858291b72ac4326857e8ddb1bb475748d99cde0a8246bcab113160c922d1c04f0b45234e24c876c919b15a428384e48b3b29a42ce474f840a1d3a465c48d091e05b2340c67f0d0212340b6446588ca10b2233c46708e9194e3298654886f10dc55748b386d2199c55d48af849e20641e987371999205e72d8197902e39ac0cb4539929614e2115c22b154922b6010801f02622a7a376c8151c961bb415046679c020db470143699c0638041b48aaa86db0db4555429f8cce0a7a454c8bf115122ae08088a986ee2ab2453c37715590f7e43e83de914b2ac42bf8b270b99221e36e86db07a921d63b3898113d517f62fe8aa290e72abc28681590a0121c60c4818d02d903e607c8a9e90df28840d789ea826b1ba4097813508b90386070817090db349c69e4127953e30dc0934241836622042e140099072002211bc241046e2aea435c383057e0bec3b6443f8dae21a2134c3770c2610fa130c26915ce0982103c205040e165a434c8c712be1582433c2dd06ea1a223f1c8bb0fc521960b6845b0b451186552861b08c10a6e14d8aa690c734cc3fb8d34908709c40e141f783ee07ec55d450f8a1e1494557817113aa210a430c8151d5d217e36e86db02dd217655682cb078d216e4a9894b079121661f38b1707c90f1e55683cd15b60f1a42ac2cb02e11c7642f871c90a72ab41668aad088e0f32427c95312752126421817086130c2454f48458aca2112423c003080205c2422c03d0381210e00181729083217c2e146b192f221dc358483f83ee07ec09e483d944220ee43d8350906f1d1414d416382c62a8a41ac055008a07120b1c7c7097504fe452813f02c605ca419c6d10d8d15ee1038aa480c703cc03180f48aab15542bd42d59562081416a478386e6030c22f8782904f337c67081f503fa05c23ebc46b012e0f82092c1c10136070a091c123024a2aea3eac37505c21a823dfc0e702e11c3e41886c08bab02542ea43ad956217d41d6470d8c9a160a29fceb90cb2197c1c98ec11da2132430383ab0f7d090e0c681c0824f06d41218127188d0d1655683c316420f1214dc6d706890a4e0be817283b31f546668a9f03b230dc14d83d30f420a4a126c53f04990e5629f83948ca71c34329429f8fae1c3414f44bd8a7e12f20cbc70d032d185e3ea861689a31c1426841d58faa1c1438781d51bed0a5638282948bc71f5438785e31aa90a5e38282968c571c14315421d8faa08720e6c7d50399064638787d5032102e63ea80b88c1b1c3c3ea87050c1914de3ea870f0a6d17863ea870f0bc1089638787d50e0a089470e48258e1e1f5414d45e58faa1c3c2f2481f8e1e1f542f18d4e90331f543878292849f1f54387824e84871f543878242836b1f5438781b48c4b002c31246238016188a32fc53f0cbd0efe29f83be89cf14fc27344c98a7e132232bc7d70cad19563eb865485431c3415044b38e1a39d425948178fae3a8240ac7d71d450b4642c82d11559204e0ae85a890231b444688938898b2a9c26288310eba05bc3678246901f070402981c6833306540cc816c8a3b1474553480d954e09a4576826a901306840d1816c900f14b46848d108fef1fe43fb8172900b0e9c4af8aab05c60f82400c271031e07023ffc8310eba206a07cc0f9159e03da2d5c5b116b616aa3fec8c1118605ba3fdc31b07350cb65108aae86130cb4551430386060c240b647f5954e062423747ef954e066c3f6c28704d11fae5538289016a15e23f4c9710b151f9e5538271031e09aa3f2c35d06be2aea3f1c94b12751f863e38aa5040e0a1c13547df86c637d46eb8de08fbb0e4c30383ab0f7d0a6650482988fb70e9c1a647d9940227d230fc8211545002e3ea861f00161cdc666400b843a002a3ebce9b09363a723eacc81029a320a29fc53f15551c3e0ec8a9e8e0b1c143878aac8e1b2a7c38647bf9e5e08d23dec0b5031a1df23ddc18f0f7316142a947a58daa1a5c35a47a3953e02fc138803101e51e862ac8cba8f3f161427c479b8f5a1e6a242c18d0ee9010e55686bf12421212017c043005e168a0dcc1b9155d0e86558860f0741164e2c9858713dd1e66220844b15751a6e0f3869a8f1b254c21a8266851f2a9c05a828e8f171ce435e81708f1305bc0d787848f0f0e9c4af83ea8f0b1b5434b81b0824f317c0938c5c8f0710d421640c5818a030c49d478185c6117c1f5477f8da21b540b7477d809a1dd23bdc76d15551dd601885a286a328241a8477385861db616f85ac8ed700d42d14079811201e23b1c5ed0bd51d7e5538271031e09923a9c0a302e10d9e1b381708e9f18442f54087810e01e2375caa7050e1baa3a5c5f906711d0e2fd85c08e83391c72d41b5986e06d239fc0810d050a8e01f80f283b3) (ReplayFast.packedGroup 6 0x2372054c0c3017e02ec12a825f0db202a4558860f0932172c1bb8aad1439124e1d3895f07c502a636c80c301522ab448940d78292034e2b881c0815302a43ae80c31062125406b80d501a602fc05d825104be092412d86d909261acc37d82e106ea1e1c1cd8689110a040237dc45b154620cc0e48149014e0704505856f10f627bc55585910816073c09a44938c362a921e5c37b11760f2a054c75d15560b8c4ff8493018602fc05d825504a2097c12d86d9154a186c05488850ace0c3c230866f00ba1bec4898aad110a14cc3e4835110691bee55882d51426229a054c6d904be09540618493154a186c513825b04be27fc24985531416030c36c80b510f62a9430d8aab05c620c424a8913087e2ab4511866f08b6145c05483e50f3e017404c8517057602a40b88787026e1bea513cab105aa287445344579562183c1bb8456944725f451089f6943b21ec5094a178292070250ac2e107c927fe2c28aaa892b02fc05d86b3092a27fc05f825504a2097c36c8aa3142a0f3c49585ca942b118449582ce814b02940b841cf88d2073a509c94b0fc6099c45485ca93ff186c55244cf899a133c1e2449593fe035406180bf01760954128825f0492096c36c8a1289271254249845a80ff028403f8230942701ac35981c900aa283c1f88aad1226172c16783cf08c1283e0e48171024a01fc2af8a0b0eba23ac43d89ee941b2ac445d88e093ff186c55243dd87ba2a92311c9e71a02188a296cd2d0a5927f6558897d0b3527e635c8831103527c62fa8ab10bfa1a9c5ba858893d308fc552468582921a124f3ccf50af633da403cd1f1a56201a4f1cab10712184c4d2cab1134a172a4f0c05502e12776327858a93b7218476049d99562121c4ebcab10c2617621dbca09076d27563ae8550939f111c4e7418b8326062a4e9c5f709a1274604a837900ed273e01c8330939b198c14f43e987d22b8c1f549cb9a6608ec69a49c98f8e2a9c061818104e21f82436c23f1a1234d4688886c938f0a240c78271016a193413649c5829607124e1cc5f18ba1c2c3848abc8b3325842cc49c1824e26fe61086d918451b4e6898d27125915ee2bd86d3154d26f63098377102926ee4a589b9835a099a491c097124526de3d98df8936b17d424383ad1612171a43fc87910fe05ba4d6c16d135302541f049a5966a11ca4d0c7c30f8a05ba43ecaad12960f423a3c87d0e8d2676510896913e1266e3b3859e848700c412142938802247414949998c362a924caca9f0242255242ac855063626540b8499785c6186c3eb499588ba0be24c9c097131926461228d3d1aa5263e1ba816c931b0f8459083e292ef25dc2cb49878296143426d4985829213724c1c3c500ce0f32058c15d01610916382824489a31c1426842818e0a0a02314c7050c5106ee38281ba8c1b1c1430642258e0a08924b3c5f508fe139241ac96702da052441a497b8e2a219237eca9f024a1bf2224c449155925e655683090893297c224441d883a108c1f0497796b2162a4b7caad02e20c6c16383ca92cf05b40a4896692db186c04783e485270a4c0b849678d6611741a34965861215cc3e68aa292bb1d74418879692b301fc03a81c68e7f0f341e482c70e7d022e55782e3093a022c27c41fd806e07f442149578be61702375caa70c9a1baa4aaca9f006e19c21bdc37b117e2ab24a3c3a70f0e0184070450582be1412030c3eb00c20f8230ec60f0c3a166a4a0c34302f2214a190cab111760c8249bcab1118e165a49ac03d100124ce505899109361372498c9530872111c49d88bb15591fbe3fb8aa28dd72a9c3f78ae70dd524be3818aa2925b34fc68485e68a1f1dfc43443679d923b2c4eb850e82573804701812b06cd24ae3e3870e92532a94144822d010a089a3cfcaaf0f3e1614493c08b0b41249604f84e492470a24113479f8f3e2aba488c8831221246e43d894b04cd08ce555835715ae08ca48bc9fb143627da48ac7cb0f9a05ba415c81d1056206a229ce0108a6380a489c87b0fc50c9e1938aae92231b5447b43278b1e0c9a382cd6104f6357a05cc7050172243c66a40b9817233b2487ccdf19c22c14666490d9c32385c1bd88bf1559143e764850f1d951c06380870702e516ce2fe85b30b35213e21a884e855f2a7c0b680c1055d0c9e5578611064d1f2643d8969144228044fb477d83261df2369c7c915451b3e36786d302dd242e0f681e9157524264fa8b5113d506e655781b90b1e0b8c483cb3109f50d4e1a988cb0b51241665d84d519d233ac39b8ccd0505240e75b89b51d710ef655380c304e2099655383bd04c923fe42581ad0b8523ee0d787928a77396c72e853b1c7e198a47cc37b11762ab247bc8c712be24e2313c6271a3e34aa22bc64d08ae172a40ac8cb0bea173a3f5c37b06e6158232bc94b1176251232ac2050fd5138636786d3036508a662382290369014e27081c70382014c22e44b38966195a14ac4b30ca909161228294843b08746764705817233ba32bc8150cad0a7640a8eb0852f0a5c382829d1bd523ce14b8de68f670a5c6f242a19ce20a823d7c3bb155a10bc3d987af0a5123c62c88a21155d16462c88aaa84f709ec54f40838c3e020c25d46938f921d44410869291a7005446948ed821a0414441886e86a328844be835090a7159c0b6855710cd20ce3e387511042)))) (q (q (ReplayFast.packedGroup 6 0x2484473481995560b5c1ad833a8bc7337c670882702f6178a23dc3eb07ce0b5c23d48139aa609123f9c3a11a26349a3eec3eb00c21efa3dac2dd07c11eb604b89288f3f2ac448a83208ed30b742d6458792d21f6229dc06105490f3e1e784d084ef14942938170833f38d4723853b0b0e396a059c2770385012e02580b3033d1d9e10486848e0b208455146fb929621ec4a246bd8d9e1146418851d16ae150a042c451010a145c351c3631bad1a3e2ff85168d032ac452f88dc8cc321ec4fb463395620dfc4da46259a6627a469a461d92462a9230ac7f31579180e66683d30c05020e27380828c1b27a40b846078e6a05c4302ce5308023952301c3a10f4214ca2f4ce531caa1cd4423842e8bcb05840a945e38f5a1ed40b945e19a6634f22e3c6030ec516a60a488008b23394c1fe8e548b0f0eec714453f8c0e0cca29bc5ed0be22aea093c9bf024d14ce4f389bf115d0f761ee853e83b326fc4f381d88a2f243433041d593ce26fc38281d4899f26fc4f385e288af243431943b1921a0ec20c8c9bf032111464df89e70c19100e4df89e70a6d0f4e4df8824879f26fc4f385e4875726fc4f3881e875326fc4f38818849f26fc12741b5937e06d21d0c9e707a50e4e4f386248017279c0058d051a350dbe1ee839286670f741d542e1921a3882128c9e71a0109364f38cfe8453243471142258d321daa0efcab10b8e2c242bf415390621a5c47d402d806a00b20a8c1490b5102a60a885a8810b279c48689bf1bda0892041c3dd077e1f72029c05310f501fe0038aba80df1a543da895c80a701fc06180bf0176095412f86d902a6014c55884570c1e2ab450e40538eba2aac0a9805312e202a406c830908a22a8c3e380831402021403f80bb04be096c4fb855f0f7220042b3806f11d502a60ef80851556054c03f80530152030c05d825504be092412d86d901e208a42b3875d00fe014c55581530b0a0b8c3e4866f154908a64198aad14021ee4114897111ee161417187db08aa009c126879f0eba288a126c94706f60ddc24a8aa284531fac26741df810a030c36c88f71556054c2c2807f05c6014c124825b01be254c4988267127a0dec45d88d1119e0e9c500878700c22ab410f83f1075208a40b8851708b605e41a181df0a6609341a7869900561ad40e1424d86de0164450868f0385077e1d384550082077a114c7c90f3d054e029825504be01fc555815283eb0c6c55641538eba280423a89ef133a25c42c88ab1114a130424e40858c362a9203fc0bf01761aca029caab018602ec05f80530db2096c124825f04a2095406f89530d6621ec4198267127a2ab41bd896112b6112c22083a107b6234410f807f02161f3c4c58941053227b44f58a0b13f62a8c0e0814d0ffe167c40e816109ea1874475407f8d6621ec4198aad06f60e84468821f12be0e9c171834300fe244c3a38aad10a6157c50b407f8e8e072403f81530d2e16444f7895d010a282c0fe81f500c2251c42a41538392257c1d382e3010a01840e783eb07e220fc50740858c362a9203fc6870f0e181430a890a80a702ec05f86b30186095412f86d902a602ec05f86b304aa096c029814910262a92029c07f0186014c61b80d9017602fc35980a918ba02d41148c4704aa097c124825b0db2116c042824d0faa0cbc555424d955a244a042c9e7137e0b8418486b30c2e02e468086231cce375c489843f155a38ac0408375154634242d68d150c4e24ac65d8905039222bc67f8d110a5a14bc314862b049a2a8c3e38aad06ea0b8400086830d0e1af42fe85f506661da43b3821f0686266404243338a162a8c3e3887b154a186c0af850503ae161c1e7424d849a186c552424d93ce26fc48683dd0eba33340e48cbb077638fc3598ea70d023c0c12683f10a160be41f5833315550936507882700b217847008d3f1ab20a043d9862f076218e43298aab1bda214c6fc8ed91c1e388c71b8e4b1cbe236443081430499054e55888a50c1e17d45568a1c828725f42a840858d4615ca03fc0c3017602fc359825504be096c36c807f010a096c12a80bf01761acc0a488131549021622d82c312262ab203fc2cf114a134c4098aa480a702ec05f86b304aa097c12d805300fe021406186d91225021616788a509a6204c552407f80a602ec05f86b304aa096c55682c308b605244098aa480a7095405f825f0176054c06186d904b6092412880a90df6116c55582e100021acc167807f06f622ec46887390eda050c1e28aad043e2a8c44285fd0bea1f1c1e7892b010a12dc25f8052810b021430d8aa4810b140420185a102c2164441889eb0f261a5c0d9407f85c21acc03f86b3059e244a03fcaad068a0fcc59085fb07de0fd455185fd0d9a1c8c4f880f1006e0c6c22e807f0a02168404282a90a81132e2f48244879f25f44fe89af13d5054e55186fb017602fc359825504a2097c1e786d904b6092412f8255018602ec05f80a90df627fc359883512262ab41a284cb0b52054c453831a93ff1acc3e38913155a0fd438789fe879f2ac430785cb079e11824ffc14900a5229e01b80f0906b1acc55888a50c1e17d450e8aac8df702ec05f86b304aa096c37d86d904be030c05d80bf0d66095443d88328df71bec22d814910262a9206bc03d01ad20ce4898ab10c1e284a37dcaad06ea0e6a24acab114ba) (ReplayFast.packedGroup 6 0x118e102828909ed077e2fa82a703bd10764518b6311390ed62fa88a48743257c37d42ed8e5a177210acd331a6a11e430a41b1874214ba0aacd09075505164a5887b128503be34b879281d303a4077858f155503be47880e901de2a7c0d88ab115461a041da8155164a0dcc1c583870289084e37c85aa828b1d744c5897d1312126c55187c714be1c8c262883104e221c410986bb11d216ac5528099028a0b8c555414587f60f8c203814508ba05c40ac81d6828b000c01b82ed039205143cd421389c21d744c5887f036627bc0ba8697141605b43648149007e07020aac0e902aa163c555415581d205541718aaa82ab03a407781b111e21d7443d89ef076a2aac5518ab10f8e1a0427087ff103a26244c5883113f61d7452f897d09361c8c478845f00c20f8404c88e903661a5c20e895d02aa117436f87c1042a084a212c741054106c607483b501de0e2423f8aa303621b34327875d16ae0a6a03fc59100fe14a20e2c1c7159e07120d8c463076a10941c4887b01d203bc23f860f154623c4418860d0d762d14552862313de153c50289fb131228e4270898b036627e42628697036220741028895112219fc1e885991555188e1c4860f1456144a306c831071221ec23f860f154623c4552860d14be27bc2a78a0513f628e427087ff08a22074102867f0b561664555460d954a0e243078a2b0a2516661c4860f0f02246448f85991579179622f872e8a2f241412644638eba03ba212c3b5084a193c28944258eba03ba170ce0d05c11076478858f0bca14021eeca9f007a118c07a82710b290ed60778a130dad067e55881b30d0104ee24d847f0d01049e0c685da81af09c40c480d681df03a44788aa5153e246c07783bd0eca2a9c0c4818d0a9e126c3b68aaa81df2aac07482e31546183448d8aa50c362ac4553894b083210a4211841d0f0202543ec869d10e2049c65d80e90b1e3334141891b08be15f417188f1154618343ca83971d4e2a9c31e80ef153e073405c862304a2342468a86271a9606ec482824d1a2214b46ab8281052e30dc552861b15623c0c71f8ed912961064211841d0f0201844cb80950e4a311c1d087d9084a375c3d983b512fa21cc0958d1f1bda18bc2f386d31bf2354c70782450452378422b8df51c160b8471c8e4b0c8a19dc14a83dd10c20a840cf8517027617fa1dacab11296106430d84230f020b8c20e80950fb22a7c061852711f6153c2bd81af0162212c1da876c8bef10e4198413b89a20eac2fb813b046d1f6654f80c309361acc2938175076a212c48a476d8c360b8c22f876d061a251a3cac8d7156225c43ec88fb10fd1c9666f8ce1104e07e41fc83ff0a8110962b88439007a0bf4212870b854a0cc229dc2e30a751836074870b154a11fc55582e30c191c2e43d894b04cd1c261d0800510da209a24fc3a1093e338235fcc5f18ba2374098409388d6024a306c60f154e0814327845f12462a7c0618a270fea183235ec851123a21f2306c7150e49032e2728af109bd00b6065802c843307dc0b840e995462abc0748219156225f434042d58936275210ccaa5155e03a410c860d15460e2443d88f110ea0b5234ac6bf124216aa16ac75d13aa126c4be897f05aa1af2192c56f0be210ec13c85c0843303a43068aaf154608644be897f13022ac4192468582fe1a12181c03d0ae210e41818330864b193c3ae86bc843303a44ea8aae81d318345578aa701d2126c4be8ab10712193c16a8aa481d32a7c3068aa311e21c242bd870b0af62a9c13880c3155e23c4327854f11f60c94558876510fe297c4e48355154a09ac4ee8a0b0c4221bc000884b0e3206f44d884231556117c13e828d0c9e2ac452f83e900c20f8404a894b01d21afc40f40e98c9e2ac452f863d01de09c4061894b08320ed40b6814901d2071c40789fd098e21f43ca869504311c2e51387650a9d1c263068a9f154a23c45518aa70a4e09c406182650eca21ec4f545d198be3174384870b07450ed613880310f461be41da84488a4f193c2c18a5f156114960be812a893f32ec2e843b99d923b2c1dc85270a4a127a3b3c0050e01183643d894b04cd08ee6998d3504761832348c17f0ecd01ce558838913c61a44105807294572ac4102864f13491c960c4818d145621c229acd1f1a7a24b43928862847f34cc69a8863047e08ec29a40b383d202ca14ec29d1d8128ae15b87688e4b1c941d04a2984e2034a513caa7018611ba511c031153d04ee62f813b18b9285e48581c89427252c43d893a941f394c72a89ff87fa101455d40d3807a034a4fec373027a0faa4f4c13302691ef618987bc8ba30e8429985d119bd279e0d989bf835e153a4d6cd570501038609282a480b3016407049a999d209324cec9ef16de27aa4ccc1890161251e0f189ac92670a241354093871e024a3b6c2e303c61db44d64931898e3382491c38f1351234e15b88d302d9243670582e091f72ac452f87cd0b0523de01e884291cf1b6448948dd82fa1c02457c05f00da2162453c94b04cd228601f803d113d211e7298e550c0e10141fe81f685f30d6c17c409381260f8213bc2771d9520fe1d08d12906b24cc4f74833903205c2412c3a10bcd152e1b984bd863611ea199c4bd0a960cca149cde31be908664908292842f382c1708e3281d7085c10c83e081d303a407581c6903f)) (q (ReplayFast.packedGroup 6 0x2aac4e8872f155a1ca42d54a53802a0034553871302861b8c54f4513954e00540068713085210ac1718aaf02861b8c54f40ab883610a4210849b015627545558aaf06261acc30d82e300e602541f080770f8e2a8a03bc0950eba1d042898a9f00ee2ab21a6c9d5155d01061ab8041069914ee555853b05c60d5a528c0070fc9293e47889f28b7316e455840839d9a3c0c04144ff955e168457c84fe8e7f2a9c328873e949b00c403144eb890e13aa525c2cb01952926407875293d32a7c01e8a348f7f130c0a584bf078e260c3df4135826a27a4096845c91bb11f4328831111b9291e556843500fa0f123a0c8b10e810c9e1938aae8a87150c5ab824693c7278c4f743c987ea0f22522c56511ed24ae1d3845f0ac101664c180590799066652d892a812301f404841638612058a027c16d0332013c0f242b985be0ae2521cab1071228aa193c2d9064d1c6e3a8871a9483005c00882b70c260f8251fca0108e928f64d485590a2d249e49384f8874b1d1c1d2816e947728844be883a8a332abc28c81708f9f1f3c17544bb89762a8a51cc95b1579151e45d8aad0596151a343c687154528de553875d0a251e1e1f882d70f0d28d654f812505ce19c24d8c08101f11a1e3268aa70f8e1d742894219880a08621a9c68706a51df62b3877c830b06144d84a338abe261225dc7c7104212ea518c07d02d928be39686f69147228c55847d78c261f5a516cb1d069d15be225856e94070cf44f1cb7313d916a62af85a8857f0afc197876881e32a7c0408441025e03c24f0ca9f088e018a4dcc8e51371103e5538271081d27760b6832f0b45271e24d8909144211fc55745a38332168a42dc87b127a2a7c040885a8d232a9c1388690844f058411349c5803e0064046831b07cd1ad60b7877f0d6926d654f826f0ce126c62af869a87db186c1f649a7941628240e3493788be24c61718060925b270430b8cd5135211e2495cab11176160a492c7c50ae5248e50189ec920b3adc4d38eb880ff01fc72948ff9a3e0eaa1b5c36b034910f621e8a9e91d32ac41a185828a570dec1b982668a3b072409289e088e32ac44638470891315ec3e3846e86332ac453c893682cb0c642438ab10eba2a8c3e3851309362a7c0b2848715620c64295854908fa2abc43d835115461f1c190848b0912116c421880104e212c40a584ad0ce2015428e454791f20fc41e3451d8f1a23e427bc31b078d0c662458489153e2a9c22d85490a8a09c41328aa482cb122c2448a9f02ca15242a28aa708b609c41328aa482cb2a7c2438ab108fa2abc2a4852b02ca1b5c468887b1176233c10f835115461f1c27b81c1029a12c425682eb068a05bc03e81750aad059636b8165090e2ac423e8aaf10f60d420b2c487153e15242958319090e2ac42a38a9f08fa2abc2a4852b09362a8c3e385830b2e1a9c52c8a5714ea1a0428e8aa309360dcc3f5887b12760594415451d8eba13dc0e481250f1600ac242851c8633155c551875d00fa2ac424d87c70b060de427b831909620702415c75d122e20ac55e474386361a1c4e2456f8ade1d0a470c5650f7523762af87ba9147184419b451988ba0b642d041238a32147c09144dd924a13723cac3870f2922761ad889c85df0ec431c40b788720bbc05b477d8efa05b244fc8b10c15227616b835690ef2ac43e3832090db2ac43e38a5f0b71141630d82e30a09054e55887c711c1053e0a3814f02a5210645781708c17257c36b856081172abc307808a839f182c0e742f785ee2102428c45f085920d63e388210b2916e62c48b750b0516562dc8b470b29207e69e8280902b126c4f547ed807a10e407a47d98036006400e87328f832ac423f860f066d1eae41a89ea8f53193445d8ab08f37215c44f4795861a1da23afc0b50ebd01fe72a840500fd1e26095817b08a5127e21886e8850b311c24f4235850a08d23b3c87b13dd1d0636b83a08e6315ec3e385ca8c0f181c4238730848b347c12245f785020a5a200c03d0bed086620082188543396c15040b7816e1192077c83101dd1cfe553818f07791c964798df88a4b3974150420b8a4a114a048c20b01211bde35c86f68e4704940b845e18c26248a29ac5350bc11c6662f870118b91c263d487ab15791b7e17e84648da706d414146cd9c1e09421fecaa703021fb210cc40707fa0862364c6b908a11af67268e5e83f3337c0fc8ce08b6f252c43e8b450b6d1a764af86d7127d14d668f8aa50a6a1c2449646959262337a348c871063918ae43582b102d90d4e55684470e7d054e00b801306a50416086810502a518a643b811311fd0906086811104810a5e3148296837706ec14b44578c5218aa1b7c1bb0c550a161b78284845308a422b4689845238e2128c2291c6d087610e8250817302e412842819ab20a02126cceb049918863108aa483bf077c558467f902a2ac233bc8e50f11195634a8aac8c8b1af4556445188a22a9a31ac205138d18be4da8ab08c471b5c49546158caa2a9a306c3f50c360dcc22f808f05c60fb22eec48f0d210c9631a832486fb12041be45ad91821c62268c3750d1100b60c6802c82ab055426845999196077a294cc5f18ba1d9c09842d385a616b227bc27b04e216e2267c18302fe05b21d5c3ab09a109de13b8ec88997089c02f822e898b34f426544799a3e1b4a122c4cf0489) (q (ReplayFast.packedGroup 6 0xa0c61b8284894b129476443c7955a04f41e347ad8f5a2a92417c8e507aa0412415c837154d16c655683d1129e16c23fdc8bf0712099a3f6c021004600742fa87ec87fb08141fe41a19562193410281a1034615242ed47f988fe1d3a3f1c3110f7325f44ea47b784fa0a2c55d449f8876127a28ec0f500c614723d8caad11620f423bccab10c1e11fc1ce414785fe051a390cd2b1a811c0e02087dc8d4320bc41c8abc8c3b21ec51f43e795622a9c54f8aaf017602fc3078aaf156212641ce8aa683b3270430b8ccd19aa28f454f8d3d08f21c0c4e5852903b1017e02f806d07cd16ce66f8ce10f621edc55e433588b20fbc1f4423186e60cd204ec09d12b208c22a5c08f03e914e655286130c3913ce43d858683cb20743fc40a185ba1a82024c04903d6079204ec09d0142071a169c4f315610aee15d82d2885721fc055440d955637b4095863087ef24f45b4893a876b1c843bc43ad9a12091212fc92d1561096e22f854a84ab18842d940538296136a012c025155e014c54f4025804a2a7c05f80bb0aae126c4ea4249939614a2082c75d144227aa012c10508562aac3ae8a9f1546095412f83ad155a0ed43e3810504b600944ad8961081a221436c83f7049220843ff4249861e116c2d480df04910fde4be87c706ee14ac18b895110550eb6082825b110a097c12a86d90fc614e41c88aa484b7097c12a86d904b6095412f83b50286103212dcaad11ce284c1c88aa4804b10340828025110a097c12a86d90ac224f4080837b12a62ab454f80bb04b617ac4428101155a15841d687471281096e1da83f7119e092410f8142849302ec556802504b60954124830f10a6157c44e85a912b2036401b87fa876b0ed455845eb941229221d6cab1115604041d68aac881b2abc0298a9e85e717d417941478aba1ee2082c147155a097c12a8105156217d445243718bfa17d42cd41059556051c556825f04b6095454f80bf0176014c551886702da2abc55686d9154a05440b081790f8e0e7c4be887b081a1a1418b875d0ffe288448b881d104604141b88abc881b17d41bb86130bd50f0e55685f9081a0f0a3cac2c30f29051e0a38a9e94b7079c0e442bd857a0b4a416c7c511c91fe64168210828f030c12f82550db2244c5588a1d0c262a92054c147015118966708cdf1a6634d431287f9098d295655685f50f150f2655680810791294e0b88683006e210a1a9c353038525ae168879490c72ab42fe82cd0689000e00189d286330c6455744198832254c133476b954e1d4431440038c4a000a38bc77f07be24f2185c8cb02da0adc160c2c10ed10bce30782f281a7053438b80d2846700840118aab05fe0a9416c85850465064e0c9830b0ed510ce558896b0929000e4318aa50006272c0b840cf856610cc0674a4990f62922525c0bf00660bda524c75113c5287e52484e9143e220c4f14a4992fe22044fa4a1f89d20f544f94705954e15ec3828594839f190c0e749c59102220c3cf49b18e9225f451089f28b8327b440881b284eb09d42e04947954e06341de492d92e224b24a1c8b1028908361068150925b29742cd48e38f460a9a3e7c4270f9d22760b6855702a120d60f3814b039517562ea816c8f37252c3cd481b956217d423f88a28b6316c418480f28b2f2abc308847f10e51196553887108dd033e067846489e729e42798b590b2d1fde2ea8852832f065c1dd8e5a8fdb11fc3e745c59272250c36c89530b891f3e0b8845d14951ca606c80df07891c6630d89468b8b2a7c17389b102e10ce655180050a3e136c19c814d0fee1712365c61308f51b0e0a581e703891ade55887fd0d0115ce35b86c30ae51b1e55782e30cdd106e171841a83eb007c00c88f9117607d442c46c5806a049235ac11b02321c6230fc16f0d2e1b2a10ec21d19be02e40e68cbb160633822d1c3df0d6902de17e80b687530ea449642f78022168a088c11105ed0e8645883a0865b121c24d847f065a0eda0b1c61f02c51a7e46388f91176271455645058b1e141233bc89d155518a641a8aa68b6f1fb454f414f801e053a2cdcab10b362dac2c145438a862a9a048c38501210ae617d82b88adf1d5c3e74079871e083c05d807884f309e42b7431386261a7a2cac595154d144e08686288483233c12044f391c62ac2210c023003e209a20dc61b07c50e7e4b08a1f073d105e50c86c486e3256c1a188e9128a252427a434d8d06071219ac31b07d1091e2db8aac80ef138c52481c680e701cc1888aaa80e710a4215807300ee2a9c555830d06261c5438987f5153d082618683130e260c3438a887101610576504874913dd02ae4b88a3e80ef01cc2148421015601dc55886130b96082438a8aaa80ef02ac3ae80730836105c210842b110a050c557861b15560c3443982e30e2a091c0bc815d11e20cd428087670a9e282c504898910be052441880771062217c3ae88c70e82257c54f8aad128a1ce442a8895006e1e1433b83710d8e13cc55140778fba01dc3e38aa2848f1c54188875d0626091c24d86b30699091e0a1866e80ef206c123827b10e2203a039caab0a26108400a8429001a01cc3ae8143155e186c04a841b05c60f8403b87c71545144e3948a530a262aaa529c015001a10a40394729802a003420d8429084210ac0398aa701a20c2404a8a53155e186c1f088c7153e) (ReplayFast.packedGroup 6 0x252c43d88bb018a00f4138809f112611d446e873f092e2aba003c87b019a03c42a68545050a2ab400388f913a22aac050810702f2012c1428aad000e274447c85450a9a033462381b50c2e02e4050845b013600d46a58ccd19aa28f44548d170376201c4d64107868605d43a380d702d903c623a8893112e00f41388aab020e08cc06b8271007a21ec23a88970aee111c16680f110f611d444d87d10466035c4fd8897140a15dc214816300020df41208aaf0eb2050a120c34304ce108c327863d0c921e7c48a877f02de2ab42c1894502ee0b3452b87a512c2256c1818abd07e6294455541638186111c06b8271007a0b34200835b0a3a063415740f184ce23e445d88cf11a221bc4e88739155e0cbc26880f10661041e5568a5f117619d420c80c50df103c643880e0813f1be42244007850a2ab42a2854d0a6214f4326863b0c8e194443d80cd04ce226444b89490fa2001c43d865104ce223c2a2853d000209040de809f08b6035c1a8866e813f012c1428aad088e1514298864d1602033462381b50136352c01e827100c6041c2c184f10296058c5554007922a160c2fe8a5d09fa13c40a6809f05461d6433082eb122e28945558aaf09ea0cac2848507000e00f413880f115750a8e55682cd088e1dfc5558561074e218c33b8081148205c2142c6510f52246a0ccc627060d041e30b80b90fc224bc66681bb19aa26b451e810682c719341908aad088e0bfc2b2803d054a0b34198409b8c9a2c043e386231062092c43b8a45108a2ab401e809b088e2aac090875b0eae0d0c2c1886301020b34524412185fe15941ee811f80c60154163870a81e706ec08389ac819f09c44ac40cd955625f424d804b188e06d430b80b90016158c6668d0919aa345451e8627100e0a5c4d682811a9611e43118cbb0509012e06786231a962a94025897d019e2aac4e086170172126c06689c10c2e158c4ab40cd91520aac4e086170172345c403404b819e012c0668233016a09c40c78265154903360678233154a063c14480cf0f8e012c11980cd016a12ec184827104da08140cc8495155a23e42238a110e8a208401e82a301fa0ed42ae811f02421e9c4b7814b0395012e0678233019a297405a831f11762ab4223804b0496058c01e80f280972a9406782331a12012c0668a5d063e025c45d8aad13a20a2446788d1074a2abc182846102d90c7e32680b50e1a12542bd8aa505121f9a155c9ad0375033606780cd0466188c55282890ebd033606780b5055608cc066857b154a0a243f340cd819e342415582331602012c3268321155a03344e88aa4819b2aac2ab885308d6175c17f82cd088e157401e82710e46052419886a704aa0d1c06681cb06c21a7c3a9404b9a96012c66689c1043a185c44e8d1512ae0c1e2b981ba84671d2411942ab819e188a119ca09032721ec4f640cf819e270428b40cf819e352c65d81cd017222a468b81bb100e26b2083cd17100d033e55282ab046609c405a85b7020e042421c803d03261d740a18aaf15561ef417e8341063e0d6c51a825d0312033a119caad055610e43e38271007a02d4183818f0aca18d437e8a6304662aba183caab05fa1ef413880b50b6e041c0848439007a1d740a18aaf06820c7c1ad86fd04ba06240f186de8327064c3288503060e0acc21642ab84e200f405a82ab12a6252c44c8b61112e03cc07a8aad0212041c2e088191555170636b84750eba1f444c581b30b820d0c3778964855710fc36b8271007a02d41ed8aab08d6244c36b867b0d760aaa489c6b912262ab4338810710f614ac4cb8aaf028620660c7856505fe20644f449c5836a185a0dcc15f037124be00586271a123452454c00b1a2e189a41ac57110690dd61ba80a0913b002c3138d091a29211e1be80c08ee725f44764595908e07c40f98a0e889b09ec138859481ef2a7c22680f68e4728cc3be4687955a0fc442e418b831622721c8c8bb072117fe48a877289ef27944e2411182260d2c08843ab955a0ddc27b42c7858e1594391424993a60eac497824884d31a1c134436595560d941ab4461840211821f2c8a911f22ac2170c2e11bda17fa01ac16d006a2772044c08907c9299e012885094cb00f41584a63956221dc5ba8a0c83af2abc0ac850d03ad02c638980b102d9298632887829493157417f8935007a052c385432b859a157423e84dd0656290615289ce943328644fd89f68fdf04a43f749199ca6246472a4a3f956222d40a949cb9bda2aac31686310d461eca3ebc71500811bd64eb8aac8de71bcc37a8792823b02d45528289040a1f5c04b861308d60b5c494892d02e2011e09080470239253e22d82f782da159c01882f68fa31d84441878481bb0fc406e80e915590dee1bd88bb129e0fa233dc8d10fa219ec377893e92b3063c1324957999a156441b4573900e26b2015c8d10ae5009e013802b0385180e30185e6929f0fc455648a58c262292496caa5011e017c11648a586ee12f2056c2dd015a0fa224bc75d144227da167c01700222ac424b82ce8fbb1f742d046618eb219822bac75d0f91142e55782d90a1613fa139c2730c6e15d44ab462d8c5a37b46fc48678296269a3dac16d056e1ed241cc46b012e0b74520428393820a0a261c4b909860712046c11f011a047229ac5351025031e06380dd07d520de66a89a8850b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae42ef878481cb00b4025864d156210fc00786d704ae009416b82cb07e22a8c31180e511a2233c35c8a9f13a21fdc2d48941007e21ec3c240e595621f1c2eb807b13e224ac21983e906f205b42ab8a32801f2a8c54f804b0c9a09345588025062a068c007800d0dae175c1258b010c46157c3be82f70eea00c4092831b01ca2a7c12680810f461b5c43d884e81cb05c4072887b109d039616582d7000a01ec016804b0c9a2ac43e38a6313e21b5c2b0896112b610fc34c892b0abe20c42dc8a5714b210cc125863b0c8e00941a283090a7a0d941ab80e50196126c355898d01321bfc33881390e021c1c19c872b0e12200c3ce424d80f6012c3268ab1153e05d41a186230ade288c0a6855f1001012e016807b154609341028ab10dae25f4025424d8dae0934556802d04da126c1c88a1284db2a8c016824d155a21dc36b8613155a121c50e424d8dae2a8c4ec802d034201ec4be804a847b0534121404b90f60e7c3e3875d0ffe286440e882300950486262873c805b00b40908a9e805b022411e8aad117601ec4be8aa3005a0814340402d80f608f4556808911762a8c4be802d07121a02016ca9f04e2063c328823d004a09b40448311155a22ec03d8a6710da10c421d84870b8e00b211ec73f153d08e60478609047a08b20dbc2390a421d2a044cab10c26290a03dcaaf05c616140db847d065601ec22e8089049a117c0204089836e0c1c55782e308fa0cac2c2861b1562193410285cd096e0222126ca9f049a2ab445d891a8347068c017424d836e0c1c55782e308fa0cac03d845d0b0a1b1c2eb89d108b620240178852836f2abc2c2847d0d8e0c1c2b381b701762a7a0dbcaaf05c6161423e86c7060e0c3c1888567012a0c54389824d153e27440db891b15590c1e55386d70eba114455141a1840a044203dc30700f62374557407b955e186c171847d0656161436381a100f622ec48d41a195620c1c0d0864d040a176c2e68315096e0f72183caa70eba20c436b85431545022655881a107b901ee5578aad0c1a11f430d82e303ae006418d85d7011e1614363849300f605b42b38089018a157c43d89390dae2a9c404855310f6106454f80810f45022623e85d90ef215ec51b407b811e124c556800d00f60de4044839b12a60c1c49f869d0db22a9c10185a4860f231c55883070bb10f7632684870aa50f6e555835d08b20d5a126caaf15621244326866f0bb5083610689a9049a243c14143b5954e1d7422842a39a120a8c68f8824875b1cdc4d443a986960b4a00ec45f003a0b5c11843a5941226c21c9c95b129225121bdc1eb03ce096a1a8caad06e61e2a195caaf0b0a13fa18fc68307f20ffc485405180a21e4a049c60f05c6024a077c75b01dd0c2e1428806860f1a2c552430589c62c4c26f41b983722aba0dac1b51352093448786d28607271466a824d12ae32ec36942f3848220fc2ac8cba83330e4c0cc42ab84e60a143138807055506464e2819084a3384412842eb9c221a22114ce1104510b1e479862c858323cc6fd42bf8f6618b215cc7b31bf50a0669f8280854734fc409421d843a345214dc21d1a2d002e10e800a817302e468a42858172345a139c0b9001509a6299852e848b14cc2f342418a66344a106c9c109a907d64e08616836b06d426a41d98302294a0ddc3a9075902c643880b0802b005415f4195865e0c2a0b1c6cf0c3d053e1d4824482430c44530411d918e0dea088c26913b100ae368802a821b0ff45534109918e152a083c2fb0581040e1bb82f281e7123c10640f1840a1c12066c3011495031646381f4816f043408840b392ee2ac2050c44504e5027e0ca814e8137045c3f7402d8aaa1eda003c09b004a00b404d809f01420604138800715622a94102867d0c8618dc326887b15621d7405989d513c6260424d889b0fa226ec37a40b3955600f4557858f0ae211fc28580b30a22147422186e88143001c55886ad1549027e016809b000e2ac4552820514121d4443d8aab004a19f43268a030e36126c2b1409b9382026c28b88210e8a0a6a04dc9c10c2e02e46a4809a805b270430b80b9199a335451e809f005a2aaa04fcd49013500b60168aa5188e270430b80b9199a335451e8d171152347c40385f703b2349c6848d10805b2a940038ab1005a1b5c138803d004a18d404f80a1113e284c1f2811c81432ab44ca867102060424050887b0eba0fdc3058899112e231446489e30c3e2abc0bc862a8143081445286131251027e01682710c9e118c0c480b6813722a4079404b8dae1f1c18b804b073e28e2025cabd12920d62003c007154e012c3a286288097001c6a48cbb039a02e40058d091a2a189c0dd89ad100e270428b4035912e11d2003caa5155621ec066804b188e06d430b80b9006a111c04d8517007a09c44548d17013e012c62381b50c2e02e404d85171a2e22a4138803d006a111c003818f0aca11b409280a1004a352c0dd880713590286067848910621d74090409f88ea225c06b809f0db2030c062845b07b623e446882b910de2aba04fc61d10f6027c16684750aee04140508a65153d02860318aaf065e0cc41ad82a50a3a109c0c686b2813f352c0dd88071359026e01a800710f60334119862310760d4417f80cf11e22abc05f80bb11be1f54363845a806b21ec0668aad1176252c1338439155a) (ReplayFast.packedGroup 6 0x61c0248aad0dae257c43d817f0bea039c0c185dd155a17d421a898305861a2c0608087099d039e1fa885a809301240788aad00be059c0c385f50dae257c43d817f01ce064c30588c9118a087c4f18a0b038a060415d41c58d86076415d4193955a017c0b38187155607ac552407780ee13220c3cab10f8e11c20bfc37f1155039e55682cb01cd059e0788aad00be2abc36b84a5093611f423f8b310906120455888c70f8e160c0598aa514b218840af8aab0b1e13ec43d843f07260b643c68313056605fc0b8868304be052c25481c5030e0de4094819302ce0d22159caad108e0acc03544a59556158c552406b955a020403580f881e3188c0788aa515622084252864d105512965588aad06ee18ba231c737106d0abe182823481e32ab407885eb154a2ac436b869300be257c557881b1156220c44089a10e1d04567238115042d036e39b80da81e32ab407882af154903c62f58aad15622abc3a880f1154911263788448889b19741e283971d6d0efe75583be8893196446c837513b608d476884c906990fe63348ece878b218432d43bf90c23b0a1dace4d1cc10ea672586408703392c730427384e6189a005c00b0c4d0dd6781865e86e33c0c1df434d9e0614fa195cf050cbd0c9e78283be860b3c1429f40758a1a0c1403a8500862b0ea4558430f83021292183c46315590bde1bb82f68047121c183401d804600720a3c47d028d0bee31d84b685770ed455342af86562ac20d1c315034509a6120826880571f3401540f385f60dd2066c18901e5003600680cc84a309445554241841a09020bfc313006e05fc3ec875d089905fe21a876502fe1134157425f955a126c35983710702291a0c8c2cb069903c62fa837f08fe0fe407840e781ce2172078c76b01e2228a06dc191135102f605e8313155a0dfc21a85dd0bea232c060871505760b0c3948983078a1a0c06d422f876218fa024c04900be097c55286ad076902962b8830e8093017c117861d140221ec12f85750eba126c4b98975155e267442f8aab0b261e3c2248543154a1444193815f0c220a1c1028049014908be02f8aa50dae10fc3058ab1118a232422286c8814b132c052822e888b193422243c3854a1f9404083c289770804241868486d715a41b544b78ab617ec225827480bf0ed402f8aa5001e2aaa24cc00b0c4e342410e42559a1206c202fc2551556017c558849914421b5c38787c30f8a287c41787770fa1126655285630dae1c3c4e387c31059017e5558aa503722a941da805f155a09545588613073a126c4ea447b84e22ab41bb85f50d0e1cea1dac75d0605092e4ad89491279017e5528aab03720ed412a8ab1154a184c5218181040a2aac36b887b1296284c24a87fb117a22e402f89a5043e190c31b824b13c6282c34d8a9f0fb211ec18f8843007e288443a8162876b1b5c1da422b88ba141202fc08f00be08aa24ac3a708be04021a6c4b109520d3223cc47712321c243d743fd830209c424a43c9811e0fd442c437b813e295212ac25512fa275212acaab03722a920f5c31307fa1774345847883cf10d41b9837b03d6079c12a83c909310fe632783f8893b2abc23f849c8913349c1208489107d1296138803d1069128e08a868e893300740b84353955a00f41a944538d4a07220f2c11b022e1afa094c7c703c9026e69a809b1a65045e01180210255045608a811708a5046e08d812908a5036e06d81c884bf2ac43e3825e892f2ab471583bb139912565568377088e00f42b883cd0fb21d0a247c7f10b4d122e55583a7145a1f6a244c4210a51092661b8283153e2094124447981821752236c85f0cad118e35d88b70b550fe623f83f8836306c415142e185c238ca1d6ccd50759118676484a504ee128c4c144518bf2136a224c181030e150a222c205004a19f221cc7c715610c6668f83188867202c4f5441992fe268200ac377002e123400a4281907e0a02200c3110c9613aa073c0e701950fe61bf85f50e9d0bae48682ea80d701ac1cd40779da2378476080770dd90a0668f8d2707f20a021efcaad088e01f41ef42518e4a09421ffcde100ed0c6641f831883732abc30d81b887fb12343ca4077858201da090c82502410fe6684882487e3123c4c243cd955a0b342fa83cc87bf2ab416685f507890f766a580251a910e7e46584e486f3126c3b2854913d50d96505855f08e90ce669a87d315450cae325863284a31b343ef82508633349c151430f859a0cc2183c49b08fa0c62181caa70dae114217bc6010bde173a15ccde10571014634c805081ef0c2407b426d9bc6136212bc8bf1176172a126c379131d09161228825115a1a5211cc6a91561071e553826b160215e20dbc55f101d05663078930825704ac55540ed955e14340764139841a255c65d40ed82b213ea072c2e30c3611ac4c940a7999a0c0a03bc2511bda37d2025c32f09321b1a007c07b009619340078aad0f5221b4551402d827a18240db400f801e00b436b804b0c9a2ac412b825304962c0431d8647004a01ec0728139049a09b454f8aa30f8e10cc4f88077009619345588aa30f8e1b5c38740778abe052443d81c700ee0d1c49d808101da03dc053812f04722aea136c7f7153d093624587f7153d04e6551824d0f8e233c46886d702f20d0c3878138849b1fdc54f413982f20f7c2af81490382)) (q (ReplayFast.packedGroup 6 0x5e55888cf0ba500364ed881704a90016552800d15622aac002897d037100160f3800d156200140118aa704e2060419087e111cd00165558aa5001a2ac4002897d037100165558aa500462a9c0028aad050e09c40c0800d15622744047801704d602fc02488f9018a00ac39c86190c12110422580df142d012600b8aa5000a008c553887b050e00340f680b302b618842654017954a00145568aab00462a9c4e881b910f60034558820103da098446888cf10dd00165558aa5001a2ac4002897d037100160f38aab155a21ec0118aa7154a09c40c0800d1562001405f80bb0db221a40dc801711a2233c0158049030a21ba024c7d911f21b64399831b05ae0b2c2a3811d066a17e42fd83a708d20d644858953039203641e54017954a2aac0f380050db22ab40068ab100462a9c05a88690372311c4e280bb017e37b443d8e2b1cce09c40c087371a9602cc133878d125615843108a7514de254461b8017107a06e200bccbb0fb2083413b830b055626b44e583b1009e005c25d815b04023adc0a8818b03223b6420b89c31a12093c12081b104a2012475384af00ee03641a2404f90f6060412688530f0e12f4341820e8057233c468887b14120a64274818313ed00165558aad10f6008c5538aa5050e09c40c0800d156209ac10082030372098400288d1119e21ba002c1e715562ab443d8023154e00345588aa504e206043f0828704d6080410181b9021a098420b8ed9062e34246f68e2b1cce352c10385b913e208e41338d1f14ea2964753894903ea02e4139821507461c844d6829713960ec441e8cbb0fb2083413b8d111a4e264412880491d6e2414481815f0b1e26bc4d9822b13ea120435981911416222444a888d009e090c4c381d90b8607bc43781dd029a0014015848f02e509862eb894e84ab3b447558ebd010508c60b6824d1429079e0068ab1139209544be832100462a9c552828704e206044068aab06261c4c16e845f001a2ac412a897d0e7e27245568a3b10f604343ec81e70462083e0a5820e84bf06bc0a14255954a06e455541ed955a02043c681ed0e71083e4d3847483db1e8c1264083878a020a024ce3f077601220f5c4ad06a1074e0ba80d10d65060e46788d11282042c0c141d186c2273a0dfc9711245069616d8854827f04fc558400994ee00220ceca0910fe11d209fc8c70165043655888c712fa0b4a05ec77f0741012631c8048813f0d3411a400d801a008c553827103022a94143831d017e02ec46540798942129c1214077896a12ac0df400d90f6008c553810d0c9e399c3268ed90c6e190c585809f03d602f465d828f188e06d4142827304e2060439b8d4b0fb22aac0068dd7033a252c1b78e3f0ff6099c45d8079017e02ec36c849500ee184c55240778bb2173c71481a51a123a9c4038d11135a0afc1d8813f0c72194c552868508b61ed416e808f07d609dc115831f1d6e072432c80d5065630dc62e8235049e0c1412a8076827f394c72a8607124223540be86c3141604fa03cc023154e103c1438aa4801b2aac0118aa7017a0604138810d0c6e190c187857111ee003407f80bb00f2103c39d82a5063e074c0e882d705920be428f890b08b20d3a086c023154e09c40868aa483d31b6403141a590ae280426b84cd04c103fe06b8194813f027c0118aa701fe02fc05d88ca81ff008c55381e9013e16d431b8643155602f40c0827f04be2ab41bb8271030206941e38191095203fa0f4c09f00462a9c0f480bf0176232a0f4c023017a2a9c1388aab013e060413f840f04c60a4410785bd04be2ab41bb8279034a232c1e38031095212c40df40ff896201e412188ca813f0b640f685c90b76008c553864f0c6e190c5568377017a09c40c087d907fa2aac0f481a501fe0fcc1e382c304ea1b6422d8869013e052423d8a55115e037c3a584b9037d09d60118aa7081e0a1c5524261914206fa0f6c023154e2ab41ce8023154e2ab417b82d9017a16bc55581e9954e2ab41bb827103021f641fe81a503da09fc0f4827503920b0c06f837b08b507b655683770d0e060413887d90c6e190c1e38799027a0b0c2298a55073600c404f8a30834b1f6455683770b0215a40f686c304c2072452a83ab034a00fc4a982d106da107213ac7d9155a0ddc13a42d980462a9c138810d154909d63948a5b075509863ec84c30755097e556837704e206040508353064615ac1e3419b8be209d205ec87b00462a9c55282050dd60a1c16c825f1412066c130864f06061d3405e4303817a1d544dd42d985b221ec19642d980462a9c5568aa5040a1bac309825f073a25f416c8a2104bd0b66484887a84d309a44c8425f955e11fc12f42b38c6e17cc239425f9556158c552421f826a03d20f5c9c5051e311a0e2ced909910676327895f1285066e0cd819d13c5064e36a8678830f231c1f2881a83071e442d141678efe1582078c35d08860cc2073c911036503064a688290b3902f6504887b140501ae55682cd088e0f0a024c6530891008e02f874100be01240358023090e10e2035c1670092126c4ea404982ce017c0c380491556017c55284450802182c46488c50d720c0a024c05f12be1b5c556816710f6061c2fa817f0092039c0608049155a1b5c02f895f01e22aac43d8167030e05fc5528435017a01aa073c3f510b50306552805f02ce) (q (ReplayFast.packedGroup 6 0x1472024c73d05f609c47158cbb1a963a9c1dd8e3f019e071c323827d005a085c723881701b206c43478d09049100465558377002e17d455281a1000a039413685510eb221ec47689bb0d0e1b94138847514161d9465d86131a963a9c6eb8e67199a0f244138011068637b413388891c06012462380b5132a060a008c3770bea1a1c1388613040a274433f85d9134a083400880bf0062090c321869103920494258827d02e207ec1e34049839a20dc14d86d303ce26b44db8e2b0d9a076446c83bb1c7e0b941b782bf05de194c68f83190e7a085c7238817077e1134024868f1a120922024c3bb102e38ac14f81b11d6e09a41cb81ce802f039455289d1077638fc6eb8e67000a333443d8a21140215d43e489690b0e352c3a487650eb21d8465d8271039a005c072887b1442161c0d08aa4802f2ac40c28a5d0686157c68f8499155637b43588017109a0b4c3f4836f0af626cc4d18a6f1d6e267c0a6871f1a120ce40e08243043a1c8401f88a110a6155c4d6879b1292254405482bf136e38ac2d9878905de1b3441b828303b216fc151882511b21cf44e984b3042e1a3c08e80488213079c115842105e503965558aa504c2001416b81b9155e375c0ff8109155e098400282d703720e5c55280e510f60a1c7158ea71bae333424c8c47051e029c40384570c363ae41dd8e3f1cce08141bb85f50b2e040c1e48687025604c4413817104e20bb414082411a960f74311823084830afc18c82ef07fe194c0ec8659048104261cb80e510f60a1c7158ea7199a1264623828f014e201c22b861b1d7227441dd8e3f1cce37b417b8d4b0c4630dc0848cbb048a1b4c095840d05de194c04f88d903b21b344db828505e60a0217bc1b91d4e333424c828f014e201c22b83bb1c7e399c4d682bf136e0bbc329809f11b207640cb86cd03ca0bb2179c7110a510bb66668c3707a50b5e3bc8aae84c32aac03d8aa48463255412e80448213186c084878d046109161388aaf10e6052c24d82450d6508c630d89d1011e02041fa87a30461090646c89db04ea090411a82611d9a1c9c40b8e47042e37b439e429d8d8208cc36d86dd036509161b28242832306443d087f2836b00fc2d4885282af333436986030d6a0912097c1b50e221fca057cec91d96055c1b3852301020fd409780af025a2aea097c081081204bc0574003842e000c12742879176229a0dacc47036a1222139c0b50fce08043be402d8cce22cc016812a809306c414e804881b30efc16b804984e6197414380490469013e39381b101b2013a13fca7507810616558897d14ba0614558891511d101261a6827f1d9a0fe40248ea685d7087400542e58536002a148c29105350a3e147829a82b7056c14a809e82431bc41c08e531caa1cd472389210d2a048410b42e1883210ca16cc65911b20b6216dc65311b2027a16cc9db04aa09d4182823485af3adc1348397009d08de11b899083072a9410283770c26060a136c49b12fa2ac410289d683df07bc558424f84da0b82083c48d071a041a04fc9db078a027a126c3bf089a09541278234813f093413a809e838b085c3298e470702236440b83bf089a093411a834d04ea071476589050e4d0b4e558897d14ea162a157c9f313de220c1ea424f860a09d40e283971d6e1c9a0e7c275055d06ee23f82e48007045c08d800281b716340e7405f849e036c18c81bb1a96017c66642c99062268435741cf8516073a160caab0afa0d7c1ab428583ea036c14288071a3e093c0c882810567189440f429991b204744ed87271d9a0a6214fc3bb102e1c9c71f82510cc6076414f852507f2276c14cc65d038a0a62117c2eb042e08bc06f827884530eec11442af84823b341308234853309841208234845f0eec11742978ef22aba13cc65311b209e20eac0df11b2075411a427993b60f1413c8275055d07564ed82750609053e0a788ff1bc60752062ca21018a2aba148c1f508c600aa147c0a7138a0eb2143ced306e1071676981c484ff3b4c27342799da20c9a13aced1038909ce7568ebc84d33aac33542639bc60b02130ced90665095676c832a849b3b641ba42419db20e5211cc3b1075108a6114863e8457090429641e7907e14b2042c0851555057e0f3815e8307060c552420f8b322ac203ac075155d01b6326806c841b0acc55841ff84022662004c9630011030650380c083cf036c1794093955e249c29d406d8922079a026c09715560134235806d083501365558997012611ac152804d056d07e666f8ce103f207fa103c2a50149080e02c80a483df230c47d40db81b600aa0f6c2e308be1c620f3c2ff11c107862b88426831721c40174055956225f40c5404580aa01120eec55f08fa1eea0ecce3f07761bc20dcc9710c3906c671f8496834b186c04783f512da124c3f541978d9a0ffc08b811b0bc60c620c8c2411a4d062e55881430eb21d8418a4023867e008a0c2c75905d9060e23587ad097906063ac834a82e7274c312815482bf06c42ac8625197609a20adce3f0776109209cc00f02850476332819681bf0eec35e4045808a072206cc4a307710136197804c80770d8401d40c591e2241c475404d809a0d0205cc3d50aa100ee01d80a4810710bc23c81e080ef1d744fd8a1b0ecd004e05880130e31013e768808280930e5c21b402b83ea04e2011c1a502e1) (ReplayFast.packedGroup 6 0x193455282050722099a001c00900062ab445d891a80132a940108aaf007e09c465d83971562184423f8aab0b2e3ae41028009000a005c3ae887b00062ab44a58e291bae399c66680db113e1b5c3fd8a1d1c7e12546f68997114618dc12e81591a12311c03486070256087417580a70da63a9c40384570c620bbc329865904aa08d4182827513b6236437886cd136e347c14085bf056500fe0048003155a208443d894b0dae099c3a387ff11722682010caab15622a9410280050012005c3ae887b00062ab44a586e5020a221c4f1897f1302126c50983f70202282c0d6827107ca22f41c883a704ba094c309892d013a173c41881630d2e17f401f889105d207240fe84c700861b2a00bcaab154a003c004c003155a002455888bb1235003643d823302ba126c205400980062ab400488bb12350026010887b154a002430982051c7e352c0018e29155a375c7338005199a013c1f288b9117a26940d786430c6e2aac6f68d1f09320dbc0068ccd09320dbc68f81af10f6252c7338a2100921b9405c82af0aa226047538cbb13f62814684821d0fa21b5438b888b0d1a092c4b0802b0506380c10a88070b7e18c44d68535136e065c39e82390242085c32988d91c8e093440b84770d42020a006caaf1d7211fc1cb899711463424623821d014e201c2df89ad057e26dc006839710f6399c0d58a090e8e27bc2338a1b144a102c753850700fe0bbc329865904aa08d4182827513b6236437886cd07fe0da411b400d99761b4c03485351d4e005c04d800c80d32674260840a809f21ec0018aad1296099a010caa500062ab424382050c26193412b894b10f6099a006ce2907fe003411c8278801b38a41ff873d0019005e7148aad0b7e26441ff873d0472194c32c8255046a0c1413a89db11b21bc4090800d0e6a0464105400d9c522ab43788381022a10ba004c003155a22c448d4003801a000c21f800d00120434004800d0006231c00b814310f625f43ac84750a1e099c44680b6802f2a9410281108013352c0068003118e375c7338005199a2abc75c8021037221ec753802b072e0b941b780091a9600841388dd7000a33340068003118e21ec01582e506de0a6c55781b9072e3a9c75c8e670fda11fc2fa886912be246c13386d90da230dc71580e7046611d41b28cbb1112104c1418e03026201a46238109135a0afc68f804f0a6a0ae46f686cd199a0a0c68f804f0a6a1cf410b822901be194c14c868f1a12005a004c86912be064c004891b04ce1b440d98e2b129225440fa830b046611d405989ad1976222453882bf0506380c2d9831905720ffc03c8ded0e7901e6114821700f10216439851880f3037c16d4069932a1712010caa500f62aaa001c069154a000c01040698ef22aba001caa500d2352c558800d1bae399c0028ccd10f628840428cbb015213cc7538091188e257c05386d3128630dc7158d1f025e14d40578eb7000600140068069154a021443d80a9156202446eb8d4b1976333462386d3014e30dc68f812f0a6a37b439e4003800a32ec1388ab1040a000c03c8ec88007333436980a7051e04244d682b905ca0dbc15f822f03ca000a065cab1040a11bc3fa8379031a077a057c95f04e221ec5588205030e206c0ff87ed0f1a064c2b08383070a116c15386d110e200c41ea83650a3901e64e889d700f20042048ca2109e609c443d85f5016a0a240488615063a1a4432186370eca0de416180cb0f56052c0d3867102460b9a054cab1040a17d4326848711b6033c36c895f02fd021643d8ab1040a17d4372832d107a236c4bf898107ca0212001c2b9199a0ffc1178229022e046c32985e30cb2100c12a800303a902164af816680d31de4557404f805633341e9819080932884279400d81ca003455280210f72003c5554021956208140d082d513ad005e666815702e500464de8ab0801b00446a580171d4e039455283bb1bae0014136817b15562a94072826d10f600445588a3b06ca27442eb800d04e205e43ac87cb0e5a167c11e8852801b02bc6eb8d4b000a333405382e506de03940088ab1147632ec369828f154a274400b811d0bae063c136887b06ca09c41438e2b144209fc75383bb1c7e399c1a18c370166099c3c6810914de25244a889ad1a3e16cc15f831905de0ffc32981d911b2013c2fe8049031e32ec7538e6704021c4c0548d0908b600c40d18021049205943e78277049e0032024cded009202fc22d8557029216a451981b701aa0b2c62e823b02aa093c6848e47010a205c034404f9cce375c0088ab110f60a1c7158d4b000a333414780e5147632ec36980a7186e04244d68aa5002e09b41a180b3144209fc537826712a225242d9831907fe076446c8ea7077638fc172836f057e0bbc3298d1f0f1a063c13889d111d215ec6f68049017e116c05881490b523adc0db80d513b631740aa824f1c8e205c02780d882f72ac443d82871c5628ec65d8a2104fe38fc7338ccd02861dcc23a84990eb237b41a18a0506de02cc133802b05220a0c53789491112201c2d98e03135a0c6431883ff0e7a0bbc0e240af988e0a24139406983620362024c2fb1c5632ec6a58ea71c7e033c0248647186e09c44e883bb02f622b404780810cda05543d18069049e02c4057800d9c8e3adc006411d82ea06d43e840a984e20804389845b0062)))) (q (q (ReplayFast.packedGroup 6 0x18843f4402b83d221a2012c713126500860e182ff023e03d200fc03d088e0044052801f010201ac09680fc80230b3405282a50296072c0f880a308a21f92004c5ff02dd001e0048779000d00260018009000e2abc010801115622aac06b802a8023011c552817513a20042010cab1000e06845524007809200844ef8003001200cc08586d70226043c3e189f904f605e44788aab000e2a94558847f055a013406986f68043000c5568009000e2ac401986d7022600f408787c313f209ec02488f1004a00845528101074e257c55582e30bc2012c020861108fe165c28c809300c6254c3fd4033809223c4556800900062aac0108007154a00cc01d888511ca05dc0ed809905c60f6c1718ab101b609c40128611040a005c23f859701ae1274339850701fe1edc0268135005e0ad427780650a3100ee0018aad00122aac0038ab10dae2a9401d404b8602012a019c005009228944788009155a2aac01288310dae00845528ab1000e18443ae800301821c3c3e288e508fe04041d3895f12b6036c17188eb01161b1c24585e102c21a64197879d012611541ed82c107320adc3fd82a5035200cc4a9826f00c5012600280090092000c5568aab000e1d74552887b156211fc036803d02f220c436b810113d60e9c4af81410f260b8c083804d0d32178419788648093000c55680091556001c55886d7154a21ec01dc101074e257c17181070bc202c40ba89ba8043001c558847f000a00240108007144200ec0238aa5155a000c06b804d1452053402488b9117a06b44d083d5145d012655680090dae284a023c6d714421c3c164888105c100ee47689ab01dd00860038aa51562081432682f100060b3c1c78809028e2aaa003c0090eba00840038aaf1442126c2a74021800e121c558400780122ab400388b10c15001e0028ccd009200ec623828f014e013c1f28ab1154a184c0238271000600f40048aad040a0e4412e8aaf14421d7445e82af1416070468488070c8618dc47b859500de094c19b8e3f19761b4c55583631bda3adc714800701ae17b425f84d709a6347c7648ea70b7e00845108885065e041404a83d5044e03ba010c0f103f207dc1408825047e1314010404f955a002436b8a12809b2ac4102825d024d00ee5528289001200140018ab1155a2abc555802514421d74102861308d6025c11386d710621bcc0288101011a221401d404980122a940078aaa808f00244108005155e28843ae80470dae1ffc3e187c5055e20bc3e886970ede2572023caa51556003c004403b851211ac04b87ad044e011c0288832802f113c2b686370335002600b8297001200ec51084f28077000c0048017154a013c55885f5059a081401e80a10ae20fc4555807115622aac4af8a2110f617d4166857107e200f413884470dca250c026804900d202ec36c80bf04b20cbc455839f145200ec3df4071955e0f9c40d847f12ce233443583850a120cbc34880f10f6d01a62b882cd05620cbc052835b054a14741bc84dc80930124065404f802e013c3bc8aae809f002400b8aa5000628844e88ab10c260ddc008826d15560f241808033088e09c42b8818d014a21ec1db80e0809b02044718982809302ec05f820e802b15c401e827101ae17d4166844706ee00541ef8871065e0724092820280870cbc103402b802a116c2b8803d04e2111c4f082b101fe0cbc43886c5040d005e5588aa5155a005c102800900922abc02187610eb200aa021cab110f6252c3fd8068805721ec4dd4017955a005c4af8942802f352c021802b04e2000c5588005154a2aac08380170176013200bcab1000a352c55280431556156468f8ccd002e311c0538319009e30dc1e9402b9976347c0028ccd00560a0c29a8d090b7d00fe5588613040a26941c6803e809f317c62e8707026e08fc4c88d090b7d013605f804d08b5005e5528613040a0a2404b87ad08d6013c1168047071e005a01fc45b007d010e1388005154a000c02180bf01762ac45558107032a03fc026c749007a15c443880b10292033455781cb02c228843d383d8808721ec55880031556041c552803f0c6e190c6a58005199a0a440158807135a37b41b18009009a311c0fa82ab1a3e2ab40388043000a000c0048d4b199a0a440158807135a37b45588aab020e2a9401f86430c6e01c401e836303ea0aac3098e3f040a2ab406089c700fe27bc03c877102ee0f64348887102c20a340a88797065e08940b64043808628844f189eb130226ec3e8889a808732ec71f8ea71c522ab45588aaf1d72165c1cb80211ca639542c885e9080a07e404d8d09008501fe7538e29155a288450d8a2508162abc75c8507072e01fc010407993d627bc3b8877707b21f440b0814107aa26e4557850112a6087a038caad0ec21d644dd404d95622a943098205155a14e414480970f5a0584116831d0eca01c4555804d08d62abc0238a21002e1bcc1f2814480d32ac4307847f00d21f02027c0b5051220e434840219cce18c4128802080871b4c0e688370536066440389ad058e38fc7148aad1cce20944e982630d9a08e4329865904aa08d4182827513b6236437883811ca639543028e47123a1afc10b8c37029d008611c86f1004100fe55882050c2611941c789a48043194c16c401781922102004c87b00122ab455281a11561002655884871296) (q (ReplayFast.packedGroup 6 0x9c4555845f155e0b8c061861b01620214018801104250066557861b03ae1f72006c00f000609c45558aaf05c6192431e80c3154a186c0ff84ff03ae146409a8019001a104452681e28033007c001800f0c9e2a9455888b511ae002452f8271155e030c0f780b311ea24042d585ad061203dc0b780f901a20f440ba8411082a0b443bd80b0801b007c001800f0c9e2a940478ab1116a002452f82711556117c55782e301861cbc1f683070b56019c0d980f701a205d41e8896b01610026003800315562abc007865110f60df4004800d11e2008424d802315490036004803715562abc001843508be09c417180c3001a120c020871500fa03f40148057069d0036004801900062aac0068aa4801300ac001800f0c9e2ac43288aab06e621ec055801f155e00e424d84ed06ca002401a8780807300ac0018aab154a008e557860d004500ae0018aab0056126c0048aa5155e0b8c30d80ed04b500ae0018aab00562a9201ac3b3075e261c18d400995562abc001800f0c9e2ac41be801f116a235c0598aa512022744058851302ea0022015caaf0c3618340424021806e10d413880c306ca153c3b28045101e009c07e814900fa25ea00fc003155a0dcc21a8aab0e72007c015801f11e2000c5568373086a2aac43d8739155e0df400380c309da0de455289d101620914104802080572a94011caaf06fa0b8c061861b13a202c40eb820910e20086242802f0045007e0018aab10f6001c010849b06ca007c552402180062ab41b9843515561ce40068aa4803f2ab4557837d086a09c417180c30c36274405880ed041221c4121802f03d50036557837d0186186c0ff89d10162021438a818a800f2a940108003001e19443a4864f156228245558aaf05c6186c003801f1316186c32887490c9e2ac450483d708be0b8c2118429067a0034478870301790086001800f0ca22aac556802b1549007e3a48ab1003e153c010832880572824557860d10f6057423a88f1093600aa019c293049e1a8c10b402b88be2abc171861b13a21b1c3eb8084803f07bc0ce4015955a0bf400f4011880e0f8c02e805b01f9003e001800f071200443ae8aab000600545528139011100565528aaf00562ab40078205002a11fc1c84015955e00ac556800f040a18440dd8011002a1d745558003018607fc46e847f14561cc443d8077053a1b5c3a0821102521bec1c989370f02208c4b08805012a2af4039891f10fa0b4446980e9031a00bc042402b80221d740078aab000621ec0158a210bea1e0c18886e70fc620542bf402b95562abc001800f00561b9c081402b80061e0c5554015906200460078011040a2a92008caa50006030c1388579144e06343fa85150dc6003c555803f0dc20a2c1c480c300e621440a18431064a2abc00887f9093e17b429b854103ee0daa008c431064a08140618aaf0c2211fc24f87630a8202142d0808705be02c2007caa500062aac5588011002a003c3ae8143155e07fc01588310eba2ac40a18aaf0f8e2ab452f88bb10f61b5c0948a0d00ee084409d8657072605ac4118abd02d216ac12386bb05a2067c0ba876c80572ac40018aab00222ab400a87c714be231c51f859b11ae23f447a8989060e21fc236401580062aac00a817d15620044556802b128e030c13882650312078c3b280cf14be117c45d8073028610b4557843b08620b8c30d81ed09020fa449b8769057a0b441628171048e0c2401b8041080a03ec099854080572ac40018aab118e004400bcaad002e235c05e401590f60054552401f8ae2007a00acab1002a2ab445d8035005600545568aab10da2abc0ff8ab1155a1a044c4886d00f6235c0a987c70eba297c00180770066217c0ba81290df61ffc1c9819f02d6208c35d8abd02d216aa01ac015155a2ac445d800300560ef40c489470eca030c0678ab1002a2aac019c1e308be2ab452f807302862abc171861b03da01841f584810c8a19540eb82bd109100ae5588015155a231c46b80bd002f2ab44a58ab114be16b44c4884b027e23bc3d840159556000c008c0730f05001e43980ed0936293a001c007000622ec48d40038006001c00b8011155a28ec00a8aaa802f2aac00b80070006004401588bb123500ae00a8aac802f001c00b88bb1235005e43d800300222aac0838aaf0e9211fc0158007037e2a9400b815d0066116a00bcaad059a17d4557847f0c1e01d41d58039088e0ddc1e683f307de005c06d800d0a0e04d44da403391e21b1a015caab155e004403680028023001c00888bb123500860b080c480230084555800700062ab42238271007a06e4019849b12fa03cc55781e1006a001c019897d1312262c3bf802115562ab443d8003002205744788aa5155e0b8c0d281ff005500d606b845b13c20ac402140338042001c5558aad10f6000c223823308ea035c44d88970fa2099c29588d1119e1ce412f89e711e22a94015caaf05c600f422389d10c3603b40214021800e008445d891a8043000c2ae8aab155a111c2eb8021154a2aac003807b1475008606b893504e200f40c7845b02960082008c007000600ac0038011155a13dc1434011954a000c5558007002200ae43d895f102221ec463826701ce00d2008c0070006111c138803d005615c4166810d155e231c17f858505f6077423e818f03a2191c008808514ba) (ReplayFast.packedGroup 5 0xbbc07180251a12317461b8d1f188e0a0c0af83cf050a094412781d902b5004e5568435024a07ac0e040119a120872004c003001e108c004400d8b2a219c30340098006003c3278ab1000e25f451086490c7a194406183a500aa1ee40a187650ec21d641388aab08be002452f81ef00521ff44f3887f0af60bd400085ad10960d944068621037a1c741f080950446054438a816d006200bc092884304b608642d840098c9e2ac432883a504e2050c3b2897d14422ab421a801d10f6161c1aa8a0b0f2a1ce4004802102e100260a583470146269a003c003001e193c5588651155e2aac171845f000e09c400f800d11e2002424d848103de26fc00c88c110f203a41b284b1154a090c0094009954a0044007800315562abc06181ff0046000c5558011155e003c327801f08be0b8c558802b0006003c327801f0012005a015c3e91176001c01b8aab155e00342be80090006003c3278ab1003e09c4324863d0ca2030c07482d1048e27fc09980f501f610f44bc401180222a92014c64f156219440f789bf1182149a008c00d11e2003c001864f0ca2007c0048ab114be001c1388aab08be2abc17186490c7a030c30d81ff03ae00a420888f9070e0e2c0f1887102ea00c437c81c90b5608640088ab114be006447a8989122a1622008c0110836117404c85010442088c135868109c224940cf4029801e000c3278651003e2abc30d8aab05c6075c00381ff001a23c422f8ab10052000c007864f003e002400b402980c20fa40b880dd018e230c460876d02ea279a00bcab1116a005a00ccab103de26fc00c89010b590066558854f01661d840c0400d80062aac22f8aaf05c600340148019110a0102014caa5001e000c5558aaf05c619cc00680c30c3607fc27f84f90052000c007863d155e1924327801f026a141c555803700122ac452f8271018622d407a80fb082210c424f830903ee1edc2d582a904361792014c0230c36117c17183e1012a08240204023883e0e1c1c5818b03c50036006887b0033000c007864f003e126c5578483166212040048ab114be001c1388aab08be0b8c06183650046104447c838b03c604ec29380b310e200c4552857b0c421be400c826b09f616ac11183fb0a39008e24d8365154a2abc00780030c9e007c2418b310902126c004800704e22aac22f82e31562186c27d8161003207b41f08175031a090c1108223029a20343e3899b0d6d006624d8ab114be22d42cd80b311ea24042d585ad0612074c48a400d801e000c3278ab1001a006420888f9070e0e2c0118aa48033000c0068aab155e0b8c22f80191549008e00780030c9e007c0048ab114be))) (q (ReplayFast.packedGroup 3 0x34cc2e880a70e420aac4d689cb00160d9422f801d004227f41d983af02e2146c029400b9c52195461b869500be055412880330472391c1da8295013e003415040098006003c328864f000e2aac22f8ab1074a09c40a18765001225f45108aad086a21ec1b2800b0036008401b880f004e0c3416e82c3039212b402c833a80170014001800f0ca218f43278ab1000e28844be83a500aa1ee40a1876515562ab422f843510f60d546f68ccd018600440058d4b0c9209c42c380151bae0dbc75383650e72007441389d1077638ac71f8cbb00121184009823b02e200c40a586b3134e3adc0f881f3005a04f4318839b015a) (q (ReplayFast.packedGroup 2 0x2a8c15d8aa50006003c2118005199a000c003800f0c9e2ac43288143074a004465d81cd04e21d643b087650f72352c02a8e3f12fa2884324863d1556117c0048a5f03de00a43fe8d1f04be10ac43f857b05ea00042d68ea706aa105c40686211bda06f438e89b313462814144827d01d6018475b8ecb188e) (ReplayFast.packedGroup 0 0x153e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008006000004080009000000000000020008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008006000004080009000000000000020008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008006000004080009000000000000020008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 156, 159, 175, 182, 205, 206, 219, 235, 250] 0x400080008006000004080009000000000000020008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
