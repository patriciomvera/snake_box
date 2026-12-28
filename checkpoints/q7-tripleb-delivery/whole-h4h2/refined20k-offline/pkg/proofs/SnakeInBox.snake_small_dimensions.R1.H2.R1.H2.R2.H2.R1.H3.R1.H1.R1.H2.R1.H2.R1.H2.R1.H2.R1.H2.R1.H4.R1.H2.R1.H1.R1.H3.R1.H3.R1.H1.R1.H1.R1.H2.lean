import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfbdf025c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43a85d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd4da2246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1308b0)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12266)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac578ab)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb956b236)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd85a9248)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11e88c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf85e925a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0xee1cc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfcdf23e2)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11b806)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20230440841)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcf597242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12d82a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbc5712e0)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ae0e264)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x102159) (leaf 0xeadce252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107145) (leaf 0xc3d802fe)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12789e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1111e9)) (.fork (leaf 0xee1cc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfc5f13e0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xeddd4254)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10215d) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x18628c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10d613266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba56d236)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe9dcc252)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x131832)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x103145) (leaf 0xc357f23c)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf95eb25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf24e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12f8ae)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8569236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12b826)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x154878))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc758e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf75e725a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1005f93f0)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c5786f)) (.fork (leaf 0x14622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x185703604))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x133836)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x112a23)) (.fork (leaf 0x13625c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12a824)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x123896)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfb5ef25c)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19626c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e638c69873)) (.fork (leaf 0x13a2444688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12781e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xed5d3254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd55a3246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcdd94242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x101dfc260)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d88a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5a034)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf4de2258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x18624c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb9d6c236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043f879) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe95cb252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc2d7e23c)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf8dea25a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12f82e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x124818)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122814)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x87)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12589a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x109159) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x102175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc4581300)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfadee25c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe05b924c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3945a8a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfcdf225c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee5d5254)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x132834)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xced96242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x14227448821) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe45c1380)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x106a0b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c16f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x85)) (.fork (leaf 0x16a2744a815) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd9dac248)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1318b2)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x105145) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e82c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe35bf37c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x129822)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11e80c)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19226444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12681c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x130830)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c428831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12a8a4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd45a1246)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x106605262)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1962ac45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247448444e9859617dc31d85f289cf08944e2821e89cb20d441b82b289c70e4c23944dd8fda1372270c30d061e0aba26fc2950f9e13763f882be89b7184441b85f289b31a24505868289af03d407b82ba86131eac3d782b285df0c2c18482ae852b259c3e582950f9d0bb617682ef057513566f78dfe87bf0f7c62944d387be3142268c3df189d13361ef8c4c89970f7c625436986d22d9a264c36916c913161b48b6289870da45b044c186d22d7a1c6c38d16b112fe1c68b56896f0e345aa44a5871a2d4a24fc38d16a10ea61d48b3a893b0ea459c449b87522cda24cc3a91669125e1d48b328907002c59543bf877e2b52237c3bf15a511a61df8ad088bf0efc567417d82fa2aca1d6c3ad154511761d68aa0875f0ebc54a438b875e2a4a1c3ca85070e0e2c53b445b870e29ca0a1c959028502564ac809488b324742aa86d888af2574048845586fa039a229c7b712d20dd41a34451860a0aba221c60b0d0d11064b2843f08770a2416f442d8d1a17ec33444258bb2176c4bc440581d625721f2cc6518ce0a2e145896487bf311c0008c4887bb2cf43018b3e87971bfc38087030e0a0afc3d087a512f1009e4ae80e7004e03b21e0c83910760aca1decaab155a0eae2ab896287532cbc1658b30871b2d345a7861687132cf44d98b3e82d72da45b5816b12be18e21b4cb5b06222d721b3cb1b163226b4577400b95b2002c1d283bf162a0d9c5628ad515ce002c1df817d162a0d9c58b8afb15fa2bbc5718ad307822b0a1b3cb0516062aec4ce8abc80170f2c1ee83bf15ae0e9456483bd15720eb455483ab06d20e241c683a906ce002c6fe8dfb1471002e0058a4686cf0d9c52a43a98752297a1c6c38d14d90e261c48a7c86d30da454643ab87562a6a1eecaeb15b10f2e1df83a502fa2bfc5808aef15b22b9c56a8ac707832acc555899715590e1e1c38a61058a298a1c3c38714c90efe56582db15990e960be83bd156d05f61df83c1074a0e2c1c38a8715122a0453a8a7714e229940be8a6287830ebc54b43bf875a2a921dec3bd075e0eac54c43bd875a2a9a1d7ca8f00062a421d6ca9d05922a7a1d5c369074a2a2a1b4c38906d229ea1c4c38d071229aa1c6c3a9071a29721d4c3a9075637ec6fc8a368757002c52243a986ce294a1d2c369071629e21b4c38906d229a21c4c38d0712296a1c6c38d074a37e46fb8a34874b002c521438d86ce29421c5c369070e299a1b4c38906d229621c4c389071637dc6fa8a328717002c520438986ce293a1c3c36914ae0e1c1c48df31be228ba1c4c00b14790e1e1b38a4a86d30da41c38df51be628c21c3c00b147d0da6526836792b22922005c9551475002600489ed00150d7600489eb00150d6600489e900150d5600489e700150d4600489dd0015001e00489c9001500160028989000d0c460028987000d0b6e0028985000d000e0028983000d0006000898100050b2e000897f00050b26000897d00050b16000897b00050afe4ad895712e90aee4ac895512e50ace4ab895b12e10abe4aa895912dd0a86472800a853f206c005429d8eee001a14dc775000d0a663b98006852f1dc400342958ede001a149c76d000d0a463b58006851f1da4003427d8ece001a13dc749000509e63a3800284ef1d1400142718e86000a133c73f00150996316800684c318ac003425f8c52001a12ec627000d096e312800684b3188c00342578c42001a12ac61f000d094e30e8006849f186c003424d8bda000a10cc581000d08562bf8006842315f4003420f8af6001a105c579000d081e2bb800683fb15d400341f98ae6001a0fac571000d07ce2a0800283e314f400141dd8a6a001a0dec533000d06ee2988006835b14bc00341ab8a5a001a0d4c52b000d069e2948006834b149c00341a38a4a001a0cfc4fd0005065627d800282ff13dc001417d89e6000a0b0c00709e200120aac00709de00120a9c00709da00120a8c00709d600120a7c00709d200120a6c00709ce00120a5c00309ca00020a4c00309c600020a0c00309c2000209cc00309be0002099c00309ba0002097c00309b60002091c00909b2002a090c00909ae002a08fc00909aa002a08ec00909a6002a08dc00909a2002a08cc4cd0011045e2648008822b131400440e989820022070c4bf0011037e24f800881bb126c00440c989320022063c45f0011031622e80088187116c00440c188b2002205fc38d001102f61c5800881770e2400440b98542001205bc29f000902d614e800481670a6400240b1852e0012057c295000902b6149800481570a4400240a984ce0002053c2610011029612f80088147097400440a184b6002204fc259001102760aa80048137054c0024099829e0012040c14d000901fe0a5800480ef048c000407582420002039c11d000101c608d800080df0464000406b814a0012034c0a30009019e050800480cb027c0024063813a0012030c09b0009017e039800080bb01bc000405b80d6001202cc0690009015e033800480ab0194002403d80c60012015c061000900a602f8004804f0174002402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x201422d8a6f131a29c2474caef15e62b641d741838306257a473c9350d7a1cf2472c96d091e25b409f848291c71c742aa85a486c30d841a5434792960d1a34acb9f0d2a2e82281c50312d523861ce82ae8953002425484ce81db03b44ae44438d1a110a3ffc4d904a61a4415f47f78fee1ffc4bc48df91aa235e4588a21115120164028a828c5318a46e148cf8c523702234c469161d0ef61de8aae8f731ee455f47cb92ce1d7440687ca918b258c2a988bd92c61c0c36948b79b3e368445b844d12d922ee224843912ed1f4e4b383610eba1f4a45bcd9f11ae3682178ccb705e232e244dc2db0aa6200c2c1489397e21c1c5f9488b9a0e1fcc68448858a2a1e5a013c0270575220e28e868891031a840e582bf000a0aea43dcc2d049630aa43bcbff17e2271c5f948758ff225e2438c093011e1bc2434c969068d111e223896490cf0a241f8485f92c6243436e86d290b70d344e9834690a3259415283790e2121363f787eb12f109be4b5826f07f20f22423c56909dd057e222815f0841210e3bd850b0f211cee31d863f0565092e125873b12b920d6116821c9037076c0ec82ae9033185433f42e585ca2592280c64d0c9e0aca1f5c3eb12d9120e225870c87530b1428043a58c92190c159438d92c61b5c50386d2871317e436740a980ee02a415743698c1a1c0437a40f192ba10144cd80f082fb32dc17f8cb880170e2440c8369071a0eb45a583a900162b640be8ae309060d9c57b400b89060d9c1d28afb1626002c596481982d62dd21c4cb89170e20645bb838916f120661d68b47097e132424ec16b16e50eb624e881908d22c4c1d683a515f920665948469161a2c0c5828b27163626bc58c4469875a2be456c83af870e2b7a1d6c38702fa2b921c3c4691032206c1d683af100a0e1a40dc3bd156120663dc8ac0900b20144ae8a810a4229fa402ca7f00a62a023fdcc39000e30ea3facc73000a31d23f6c965190225a415c8c828fd334d41bf8d368fb336544648d9688df377c1ae8de0877f379c0048de8874b05f457483bf0f720e94562417d88de1f641de817c8fb31ee456147c992c6246c30086ce8f732aec0498abc8f6f2c6458d878b8bce178415f477f85b60aea3bbc91b0d5a243a3bac60b0d091dce3ab879885572024402897884db0004155826c8ee3250c46288aa84db09b413446d98a9e1b623b7c6d512c510266bd84091af91db645788fb11591dae2c385070a011da62c2858705651d9e45f88ae8ec7258c48e86d0880335ec2008d7c849f258c12a824f0da11d6e341825303ba0afa3a4c9670e8a28943e8474792d6211c50f88488e8b1f244b346cd8d9a258a0e6c1cd12ed094e33f82530d051d0e39b860f0cfd1cfe6838d091002259a0c0c1cb03011cf64838a25121d114618084508e7322ac50888b28e23259417682bb008e13f2387c933105e241a057c319015e0c7a386c28907cd1b96413882905651996332895e8d4b25941be804d05bd170e4ae85c30d4a1b862e682be8db70fe41fd82ba8d871e7c3d482be8d4b25742e181f90b7d19f63e589668cc3210c4b5465f9af621bc6be465989ba0c6c31cc7fd10060afa133c267053e25e2316c7fd0ff2200c15f862b8d3a25e230dc8bf0ef222aa2b8c96b07f604ac1e444fb8cb2061c4dd818085c70a244b2428192da0a041fc805787e226d41f5405380a62592018c281065e0c6a017c5e90bd625e2012c54b0b41008e017803112be015c01280230c360b8c2b8802e85c7259427e82e3118e18dc4a4896d11b613ea314cdbd1b7e247c4b346279b8a12446e346258d0e27d4342461f8ef220e4455461b8c36259218ac55112cd00f64198831056500ce5d28bba805f008c012802f006600c44af861f007a0c54077852b0a5214b4311c9630aaa259a077c0ef12b918863e989668c3f25941b989688c3b1cdc2b186c10abd15064958540881f103c4bb45818b02257a30dc37312d1186630888588bfb36a41aa8daa8be3270c10e4525840e14922f7cd7b1afa21f443f82be8b3703c44ae4315804a166c02b802305ce0c5429745ed857e178e3ab87d28bbf1cdc39c84048ad70e4c4b540eb92ba26640754093812615ac4ae45db99b633ba2eccd4106a2350a2d6cdc90b59171e4ae824501d516ce4b48303068d0d661ac8dd28b5b0d646e8437f86fe25922cec6310c2213b22cdc96506e625a22cac7010df5162e4af866504b2198a2c0c25f04b619822bfc63d128e22c22bec37312c915ee2c2854286930d244b44579841e0afa2bbc8af145a22b22bacd7b07fa35f21accdcd06b2373a2b9c7370abd155e2ab895c8ae312d44b4455f926a185437845358f7614d22abc5bf140617022a0c93112f114fe36086bf056514f64eb834883e707cc159453b8c1e0aca29cc1d7043514de31b88b48a6b1ee415945338df6286437942118422096c15f45318cfe283c340452f868e25a2296c5a11406167a295c81306970d2c4b445298e4e258a293c95f0cc6283c3304525853a0afa291c80b12cd140e3ae89191085137e26f896689ff0fb44e783ee89fb259417389cd05c513ee41788b085cf0b9c4b244f986f2259227bc245044913d63a8879089e7257c28988c70cc50a8e15482a3055d13c62ac8966813725ac1e283cd01360fe415d44ef926e1bc2276c2cb0d6e17dc2f944eb8d6e) (ReplayFast.packedGroup 6 0xa1c134495b8e661c624acc1b1036a0aea02bc05712d9255e48c88251211254e2c885c8905b20344b3482b905620b415949518d5a258a13dc27b04ee21624a7cd15129b33ec466ccdd19cd22064b683f708fe247a43dc96d091e04f41f3480999c633f2402cce319ed1fee65e8cd287cb0f9465347f59926329a3f6cc9319591f663fd87ec8f772fdc605472997ee3042314c49f17c115ee5e68be08adf2f345f342a385462eea016c02d172d13565be8b96899700b45c844a596fa2e4222ec45d10f632fa22ec3e50fea32a21f2c3e508ba12942658c5c87cb0f9464a445d89aa11744ad8c2289ab13544ac8c0c89ab13044ab8bf88983127c4a98be2893f127c4a88bce893f0a8c4028bbc854705ac2608ba682d700b424f8b92805b125c0b58b7e801f003c00682c5009a0a8c01644bd8d36070c44044bb8f76152416486b90aca15ea1aec72906ba20244668923129d0e164a6856e86770e1419d41d1897a074223dc4bb08f50d9625d8364867312ec19c4387870e25ca1dec38716120ef43ec8b20892f0e1c24b84d5161517f62fe862892df17f44b747e98fd225ba4d6cd791b1126ae6bb8d88935335e46c349a79aee361a4d2cd571ad1268e6ab8d6693433494268499d9a0a34624cdcd031a3126666828d16932f340c68b499599b633c24c7ccb31991263665a8cc8931332d46654987898a327a1efcc1707bd261660c83de93072fbc601498197da300a4bfcbef180925f65e18bd892f72f145ed400b80162eca4bac00b176125ce5848496870f25cc1c38ae092e72b7457a43bf9bae0efa264cdd5077d12fe6eb8dda893b37546ed43ad875a2e6a22dc3ad1731002e1d6800b17390ebe22d8b80875b25cc24e84c9097e0ebc1d68b4892e7116c5c2497188b62e0a1dfcdd9077d0d666e583588c5336ec314496f9b7218a2467cdb7119d25866da88ce8bfb364c2fe47e99b2217f23dccd8f0f71134e6c684d289a334cc26844cd9a6213322eccd2f0bb21fa469d45d98bb2351a43dcca50feb0f9464844c598c61312261cc61098512de62f84b68fdb316c25243e589961fb43fa8c5907ca31a23fac7f518ed1fb63f68c8487bf30a41ef4499984e126222fcc2508bd1fee610845c8997256c26587fb183e21ec61747fb8ff630f24adcc0912b32fd44abcbdf12a72f2c4a8cbb9100b2e8c260cb8f093f05ac5bd4497963e0ef20b5c7d902d6130424f8b41163a125a0b5c16b16d91f6658384d595ba2bc21c5ca71071511be537838a877f13541df846f1bc90efe1df8dec89ab13543ec846f1bc51f661df8dea8bfb17f46d387d91b3917f62fe8db08f731ee46d287d91b351ee62fe8dae89a7134c6d187d91b31134e2fe8dac89a313443f48d3e89a317646a544cd899a1fa469e44cd8bb23522262c4c5099a0f9463844cd8fea31fa262c7ed1919130e26184c507ca31ba262c7f518f9130e3f68c8a896f12dc26183e518d9130e3fa8c7a896f1fb464444a5894a12dc1f28c6a896f1fd463c44a58fda321a1efc3df094a21ec61b44a58ff6311224cc4d3093221ec61a44998ff6310a22fc4d108be21ec619445f8ff6310222ec4cd08ba21ec618445d8ff630fa22dc45b098a0ebc5a284b688b705ac5b843bd877a130c252849916850ef60b58b6e8717117c3dc83bd08ba0e2c22d88048c0b18144b1477d905a17e435b85f28ee71bfc38187050e020afc1558772862b0c54296462b8fde1fac31584dc8c5b200431644f98efa13e429748759a0e342439f8874929705a441a454792ce24643e945438592151c2a147758d1a1dd24a0c969060e0dd442d493f86ba250c4a7486792da121443348db916211344b2412585960e5c09481248ed7074c12084b502ee089a1f8c2c50ed50b8e46a896d11b60b8c1f840798592023c03c493d859605bc09d8124804b163401244db859215ea216c42d12bd118616584da87ff2c6c2e98b1885e710e41aa83ff05e61182431c31f139e0c8218ec32313360c7241bc5a313f216a236bc21d137a088236ac9630dae27ec36a415786220fec09a81b10256055a075c0eb01dd167641b859c87cf0f9c4b646d38da6258a368c6d112c51d0600387408cd719ac4af474b80021d2a422c84512d52186431896c90bb21744b6485990b225b240ec86112d9131e1ae84c6869f0d3c4b4434d869a25a22c1c2db0b051f463e889668f9b1f344b341438c2e050a04ac093012909a600082688adb024c4ad856c8f9f1f3c4b3435186a220721e2c3c512d524e61658124871f0d441c7462f862218ba497c2c900f124b6162802c879b0f344b543c3878625aa1e4c3c912d50f1e1e3896a92530fa44b6491f87e225b21f7c3ef12d90fb61f6896c91f30d54230418b8316257a0c2c18512bd01b6001806c830f061c4af41898312257a2f9c2cb0be5098e003826285c30b844b24849909225aa333c66712bd19a6334895e8cc7198c4af484b909625aa474c35d129d0ba6174896485bf0b7c4b246cf8d9e258a073c0e712b917162e2895c8b930b242a145c18b9225722dfc5bf12b916562e0895c899f002426745178e0214ca24dc21d043e270c35786090b2911a64af8637118e199a020c0410a2e257a1d7c49b08d22c8c1b38b1916362c942e98b0516122bcc1d78ad888d311a4474846915b20ebc57a8add08be1ee41de845d0716))) (q (q (ReplayFast.packedGroup 6 0x259c1af835700e2000c524896b00ea002451b8095155e0cec10e822106e614bc556896d051212144b1835b105a259c524896b012a000c55482b506b620b44b38a4912d602541af8357067211343ad876d14d2230c45c895f00f61652139c9670ebe2554139462786e62b24297459582c62b2224dca830ccd0cee119822d14a10ce64b683e7123e185c5668147908e257206fc8190c2a069204bcb9f0d422e8203dc003105a01ec04984ef0dee185c38286ff07d62b344ae80970b2901ee49780cb00f61b6c48f83eb05b2185c42380ee812f205c40a8978812b000c49b893512da0dcc144849106320c8c03286db07d60b8c30b81a50cfd0026524896b02a21b5c119822d045629fc4b1895f0a9a231c53486d3127e1e943d086ff079615040048945155e244c417896d089629e4433407592d20dcc2978a71155e24dc49a896d0512124418c832300be019456486db00e60faa038c96512d20d6c4168075012a1b5c10e809711aa25b4226896312da0d5c038896d149e1c0449b837305122b92038cab306e60a2419b896706320c8c1f3891f140e019403880990286037c05c8703028d025e651807512d20d6c41680950dae28dc5c5821d1836259455b8cdd12ce323c5db8ccf180e258c19d896311262f1c45b8bdd156a353468d8969126e24d4679896d06e60a2431384910a5e0c6419182b5012601946c588ed117e231c4b58d5b12be2de454783af08b62e540058baf12fa2f044c08bd507be2fa44c38bff182612642618c9b195e26242ed851715ae265c4d089a3012e331466c8ceb19fe344c69084cd1aaa358c55c83391b650cee5578a4f15462acc15f8757052a0dcc31085590a5e1ff414c8799118e257c0b18ac9125e024c2af849b12d90cde2488485155d051e0a382bf06761ff419b463997922f4224dc289090a0c8a19cc8f511e222a204bc96d196e05f416786db123d02564b18abd154d01d64b2896912ce0d7c1ab8ac706e614bc5388aaf12c624d44b6828909220c64191809300be0194564807300ea0fac1f380df0172112421c88bb0462087c24d823b012a025c19c8639066d2b962488a0695c7182437c825f0d0d2b8601a89e895bf2a9c4b14aa384162a8a56ec2190df52b6e41c8ace95af341c31c8d088433081c0fa87ce8417086410587ce95ab231c4554ad38c42083c33e4ad192d620943ae88bf14b5145e3048516959f1d443a54acd8476092453c43f792da11fc1fb83ea959708cc116895f118e10b2564c2b705620aba563c93712d229bc5578a7112c621a4559837904aa2572562c1d303aa0aba561c23b043d2b06116815b043d2afe4b18abd8e022a7255dcb9f0d362e8255cc96d1ada15d44d38d731b0629ea249c933092625b255bcd29105a34aa55acc550ebe315a550c96302d205e44af82af0d1a00043438607154123b647688ac94f30fdc53c4ab3905a137a476c8ed115d2ac64b58825117e17fc2814231846208ac4bb4255926e15a442382550ded2abe4868a2d12152ab630a88d5103206960d2868694fb26744a789a11a42268c2668a7c9557024c18c4aa986320c8c04980650de21b6c30b83ea952b1bfc54a4aa792ce08cc11689b312be0afc4638aa58eae1e6414c862095472a8c37b45e38ffa178a551c9670aa6081c3e7460d8e021832550c24f153f15341594a9d92c608cc116876f0bf6257a54dc25d0edd2a5e54b895c95330acc2fa85f2952f09140734a958e0a25e2549ccff1a25069e0ee81a70d112a4603d892e951f2cfc0968b3c8eb705440a681a70eb52a361228a8b82e6086a544c88d11121a0a0aec04f02b914e61208538950f030c4bb4a858e7622aa234c469150728143324a8191aa206253fc233045a257c28888c714d217b40ee87510e761992528c95f0a22231c34886648b2b257428e8a510b2929f64d38d5514f6358c6b98d8294f71fa43dc835912c212742d684c894f30fd44bb4a778e060afa53ac61707cd29ce123897694e30adc158881a94df25a41a689d5069129b63188635056529ae5e88be494d31444533c8c714cb1e4c50d879494c71c0c37b4a618bf61b3a2b0c7030ac21bda52fc001056528c62878793146206f44fb85a694bb15242e44a5b8cc209744254a59843626ec1104a578a221e4c52ac1dd0cc9294e28283a894a314740d481bb037a1a0c3c988d111b2230c2124a4f8c12293638086f89497099412b86f8949322fc523c75d0bdb1e440d6879889bf259c26f84dd0aa617b2522c50f0b9a169a521c4dd057e1d5c3e84a4192d622fc40f8a28947f10ac0af4a3d92ce1d74492867c886f10dc2104a3b9016144c51cc5550e4e168251bc6370c9620d44af4a35845608dc11049eb8e3e27aa519c95d0482039a493c92712cd28c60de81ad0b4528be367820b0edd28a64b5886b13a5287e4b389250f95283e15986450751183630686f8941b20e41e085010751281e1f383190c2e024c29949ed8e3627ae319871893d3257c0c289b10315279e0bb817908a1279628483a88c8b191432082b282cb05941574741842a08643a049dd872e0e5415749d392d6212c42487590bfe0afa4e7c849052e19824e5c5ff0da1272638d89b98c7a1c624d9c9670aa61b4c10c87ce90db157438186fb141a1bda435c86b10da0afa4d7c91b121123861cd88e082bb00d40ae892c92e7) (ReplayFast.packedGroup 6 0x26862378ab8930f11bc53d497195962682269c46f09a5176656585d887bb0f744b847d9956a1f6225bcab5096d130e55a84c288b72ad44c343af87ba116a1c5c3dd075d00b61c583dd00590eb61ee83ac87cb0e2c1ee8ab507c918a61ee838b0c5113061ee838b098111761c583dd156a117466944cb87160f7426542a387ba0e2c151416b87ba0e2c0b5449787ba0e2c24b436787ba0e2c1b3449f87ba0e2c24f8be692fb002c4be497b801625ea3f4c46f0fd117f623785fc92df11bc4b747b988de1ee24d2c8b71349268e45b89a2899b2b2c26644d19596349c2684b1d916e354a58bc8b71aa92c562c6858f0565204640888e88ebf1d7c4b34b138b1a163c1e04417882e23242bb4b11855e11441438318960f1c745834b0f830601540c44b0d82de05c4157470b92ce0acc19887510cf905e62c3864913c905de0bb8179055d170e4ae81510a3a170a384c70b0e120afa585c3730a5d2c264ae837d01da1014046804d055d2c1e39a86470e31286e3e68a1b0f9d0cc63d987b505650ca6194833112ed2c0646d88b111aa25b257fc4b9128e1b5a57ec16310692bee49a86150df1216e42d89688ba72c6c2e98b1895f31cd43444af79b06361432f8d6d1ae1198e393866295eb0e2c1ee816b00661a52579cca312ca33146638af185e232ac576cc8f192d2bae6608cc305e2323c3fa4ae986b225842d68ac68de71bcc50a86f08d5f1abc4b14ae7918e2a12572c7030aba1bd2437c4b909621cf2203c86f080e25b256fc35b0a7b14f41a54abd917e22ca4bac96b12321d54330400b87ba25d456f8b8b159e2af40054adf88b6002a567c1b916ed22de6a6883d1a9d0f7659e88b7167a2cfc56783dd12c52b3e096895e916f25ac3028b3e88df22dc4b2438b871614542374ab5956a259a565cd2b102634a2563cddd077d2af61d783ac9487290c4b34ab7848a2b02559c96d07ce0fac08c8a789553059c4e94aa782d22a9621f842095471a545bc4aa192da0a2454fc43f07cd2a7634d86869533059c2e24a9192ce154c40187448087010c011892c8907120c4b64a8f994632aa545c17302ea22aa53fc935105e244a3a6c74d0ec21d2a148c291103929f61448373064529a6552896688d3257c348863708d1298e159803d0c2613a24e9c04d0b8b00d449645bf8b8a068c2df429b92d60afc4e9875905361e62530c937155d297e49b84910645168e2e6850f148a27dc2d145d18aba298a2e7c5cf0ba225e251ac9670ebe155433e49f993f218824e5ca3513ee272a52ac37312c929462b184da949b1c9c289852c9397258c38089ca946b258c38085ff0edd14de4638536940b257c46586010a4d276e464879292ab173c39185a8927f1e4c149879091db059c4af460792be18dc216455985660e94303855891431cb4393821f02b6257a12dc6cf04b61b4a432c9630e4e2982142c28504d106f64b1824f149906b60de81ad0b3d155e4ae85690aad175e36d84fe8107020c54842918522216223ec47d08ea11ca2eac5d70baa25e2423c969056a205e1b98868902b335c3e5cced19fe29f23d2c9350c191e8617a82ba8e9f121c239442d92be1a342fd842d13e619aa351c42312ed18b611f8a8a8013002453789648c571a3415f46279aea26b453d85799b0636142ba8d6b1ae1151e3a7874a89e325b409a83fb09fd12564b187030aa60ef64b186d1140a1b4a1c3c5630de10d9e1c383670779124e64b8caa87df2e7c3518ba0863f257c0ad8094851b1c9c22c425f914e228448441b9973e06e45d042599a0e0cd4684409592be0aec4ac807d807627a203dc1bb0cc900264b489670012259403d83730a5e01f448e896280fb0d6c4168095146e096415a837312ce097c10e822104822574146882f11aa237c2bb89451286231c45c895f02c62b2403c808f00fa1f3c14a831f12c6259c1f784f0863f0c7c401862d0c4e0afa18fc495063d0a361ad882d146e096412f837312da0a34247828906b620b44b3896b092629242a387cb06461ff42bc44958912125455746278a3a2a22278c62b0d050cee24782890632276c192425f86762b7a12cc96704b224744b1425992ce0d6c41680950c4e087412c828d15a1096646a860b08861a1c4af825f04b2058c564807909e2258a313cacb12c50a364b68289091e0dcc51a835f06ae08841218a7905c608cc0f58319051a258a04ac967012a24744b14595858a0aba278c4f10ec515661e08a9889270d6c416896712d62b4452484dd0a8d1186305881d04c21a1a1f7c93312ce147428f8ab30c161a1c130825f04b221943b184610eca2a7a146c22104860d6c4168095146e28d44b3835f06ae25b41f7849312da0fbc110824112ba090c10e835b105a025451b8a3512ce0d7c1ab851d0a3e2acc5688a790ab225b451b894b02ee107c4af8aa10d1a0b2434383c10c2e181c1f682b3051a2b3a2acc577118e257c0b381630466185c0f5868704be09643b185590a9a24bc1e082af0be6297a249c2530cfe2acc30b8a49046629e44b543ef8926121c557423392da0fac4e683ee812b259c36b823f158208cc10d895f12c605d44638095154e0ce62888a5514d102564b1895f04662a742fd825f0cd101ee4b481d303aa189a03acd5f1ae101c64b189670416154c3b1400992ce002448e8962801325944b4835b105a)) (q (ReplayFast.packedGroup 6 0x307e48e87ad121530766588af2983725740288a969833162460bc71d0e3120a64148b6c8c732ffc43b88930c712ca64ae805101e11f1e10f85f116511f1612c8ad700061b6a107c20f0f8e1f1414c47098e12258a608cd6b07ae35b24f9c7370c2a1bf2335ccb7197205f43d044478d121a1c029844705bd19a633589f30cd130361e2812d825a258a605c15102aa290a604c6b513d92a7e4b68a9f087e301604c891e98071cb43674c018a3e2e8a54fca9f12d90216042859a97f310fc580499392ca0ba44c982e4916b22e446888b497ef1adc35c82b28d1b32dc3618cb88c5f17ec380868d0c5d2fd64b2844b00a20b7a5f7c6130be52fb63568a7e97cf2e4c20a88b097c72e944834bad81220dd418c45e58bca143c2cf4ab5983a1cb460d43ad956a0eb44e08b94875b0eb45d649c1973e2e844e08b8a97c3333c5d28ccc93cb163c4f24bdf92c61ad448e8555025a1c743674bd9888e10fc40e4bcf86a60d7c1ab8976908b25ac4228a1d109106de2c88593056506ce0db81b312ed2f362a585c8924325e438289210da52f2e4b1891d0d5a0ef25e2c96d0906112c1448b7f93be24a232ec963123a1c9c35b8b7e8cb7196c32e86ce977b2de426a895f17522eac0dc8b8b09492eee11685f18be2087a5dcc25b057d2ece49a86ad0c1a29dc37c4bb1874a19fa5d7c24b047e1bda4dcc9470e6616244dc4805928e140439985890e311a2e6878d11111633cc402452191aa18ac31b868a80a71484029895c974f25b430a88d510b12e96183896897471cdc40c4b9d8aa2172c2d34a8590860cc24e3c9191431260e4608a8492ff260c4bf8bf117e62fa44e38bdc973725ac48d8660962f004400a845105060dcc18c4a199212286448849a58b22164c1e049a396062b641b347a792d20c0458540af996e1e9c65c402792ba11441ba80af004d01564b583c90312060c02a86da89a313444d244b789a2268a22fc45f096d0ebe1d78bac956b0eb45d749a5962e2692262cb171ac9130e2618ab5098a32825ccc4c319392e5e2618c9a8d3b259c56b869f0d3a21d25c9c44d12da2352226c44d12c91cb6396896296bf27145af4b6f829e2dba5bac6e516e92c1e2c48b0688c311844b649b39366258a5c8c37312d12e064058b8090c31eb443049f9897227e22e1c14f0b852b6e46a896d12ca0a2422683e694c725a41b982a5069d272e4e5896291431c7445048ed8e3a1cb439388ed043d28de3bc8ada9437191c51b49538d6615344a94479924e11e20bcc77b02f1103e0a58a628807147c20744019af635f4200840290fb104c43e43e99436259a136c1d5060a01e205bc39506020a1c13640ad92da02b405b83e889ab0f7426a4b8f849609043794b8d918e24fa5c4c75d117e1e425c3c91d12192e1635a89089707013c16f4b818aaa1d7449287d496ff17dc36749eb8e621af44f547c992c6155439387c8899b348426644eb907613aa5b7cb6f12d52df60b88b7b809e24b25bac2b3074a183c3548b6c96e71eb448e86ad14c12d863d68b6096e324fc15f4b6f90d617fc4224b6d8bf217ca5b5c82f10dd05e628f817896d30a4415f4b678a96136a491c04d01dd23a649188e896cb06ec0d1868896c7092c52c4b61878221823a7c1d70e9d218648e86ad10c10e7e1cf83a1055d28564b18a150d9d2d7e538837906a5298e0a081330d52298a4c8c95d01da2644077497192e2268a17cc2f916b225da5aec16b054600cc0dc8b8a8b37257407689930b352c7668785d9963a347c2ec45c792ba01442e349ef8b4a27bc2d3462b8d2218aa080cb1b163204042e9895c96b715d42f7896c96b332dc5ac8cb885f332e465b82f912c90bf617c82fd12ed2d6617e8964896712cc4b44b578dee282437a4927924e258a5aac96d07f604dc1194b5392ba09040764b5182c6059c1574b4f91aa0e944544a15942a1b3215cc2b912c9043e53c810f02261b6a5a6c0b505752d2e5ee889317ca2fea331c95f0a26198a5a4c9630e020ef25a3c8d111b22132351c5670d8213ba213c4270d4521de600887717ba2f92301c963123a154c36641a78f2624fc0d382be8807100c4bb440f8c6a0fc20e4cd7b1afa1024207418592be08b40c241c5838a07244bb412d825a180c4af4b2d811a24ba43ec3fd082225b415d887d16592d1658b8d6296870a2418e4b41827a08ca505c6bd10c324dc489485d92da2184505885c967f011c0754b3d8bf60afa2a1c9670432150a59dc71d0aaa168259cc6b5123a244a59bc6bd126a244a59ac003065e0aea599c4d701e12cc63fe82be965f24743674b2d80060afa3a5c7650e952cae023895c9653092c37c4b2781f2098a302c60512c52c964af812d030d181635a87c884f3101403180e6825b04b4302896a83e7067c13c81f29647257407680eb010a011c36d42998f3217b414c82be886f257407a808701d9108e21184369643202c4b34b1f973e2e840e181cb05752bde1be8acb81220c62370c5cb0dc12b1e30b861507d52ae607c80fb12ed29ee05c82ba93db1cd44f649499ada269c3f48359134235cc6c187b912c216b44a48ac6946b059c0c149f98962255a45bc311057d1f364b3891d1469189e4b389f90f9911be45b846f0c4d22de4b5846f1aea26b457b8a7a902b11bc56588b7198e336466088148f9711bc56588b70f95) (ReplayFast.packedGroup 6 0x20dc1b5854315d127d63568962922b090410d477593ea1dd241bc09f12be19746224761922a2aba2e6c50d0b9a20da2a3c7610a8d01ee48e85551212097c447807b0e292ba614a82be93731af44dc4a7f8d7e20fe30785f28b17257c28988c70b151ffe22182bf0a3a1ffa35dc3cd0792249c63445678d76159a03dc95f0a1a01ec2d5446b957203c21b5c95f0d221434332409f813e25a20afcb8b18ed027e20e841b013e27bc4b2409f813e25ac0af836b12c906a60d485a486d7106c20f8c8114fe24644128419082a1074552836b06f225b449a861512c62f642aa8c7f0a5e20fc601846a94ff107420d8947150e255a0afc09f12d62464412895d1906259420d841f1902106420a841d1726057c552896d0e6e185453f893512c60a44453855501be2ecc5748bb8990724644128947166e25b421f896499031ab44b14c7f98fa30c21c4c555124a0e221a4c813069120a6321860f1051159e2b38bcc98ef132c63b4c7d90260d2a36ac5550da931ee12c82bb18f3341c1978d0898ef00cc5518b5c95d7328c4b28c9919562baa59acd071a12096459a8ad698eb152c5284c538eba19f2628c72d04452f8619a82ba93ff185c63745c38d361a8415f45c18dc2170c28e89ff0b812c2e14a86e0813f027c4b448a5913e22944844a8d923a258a1b5c419082a107420f841b154a27bc1b5896c813f027c4b24a4d88a214ba04fc41b013e107c4b1891d0832107420a8aa512da14e44f7cba516151c5614a820b057d14e6356836b926a2aba08cc80b0e1503164f785a70a2a060a04fc969013e11c420e841b0a5e0dcc4b2409f86062f844b6882f0e2a105420f841b172620d452c821d0496046404f89630e5a08bc48e855510162a34405841b083211f44b18555123a107c10e872d082a107429c895d02f214b452686b70a2a1b3c59280c512ee0dac2974a8d8d5a24d450a8a8d0c2a0a445d9850f0346167c0dd86808d6f1adc35c870a8ecb1eb43b28a3697c310fc4b24237845208dc1114bdb9a0e0cac6844bc38e061c045214a8d843a1cb4546819312ba2934296851516491aae3558a5095b308a4561c239043d25861148ac292b725842d6447588ea11dc4bb485f924e24941e24715882a10645ef895b083a217c20d858912ba114c58989470e2a2424543ca8712d11c5638a885e92b7249c48c83c490bf258c42f8ba50836211c4b2485f8e3a1ad44a38555123a191c38c8969083a106c42f85b312b631423cfc48f153625b21f2c79f15b22bbc4ae8b030ba60f9242ec79f10b911be629846e96bb1e7c56c8b5c9293314c4a4481597c2314c40a4af58f3e2b6457a47cb98a61f2a4d0cc531341261e62989868ff72f843fd499597c226522edcbe10bb500b656c802c8c532b643cf862889832b643cf84c089972b6426542a395b21e7c151416b95b205aa1b3cad906cd00ce3cf8032893f1e7c56c849e92fb1e7c4be400b8f3e002c5e18bda86b3314c1ac45ad98a616b2639cbe119ad2f063cf8bc0977f1e7c5df4a3d97c233623e8c80b0a2a168236ac80b14790e361c686d4852706b426e82bf05261f42638c295176d31be39a8c6d8a3e2ec2635c295042129de1bc852e80731c0453b400f8072003a606c12912711b5636986d5124e3032634c12d0d9d2a1e1ba85b281bb0f2454383c501ba0f22574c72d0be111763cf8be115b2328c22e496f98a625bc5744c678c2e2a82632c00712ed318e28e86a10cbd2e6e2fc8b9a91bf20bc46f47298e52117a630c6170cfd317e094805498bb20bc4734c5b92362e1262cc8bf104a22aa4e4c7330d4e272262bc06b00b22d321bdc37b099d315628882be824f04c4093893898a7314c4b68dc51276371a629cdc50922371a4bdc79f178225ea43bcbeb10ed215e30b849110ae08ca54dc947105e243a2d4c5a513e216a2471c26515351b264b482b90a5e0dcc4b242118d92238c2d081a904212ede36782110da52ed64b38757188d1e7e5da86af176d0a3e65b879f197109f613e828f10161f52628c37512b9313e5a28d7282db191c46f416582da0592626c7bb0fb1267e190899f0645217656c869512be2c7c0808b5c853b090452c428f851e0a7442e4c4b92d20de41a7449795b2257458185d302d50a5e24b8ad884fb09f414b885c98932e5c6574c4792ce202c2aa8744988b1de43bd82b298870abc620c08f0631212e4b588bf1095125e24b83670ba62c1261fc967069614bc4068ba50c411f5e26e87d70fbe16fa61ec8d5103e22ba61dc64d0be50db64b4836d06ae0d2a619c087186528d64af8035146930e648e86ad066d22de19787fd116d30de29f83369597123c5654af78512123c57b4c3588be2fec6074c33866a218a488c065122111ae238846b0439244636d8ac6920f24444834bb9917a2ee2618c9670aaa30ba55ac13d0249117e55a845e8fb32ad43ec4499956a12624c2cab513090f7e55a83de87cb2ad41f2445d956a11725d3c96d126a2e9a617c967123a19f2488ca17122122de45b82ba8cbf191c39a868283471b4c367859f03460842237cd6b12da13146b9846f135a357c4c38d5b0cbe360a32ec9630aaa1972616c23f0435012e025892c985700ec0e5818498531cdc30a855d0de52d4e0488b52984f183c3be4c25908a308e4e78265057d01961918065063130862428491121d)))) (q (q (ReplayFast.packedGroup 6 0x15b610386fa8a4b08b441a86d70c96037a1c2c30319de25ac5208a4906a6259216aca7115520e7a13ec96d0c1a2da2085c4b11a15042658c8109021506564938c70832725b4417819312c606544b641f1928e20da0cac91d128e2cda0c9c96d105e064c4b1896912da257c5c981950326258c4b4896d0bd619e42c285871726257c4b1896d0bd61554405891d03e22594685837306060b542d98ac905961c2a0f8ca5904961554405896d1a1624d42e586ad04ca14943094195832a12c4685419592c606544b68d0b08c225920cac95d0aaa25b452c829d0496091430a891d126a1ab457d827d171e07c438180390ada037c1c281950b32165a33cc9631a1611844b2461390da183415f45cb94b2092c287852d0e5a087436b864b155914964b682910e9a184c3b4419392da20bc4b481930a4a258c357857d12da342c23089648a4b25744b18555101625b44af8525053a296412582451a160c0c1328615119e247450f893504fa2ecc518888d155915f625c84b1123a2422292c4b11a15099615c857c84bb258c48e824f103a097413287628327258c4b689690bd6342c0c9896508c30dcc53885b286d327f41b4419392be2e4c4b487c708c2056c4b1896d1a1617ac40585a30aaa064c11f822311d61cb42d486ad18e1064e4af8b9312d21f1c230815b12c61554355896d0bd6202c2d1891d126a064c4b1880b0b4625b449a8555123a25b433d867904fa2eca0c9c525188a22bc4648a59043a064c39687d1164a2852292c96d0d522fbc30985f505222b9415f44618e6e25b430a89631016168c230896d0c2a258c2aa86ab1016168c45183a50ea21d3401c891d0d5a24d43b187d513e6207412e852488c33244490891d126a2e9c29c846105160c0c2e5855d0e06226c4cf492192da185468289209a17247429c4d05926a0a42490c73712da185440585a317651f1e4b18a1f12d917ae25c8a1e8bd3258c2aa85e90bd624844b1477f8f8e1cb436945ef862219aa2f2c0390bca2a52208cd7b1afa17bc20984110efd30f645f8c3c9a0727a40c5892512d5062e4f4818b025a19823e9c7d312b933f65a8821c99832bbc5bc895f12ba2c0c2e98b5c85df058c0b382ef16a12ba61ba834c93c713146b9435386e60a941a942298452089a467c8cf12d10e7e0ed81d910360e7c17748738d522ba21e1c3c913c60f0a42ecaef16f23304019800510b90bbe17782828b9f21cc2e741a98352168206ec12b01b921f643f887c99f31cb411242e7891e25945aa80eb92ba02441ba848f12ca0a2458b8c43009a0adc17380ea99ef32ac6594cf5891e0ae44b28373197533c6405854b0cf933be15c881712c911ae235895c99d3251c5c9882511ae191a64ec375193933966838d0919c70cac199897693a7268c14b89d315dd0446088810e95530adc5544ce182f214fe41c853f18ea0f0266dcac70cfd33661e08cd7874a235a66ac3d307a20fec53d4cd398261262668c9690972333e1ba845110b515f62be85b2999b0ca418d4ccb82ce058c62148b7866a22da664c973055d2ea65d48bbe99832bbc5bc895f00662d7455d87b6997f058c55a4c4388a2310a4e3c825138d32f60438335063532ee1448451050a310a620c4bd17410c2e1858c40996b0cac45d4cb3998231ca35cc91d0d72242256fc2a515bd32b6252803299530d9c63a8b04994f25a41818817902e25a2652c041007e1e4215cc2b912d132866738cfa993f341c6848c7b06660cac0e24c9d811a0c62509c8af142622ca64dc03317a5325655e88b311920f12649c0330af532461b98964991b32dc65c80af0f4625e2645cd071a12096445b48cf86ea216a2d6c8cf0b5922de40188b685ab12244b484b106e6023c2d982d5063132262bd8c4c990f33046398ce6990b2bac6394c539232314a641c75d1095320628e868098ff037c23042e785ce315c18d4c7d973e2e8458f82db0b8531de6798be90c72304c24c8b9717ca2fec4c68caf181e331422f8a3d192e2654655881498d300143db4c0999e633b44b74c039232244a5eccc0f08bd2e160198bd317c929ee191806514f525be67f899d129e25c426689a7168a35cc6c187b912dd042e085897685070a0c134446188c22da25b6c08d01cd2ce628787928a7b14f44b4468b99d233ec66e868a95d3184c5b64991810e2642520c96b124a290250fc91d17d90d4e181835b06a51f4e04880e6841f0d6c45f8925143e1f4c2a68c45041d2b7615985658aca254a528c96b0eba22fc492866094130bc464749f5905e251c4998b3891231c0c56e474b8ea21d2a447c9630aa6082c1de48658fe20fa241bc91d1709106e53482be813f2824341407b80f610fc4b2407b92c6247420e841b12da01ec2298a870a7101ee04f895f0cba01ec4ae858712d216144b1891d0aaa107420d83490e15150e4b1872710ca14de4d982be883f155448e82948833251c604407b901601ea20ac53f14a10d261a489d718f901ee04f895f00f61c9c4b1407b813e257c4fa8419082a258c2aa838d123a219420e841b00f6259441b841f0836106420e8415154a25b441789f512c624742aa809f12be18dc5c985430a6e223c1b5851318e216aa03dc95d08a62a1c03d882f12da10fc4b24837813e257c32e87b5066220dc2014543813e257c4fa8963123a155443286371122) (q (ReplayFast.packedGroup 6 0x2efa1e6c0270c8d0b362588968807f0a241b98a7d00ca00fc166866b191e00cc4c68c970af630743dd8a3d0fb226541e687ed196516266618c7288cb33a401343d39726112c4ff823284232e4c41e839312d622fc5098cef0966191c46b4195804e258c2aa871d101608444b180270d6a25a4181810b090a258c0138ce912d6070c405871d0aaa257c5c9819512ba0dd448e8bdf0d9e1b4c1e983c7079211944648c2f18d61d442c686c916261404457421183e2247435a8b130d9e1b4c2d082110a121d5c67883c087a70f4c66a831d00062ee43ab87fd0fa9065640589630e3a15542c4852d148a064c2d48509032a251c5ef88050a7e1de464a4585854a205a29bc28b18850d4e25883528a4b0c0c25888ce88e70f040f844338db608ca1a1ca790a49070e41e839303e1026e07d896b072611d404d40bb91262fea013c9630216070c4af8969068607540e9802702ce1b544b589dd0b0e2592013c1c312c602ec0138555123a17c43968432868725a41a1837312c90d0e4af810b0386009c1a1896312d225940b18167091e0a242c38ccb0daa0e544b54343853a2eec2f8872d12c624742aa880b12ba05e4296850f050f258c14a86b704b614da013c9630216070c01386af03a625a42be89f9107a20bc4b582e7004e1abc05d896312d227e44b5820d0386074c0ea810b12ca12e45648584804f258c2aa810b0386123c05d891d12be2e4c4b484b909d611cc1a1864b02c6059c10188d708a220f467a84170ae2009c41c883d02c6059c22881790ed20f045fb85c90592024c1438b50804f2574048837507d230cc013434392c6042c05d81c3172625a425c847312d6257c55a8596850f2c44143834304d1161e247828906e6161c65d4597923a342c50c883d19c20b9a2c3c2b1188516161b98289091e161c02182c506e60a24275880b0aaa123c48e83e90e161adc35c8b67107a20bc0498b550b0a0c6a2c3ccbb072a310a2c2c03117c111de29f8a1888e713ac4128abd0d723112219c9630d5a2abc37186d285df2b7c4b441c392ca042c4b180bb123a1ab44b482ef0daa25ac2ba8d5b0aaa33742b681c3178e301c55789311a1636cc679895f1b16112c5c58d1b0866202c4d1829706ce32a45778b05155205e42c3845085df259408580bb05de070c239896b0aea356c4b18bc708962e2c48e86ad0ada2abc4988d0b1b66301c6c58585123a1ab44b48aaf1262342c6d98c071b16338439b8909128611dc4d1829709f2002457745858b0a11da2c3c2cb0e15161658283668adb250c461872b102111de68d8cf319ba10ca239c6d512c50f3e4af822d02b60a0404a42cd973e2e8458f81c7064e0cb445d403f92d610d41ad803f054a15c417682cc8387042c05d89630d5a25a44fc896b1ab6128c25c857d022e2f1c603889317ba342c6d983cf177e2f445a58c0f08be346c66e8b7907160eb45e08bd517d22ffc6098499173215d44bd897f07be130c6b68cf312be362c4b28ca3089632bc5c5898915e633842ed8a3d160a3024675836718e633fc2528aeb133a1f644b887bb129215ec5a28033099a2e7c5d08d130386327a1e7cbbd06ce3384582439f8dc21da42d342ef8176258c48e86ad155e24c46858db3021620f4484894312d20e7c182830112be2d4466e89630d5a20f44b4857d1a360f3c6bd8bc7180e33cc6c586d512d6356c1cb82ef13b90e7e4b180bb0d5a20f448e890912d215f44a1810b178e301c55789311a1630e46d98d8b12ca346c4b483cf1af60f6c679844b06e62e2c36a896b1ab60e5c2978ac9193a33744d1843285df257c4b2844b1592274c5c58432846f268c14b8ab715dd02ee085896312be25a405d823707261b544b5423792ca0a2411b40bb92d2042c4af80bb12c903961ba80e5063102ee181848512c62e4c144844b06e629f403283190176024c4b185550d5605e44058737123a0fa433e82950a2e1c2c4018751057e183c28e8bb08177257464e80bb07261b544b540bb889210e425883030daa25ac2398a7116be0e7c17780bb0086258436d852488e71b544b58555090a11cc48e8a5908fa11dc1f4823b1969149623a83c689cf2c6c0838b18898f02ec566443399462de41c583ad12f62f045ea897f07be224c5ee8be917fe304c24c84c31ada2ef42528bbf17a22d2c607845f173232bc4c48af30bb628f43e58ceb18e633fc575899d0fb225c43dd89a10af62d1401984cd17422aec34e8d12879b25ac6ad8575181108de2428303175a2574258891d0e9e10e4224837314fa0c2c18c80930962075c2aa880b0daa05e41f4896b0d6e0cac26d84750e1608dc1658ac905dd0f1e4b583cd13620f1a1c2c1c505750b562a9880307d109f65648ca68217042c4a3827c846b10cc23b835f046a131a13ec96d143e258a06ec96b01f203ec06e84d68327158c4a9410b92da20bc4b186ad12be258c4b689690326042c116827d0be2058c0b3845112ca29bc40b80d304da2b2213ec9631726257c4b689690326042c685830319de08b416a873712c625b44b481931726257c0858d0b04fa1494230896484fb258c4b68b9310da25b430a893504f90b564ae838504962964273864b187a25ac16a8964870b25b44af8d0b12ba18541c2858505aa25921c2cd0b101625ac1c28b810e0615b22c2c96d0a4a24d437c870304f9) (ReplayFast.packedGroup 6 0x257c63181630771026e4ae809b0d53021c07746598cb20fa22fac9630e021aa42fa86d090e721cc4b148cf8e621a9c3f3407d92be31ec64f807c9137206c41a4865856617e43b7410982122c6a310c55310c90f4e56982990c410cbe0a783d286570cbc195485582d22eea340c8550d01223e5cc8cae8bdf17bc34648738aaa1c7412d47e78c121c043f34829800e25e2017cb1b005e2c62411cca312ca326407c8cab191e0bc465948118126157a3ddc95d0f75132630a8290893b1274264430b89120c2a402c7d119fd152e2a5867c8fcf1bec5008a4e8d332d2c5ec46978d2e1a644bc47dd9016142459d44e189f2259455484e08d6317044b1438992c61ac438e83888fb30d9c25247d1998a1b3a186c30d061e33f23e5c6a718310e164b18bc711263222195c33506560e123e3cc8f01f11eee04680ee81bb03744b547a98daa25ba1a1c34312d51e3e6808d12871f0d5c1c7478d807601b23c5ca8f1965071e5cf81c7174103e63f6858919461fd204dc0f501f203dc04d45678b1a159a3b6c4b112d11d966208b9e8b872e7c2e18ba08b6725a41b985b28e9b0c34142426584ca25a2230c969138a118220ac149025e1052395c71f1371130e4c284c287bf0f7c261445b930a116a25fc3df08b50d661ac84be893b0d6424e4729947a265236aca3d19d91b3e51e8cea875f0ebc5e043ad875a2f0224ccc1509311ade5d58bbe8d57124449d896c8a870a542a142938526259a173c2e712d909f613e89688d17285c35b4679911e259a2accbf70ab116162c2896885ab0b544b3466198a6259a32fcb6d12b918460b08c0a8a4b054c5b741df8d5e077a22fc72b08bd12862928968846b128411a460d904621ca2f5c6a91051172e2a486aa8b831b544b345bf91922f9a27fc4ff12d90f0e3d98a3681871a2c4b3400f82ce003a060c0c101860f0c4b544758f3a1e6c54a440b8a02311445640dd81f203ec55c80dd08ea102c1e340ed92ba2ae407645a792ba03dc59f44fb8a36294a169c2cf05a621a2108c59f18161e2a0beccb7197205f41088d8288cb1ccc2df42cd89620b34113440d881a102c15d445f901e23a2208c7310d4e1c6207ec0fd12da009c4fa896287ab2fec39443d392ba05442e043a992d622fc3ae866085af1e5c510878e859b12c40ec8a7109c221a2127c2d705b2039a093c80b1186049a108c7a90821065612081d714b1049e39588e881fb009c4af80fd024e25b44b483750eca20bc18184b1006213e430a8ba70b661f9c4b28a7114b2092c2af86a312022d3a093cb7312c503f65c980fd12c5042e5fb8c1e81fb25740bc896d0eca20bc499891d0aaa12ec159861110b21f741f44031896200c2070c0fd01e100c60eb829c804f042c013844b12c9009e085802705122592013cb9312c6042c0138969032a08440f8883d19d225ac07083050602049c4ae883b00620c04182894712c61ad4049808712ca257c5a8822d0c8e25ac55482af0252015446488ad188a15342c685c88063009c398896901c20c044af8305032a2e4c108896303e233a44b5812712ba0f4c4b480e10602257c1828b51032a08b45c9810b004e08444b181f119d225ac4eb812712ba191c41d882f107a1ad448e8337128e04a4018854d188a22b446483a880630fa465e8031049e1b6c16682ba87a711445548964875301541e4843707aa080409242cd82620faa093c96312be08b45a88193024d093e4af8003007619644f4824f1539049e4d286471076251c4af8c45078222b4162851f11920abc50681290082060a070c10b01c2112c4b240e182160384144896481c325944b1802704221ad4085891d066e25a40ca8ce912d603845c98647128e33bc456812712ba0dd40328c9d119207c441e895f12d608b440b8ac902c6317a0e5ccdd08bd049e677896512c61ad40f889a512be20e44648647123a2abc417883d066e2e4c1b980650632024c4a983c118de147c1e983a90cbe1b6c02081cb09f604b436f85550da1038608580e105122592070c9650216009c1088ce912c607c441e895f1726191c4a38969032a20ec16686b5123a0cdc4ae831d06ea01945d687310632024c28b80e1115a232464e896b12be08b410b8aa900aa04a45648cc881c325741ba8117123a0ae46228973069e25942a683e905aa038421c832f06661ff455c82bf00060aec10b82090426049c58442cd804e042c1088963032a25a410b89470d6a07c441c883b0c8e2474674896b107a0cdc4af8b93032631141e088ad18de147c4648ac70cbe2594615837319a9084601389630d6a042c108844b12c908464b482cd12ba042c181821115ee2592108c10b08ca009c4b4830304222e4c323894712c60b344ae88d711ea12c44b5873115c6169c14489648b4f1cc44a3864711ae23d448e83750606121418e831901261bcc37b89110e06000c15f87570ffa1884406834c8b2f2f6c63288748773257c1d983b9030f06244c58186879b010453242cd92c6009c4b482cd079a15545c985968b330dcc19d4597860633bc4b18193128e1db446b83c1134a147c1d4878d0f1230ba22fcd1b16f20e2c1d6897b17822f544bf889317ba2fa45ff89851ab625ac60984990986263c2ed899712e226845a284cd1a2633fc6758a3d198a32bc5cb8b99191e117c1ad8c0f15d22d2c4d18bd1177a))) (q (q (ReplayFast.packedGroup 6 0x16146478ca306b10b3e662872881bb00cc06e844b12c9037616780fd0066259422280dc86df3134449896282fb35ac0be896c859f0b3c3d987b5074905f607c87f50daa33fc4ce894f12e213342378b450bb235cc06189ad0ff605f44c34359889e356c4b58bc717a2258c4498d1b12d2056c60382d314de2b6465b835706be072463b434392d20dcc42d42cf859e258a07ec07b01f90b3e5b986ad123a097c013429392c618a44498c4c850713545d44007991a001c17c403380661ab44b1409b896a25a2019c03312da237404d87310c8e037e4b6882f01bd08d637882930df1085e2308a58840b0ac4141409b840a026c4b4803312da24d45d2861512be258c03d8b93007e20bc648881d052214bc15c8965115e30f415b82d9119225ac10b824b0e6e296413c865f049e02a4564809300de1bd411a83c881bf25b449a86150abe2bec06f829383fa0d6211ac70310f9085e30a80df1765081604d87b30f6a0e920e5c75d101622fc45787910a121b920c1c05f063105fe4b4835706de0d3206bcd090666165a019c9650396259404d8969087e1ed422687b30066251c66c89ef05b204cc20588c90d7a1cc432282170a3e05fc38c872d046a2e94537896906e6033c06b8bdf080a08140c142358fba258a10bc43f0f6a11343d9894719b21dec32289e483f719ac16d868c839700cc04d87b50f66191421f8947089a3364099840b1192335c41e8ce912d20dcc10b820903f61dec0bc89e517be014c13c8054834b0d5c53c403380661ab44b1417b86b6298a0a3c8051a2500ce04d844d006601ec06e41178496296206ec7b50f66240c47f8cd681831ff45da4033806625ac04d89690f661ed4226807b074a209445f80dd09722c02019c09b089a01ec01983db07b225a41cb883d0f6a1ecc1d287ad174a235c47784b912ca0dcc4f783191592024c046895d0e6e05e429d86f0807f24d45b54033813625a406084b90946045c03d8d8b0f6a1ecc1d281470f5a2e946d98c07089a2de41c58b8b172a235c66c882f058a05e43bd8d6d160a15dc1b388c9094a1adc4b28ca308722f745bc838b075a2f5c5f48639001625fc66984c312be15c44b4895d06ea2c146ad857519e6346c4b18bc711262f445a58bd9173232bc4c48af30e521ea4411830f10ba00fc23f83d100662ae41e48c4b02520ac416c87bb055d00ce4af803310ba071c1ab88ba818301ec6c5809b0f6a1ecc1d2814712d22e94226896506e627bc42d82b9056e0ac416c82cf191e15dc6518cb71192257c2b8857501361eb46798969174a36cc0bd83d701820f2412587370252197c157417b980e2f745bc838b075a002c4b18893130212fc4c78bc717aa2fa45ff8cd3172e32bc66287291ab6346c4b48b8b172a35b440a8cab192e2f645a58bd117521adc55d84a5166a0a5c0e58aee828f026c3d987b5089a01ec4128963074a17ac1df40dd92d222fc2bb8965057227ba060ca550469026e04d807b01f9026e226834300f6026c46480c10c8e251c2df861f1076159c20540c182f6051c4b1895f12d2026c1f086b110161db41a1844d0aaa037423880c112c903761168937106a286c52c8afd082e092c18682b909c215843f3852f12ba290c1bf80dc828f026c1f086b1034a1db41a18969089a051c2308964828f258c4af8965071a051c4af896b086a24dc52c824b0ac21f9c2aa891d1016087439686d304ca2f0c149850f13b505ee3568962828f2964125817b0c96105c5a8830d0ef21dec16484f9028e0aca06ec51d0aad030606080dc87c30d0c5b98962828f183c0a3409b8686026c0d28b7312c50696358856a81370d0c546896307c6346c1f086b11ab60d0c445895f12c6224c5ee8b7907160eb45e38bd517d22ffc5c58b9512d2026c5778297094a1adc5e88b4b0932301c5ec8b9900162604261807b0eda328c657898915e61ca4546896519ba1b3c4cc897112d615d440585550c2218842e18033061e208c6738d011a2613345a289a903b61d444e68d8b089a06946088d731b061ee42fe849d0b5a134c6bf8d711abe176468788090b660f9416784a0834b258c35683c707921aec2338463025a1cb452c8ac70ec6087412586a317622f0c32581a487c7191c4a383e31415128665b87fa87cb1fd41f284a1191d0f8e38e8b1308210f861a18b7312c50f164b28ca305e233da1dfcc450ecd0ee626e869f10990e36158874c870b22cc2bb864907810d6640e829114960afa1a1c07b004d0c3e5ee838485bb32ac643423587c6157c1f08aaa83b7202c61841ab8aba1bea091c359077d03764b583930e9a10e4224895f046a076c40d8b511532037416e834302462f3a04dc6b100f603f404d876d12ca03042d940dd92be08b410f889b01422b82060c95f045a25ac4b18393057229c4110824b061a1ab4004409b8eda026c15c8ca712c9026e3b6809b194e259204dc96501362b2418782c9054a0b644ea807b01fa10e4224802712be1ac44b5839312c6233c323823517261db4537880d018206ac4ae80dd0f7506ae398875b0a3a1d0c34181ab0f2e1d440db8a0e8183258c35384df13f62f0c38e838c813701ec013895f0d6225ac07e8b930eda04a406089650892275416c896b0726257c0948963119e217c04d882d06060d3204dc4df12d60e4c4af81290792000c36d83c50136) (ReplayFast.packedGroup 6 0x1ac20c2c2bb12b200ec0c244c9899225b2411ca6d107d138e24284e29037007c0108965054e0bb413f843f132507f637c81fd0de120563ae87c903b5202609d84fe8f9320243d987b5104a20544c188fd0f9120563d987c90ef62fda404c09b174a211c4b2480594761c9c2aa8a0308e120064af851314091fee28e869109b11f9e4af8c5509351d2e3d689668b07154c2c1437b90621d2a01bc24b048a2ab2008c0370021047e090811f11760dea3eec16717751f2e41287ca8937257c31b862b09351b4e4b1891d0aaa1b4a3e9c2410fa51f561258731043d07660ec8c0c8f97246c3b14381870212a23d5c969056a16ca0c6c1b1025606323d4c30317c51e864b2837d05122fd2243c96d090e0e4c5aa479d96a220d23bbc8250eed1e6e49b87ad104a300a3ccc28906fa0c923cbc617027e1bc23c0c48f18851dfe1e8895e8d531aa43cc45c992be04ac0d881868ab70cc441b45458a8a156c2e445e592da0a2443d415f852e057a2d2caf516ba257a29dc2890b4911b6240846d108e2592233c72d0e3a08721d7c3af173e0eb41c58b7916ee26fc5d0436392ce20341b143e586b614ea107c20f12cd0b363c087570f060f92151c2cd12d1004600885e4826704cc23340bb854602ea3baca5712bd0c364ec830c8d671ad435946638296198a32fc65f12d5155e15a855683b7076c4b3476d8e661f2a3a5c7ab0e951d9e3d689f48ec7243c51389088933092c24c415d856e05722b6c9170ad9159e3d785668acb1ebc2b2401b8036005c250401d8042007425045a5891e0c6a062c5a50e5a0312316cac50c591d3615882b7158a0ac45648b5115691c7e46386370aed0b7e412862080570ba401582de8dfb209462d46e592d6208448d8a288db32d9415f46d18eea1ffa30ccb931161057e0af86188d771cb438f82208d67251c58343ed92da247c4db83ec8d4712d442a466392be1cec4638662847b27dc11e46058c0a25b2088c9631236272a087c6a312c504360878111021a1b6a331c5f70cc51ac64b484b50d6109e64ae837900a209e2226c391096a0ad422646b1856a18e2354c9f10f291a8e2a788bc8d3f0904562821a8ccf0afc3618b3887b32594225805107b22fd232fc60112362122322c63d15a918e653b89688c4322fc39c46199716257c5bb86951959183660283e68c0b20cc46a8618890312b44b4433392da120415d40bb81762f62195cb2f12c50746199832a81eb257407a86a8839f07440e7409987ce247c04c8a7a8bfb28bc47182be87b3274417043cb87b21e6c1e5447592c61b4c23a8bb88b431cb411685a08bcb2c345bd45c397a22fac31c444180a611022dfc55510161f522dec48f064916b62288aca8313232446381888b2f2594144837317ea0234564456b86e6158614480648abb320c4b545578572316224fc32910c502ee14b83dd172a2ea45e9849f0176258a216c95f0c6610b22a8c6b30b9109564ae83791835081e3998254836b0eac1f4418b92be06d401d818a83eb07d410383e88a7720341e944e18ff2338c400882881af035c68344df92ba03d44c84187830e257a26ec80b0049134e2a8847085f70bec47c44a1963e257c34a4499812616f40734491894612ac4bb4463926a157437e423d92c6246c368410384822b1452c404592ba1b6c53c8045047a040c202442f885e2a9a226c42b154d103600b8019003621421e8c3d1056a25a21ecca950f3a0f2a1e8c947081a258c1e8883d106e0f644b443d1881a258c4a383d107ae11321e8c3d112da10344b18463128e111451d849112c60f444a389c889232574028824506fa11341db849106b225744b68279080a03dc26b84818db609fc48f43d1881a258c4a383d1162620da238c80b0a26167a027c3730092013c2288a7a88df144c33242ff85fe1e82233c4e517dd118e4b1896b0e361554302444d81360c3a102c3010409105e2ed8996881b25a42568ca6881708e453943e58c5619921f1c6910ccd0f8648e84de87b7232c300850287b3026c4f743d78d6a24740be43d192d2026c4f743c982e612d421043bf86f225a21dbc6b5170d0e361db891e86130c2456e4113826a06ba036c11300d90dee240837a816302ac05882ea810b257407a808486b325b409a83fb04650c3e5d2881682fb24345158908820f2fec24c40dd96362c6408380dc82131c0c36c40dd820210340844033972603740be8033061e03f2148c58f0fb90a0e14b828281fb1ed43d98501052100ce01980fd089625921a1c94716c10c3e019844512c905f65c980dd0066258c48e817d12da112c4b2417d8d7a24d454d40dd80660374225896481bb00cc0be80dd01fa259422282908543240c47f88a88523240c47f88d6834300640d042379446311a0d0c017003602520bec96912da258c356803f12c603f43da896d01ba00cc1c6896300661ab407e87b5144a25b449a8db301ba20bc4878945128605f4019844512c905f60be860d077d05f66c5896d105e301c4b1889317ba2de41c583ad178e2f545f48bff19a6257c0dc823709aa2ea45e88b4b17b22e64005898109861ab43d68cf3144a2e9468d8969126a35ac0ad8d5b12ca0d642aa8343191e202c64b8c1d196226243948ca302fa0c3c66081a10c2a13e4148881d0efe22842bb82a10bc90e364b588210c1a0efc222896486b3)) (q (ReplayFast.packedGroup 6 0x2740d8892912be214c18b40a588960c0418281df161a014412281af12ce0c0c011896b1232209418389f9155e086c10f8963014a0adc054855d10a6120a052c0a504a2112c144805106fa0bac29e805b018e045429c80ad057624dc07f43179182197a160c301060a2c3412283070606086c25c8a188047077c4b38303060e0b044b1891d062e04d401143178a722f12160c2c106020c140ef8b0d048a259c18183070d560c5c25c890712c50c5e10d86af12c6247419b42c183be112c41e882f09e2008c5e2805106fa0c5c54b8967060e05e429f402388960a24182805106fa04ec01181e195920baa0efc1df12ce0c0c18381e10606251c4b38307107a20bc24186ab076e258a0f0c1f112c5077e18280510c61008e09d830308a22b2409f824516fa05c401184b9017a14f2011c13b08a22b245be8023048a0b14181830708960a24028837d03be259c48e896283bf286441e83c1107220bc3608c3706662984043831b18ae03ca05ec2c1017a12e429e821b043e035408a81df06c60d940f04297852e2ea435b89c109492496122821a80db256403682ba9207240c4b1491797522b3c1b34905811e2b22481c6ad007e259a47bc96d087e0fb246dc959064e0cb40d947ef80a219fa298c0530a610ee63f7869707711fde3fb862a90031c9c400445580a21152465c7310de10e8e1d1896c823304644b3436786ce2ea435b89c10fb121562638b950d6e23f45bc87d8846f08dc4b3428392be2ddc34a8282846f1d7449282370b8114964be852487bf16943cf897f05420f7a016c4c700591b3e66386ce8dab331c36a4729998e1ca2427ccc50da920a65cc88ca90472e646584821972e232a3facb9719611f4e5fe8bd8875f0ebc5ea47c1875e2f5a005c3af00150eb61d68bd48f3f0eb45eb45a5875a002a2b7c5a50add15ee2d2857a89ab16945e94297852e13521eec29707b90d9e1b384d48eff31fc4b6466d82a619b210bcbf7042d0c764cf831c8d7f236c4c4418582b60612166c2cd12bd18c64da8965087604ec56444cf8962133a08fcb51109d046e08d811e81fb122407e43a18c6225ea1c0c2b5122d0aa6124838083b30e840ec41598fa62572008c2a9002104ce35f8132824b0564092441d857210723b6c7b5130d0dee3bc837a8cc705043314709829e1c22336c62b0bf619b23a7c3310af91d1e25c89688dfb251c37e470d8aaa30ba292c97f0a491b965d2817a8cd32e940f88966882b05e420a870a8cbb269420c43df99a60f7a292c74707bd140641e882504dd131e1b383dc874704fc5e242a197ba224c42f421787821fd20e0c633096211cc1e0897b066106fe64f81bf0382339207ec6ab0f3d03a615080e910522592074c0e90cba259407e89690962085a07ec7ad12d20a844ae88f7120a23fc3da87b3174a03f45c988d512ca0dd44b6848515ee0a2418c80930e621bc430b860f07461b92074c9650542257412287ad12d212c454382b9174a0dd41a682410496240c48288ff0f6a1ecc414846119ae0b7c1d280df12d6121453e83930a4a0b8c07484c687470e4c1d1885512d50a864b187b511fe0a843d985010ed90a861508969096225943d542a18cd225a432e88f7120a23fc3d687b50f662e941d2870d090a0a844b484b104c90a86150896506e615ac14483190e9e259414483731726121416584b107260b8c30786db005629c45648b6310e11d3e16f896a8e1b0e9446f896c8cd30cc40bc4125827604922d0c80b0a121682195c9630aaa0caa260c7c10f86210a1b7c4c106dd19764af87b30f6a23fc481896509022b9c32e8c44883b2e4c20e8576899f0c0c3a7444f8cd2257a0b2c42b02ca10821c1ca3f0efd09461288383089d05ee0bd8968890325a41818481108d123624684ce810b2574120808488cb25740db84648dcb121438645258606138a1c6c96b1236208437282bf143a1492134c38d04d1166e3558485121501ae4ae809106fa166c035853a8feb0acc2fb88228b13162465187f481bf25b446a80de931b20b418c498b889610ea2fac5f5057d262645582b90875261e3608c74930b25b409b83fb07d5213e5628ab5055d1a06427868093072e4c029843a92f7183c276497385720d3a384c1610e1125be68387f91a110ca63d683b681ff021c19480f3063603fc23f89769293202c435493b99462594465898f14122e5a490c02b169a0ba248bc2b90c4110ee4b28373087510563da841482071f7408144f782b613da3b0c92b0ec12446059802712cd0c76190831d01261aac37848fd97161a5445947478b86334a130cc230e8d095e13082570d0923d64098a6e845308ec114415f82be15ea471ca7b123d23765cd896a84ff25b413f83f907d9232e4c48ca3195d129614b84a4917b0ed41dd8186815702ac059832287630ec451a48b3972a2ea2458c2b51137251c0b6c82f02d9222e25a8452834b0d7c0d2487d92ba0dd45a946e78d061b9c342486b8a262e32419c2a71065217e5f48bfe90bb00ac53d446f918e11ba317c6090c5d21562808c4518b1212e2aa85aa8d7b1af4610481f92d6207c43582bf0eb2212a428c303060e259c4a389c6909b1d64354444f889e133a424cc4505bd13d640584f4907f1dd415f483388522a921f7c10107de31a425048318a122e22416c28b05122e9a414c95d174a) (ReplayFast.packedGroup 6 0x5c00c82c0899f1ad426740c381861762294c1010bdd060e0c18ac883571c0c0d545278a9a1ebc1f44515908a273c2fe450d93162592272c58919cd13665ca8916899f251c3e544cb85962b22256c893020d039e4ae83791592017c07343e192ce1eb41f0449b858232ca147ccb3190a0a3c24d435986b20cca1f7c88f08590ece64b83b28747326c1f784d4820b25b424783a2808b257436d81050089115e22b8c5c89371edc1494457928e03a450f43b39046077a070c51312ba202c51d83b301c1035664980d487b32594144837d07b10e360a7815302c20e3220fcb93087e107a223c8c908561ce2056cb8b0416132c056444584161102221c73d01d2244a220cb8b16062bbc2e984cb05c910b63e88af10d9d10a62888468884333cc67d43e187c2259a20fc64711510ffe1508bc90b850f564af8949107d0f2664b87f486d7257c463836a87671c74425439d80a61fba1cdc969095a1eaa1ccc95d048a2ca20fcc59f03f22d5a1c1c6d312cd0d962f0854f0b3d05264af871b085904e609c81490296249c31181188657258c35a832a86c732643f6421b84961ccc10d434798a2043a19dc3d102ba257a18bc57b192604043b2431590161982172c95d16060ffc05640c399e6030a16dc4850ac10b06335896484d306d4394425192da0fec128425f852e23f45bc4251826e24a2105cb8b10a9077e36781b5994632aa0d8c2e513aa0b8208ac95d06f2169a025c04b12d101364ae804d08ad03561ea84928097258c25a82b501aa259c1a489ef00ce012c4af882f02d204541b986b5123a1f340d884b500ce20bc06a8967056a27bc18181f083630d1c484807b0151035625a804b12be05a415a86a301aa24544ae85f10e5a258c4b389ef06921554296817d92c6259c2aa891d0a1e142414341778a1204620b2c9670f6a152a06ac0d512ba1abc025895f0d4612d40b485f10e5a258c25a82b512ce1b4c48e855513de0d2412d852d0a1e1c5206ac9630096257c3518169096a0ad42f8872d01aa0594026892d0a2a2c84296855512cd035615a87a70d3d012e08a84b5009603544b382b5084201ec4f783490f9a258a06ac9e7096a0dcc15a852e80970ad402584b513de0e6441e896303e2259a025c39b036209b40bb84b5056a019c4b3817d11c206d402588d5102627bc06a824b0416077c20f8962841718dc22141df8be20364396806712ce077c31b87fa83bf0afc18a8515125a014c4b1891d0416180c329865109b103564b389630aaa12d41cd81b104da05dc10d86af12ce0ad44f78963123a06d440985f10e5a26cc0be829504b60afc39680d90a1a14b2025c813096a0ad45bd83d10be2258c39680d5009506d625a82b50a7906c615a84b50a7a034c0be8813075614a4289852c82fb0e7425a8373056a0594228852e82cb0dcc4ae8091009a28ca09fc2b5088a0f2208ac4b506e60ad408a89e70a5d045608a806712ba0dcc0488a33009a21f4215895f056a12d44b389ef12c6247435684b506e60ad41a585b30a5e1e9c0be84510d3e1dac38b80cd14750456215895f13c212d41b982b5069614bc3d389e712ce04541c1862d0be22dec4b180d51009045615a8373096a259c29789e7060e16cc1a588130f4e10ac4af88c900ce235408a86af158a258c162891d0cf204fc215895f12ce019c2ce891d11aa0c1c464854d09ca0acc12f8165114a151a0b2c95f0da21f9a09fc295027e17c4396825b0fcd04fe39a86330ffd045625a8373056a14bc4f3806711aa0c14183834b10261e9c215895f13c2258c08a813f08560ad41b984b512ce258c48e84290a5e279c183834b102616cc46485530a9a05944b182b506e612d44b3852f00ce0c1c2d9894707ad059610d824b02ca10ac4af80670b3a259c48e88d50a160acc0d882b506e612d4214852f060e0d2c40988c90ef229a20d8c6370ffd059629386c5114a24fc24d413f827e259c4b1891d029a19e410582870d6a1b34162851f0c6a086c09682af0496318449c413f896a0ad41b9852f13ce03fc03388d512ce0c1c1a588130856257c4b1891d052a18dc3ff41158e5a1c6c10e40ff84961cd410d406792da0a2421f80ff072223dc03386db12d20dcc01540ff856a25a2063c33b036902f602382ea80cf02244b6848f07222a8430b83a3051210fc2f2896712d20dcc05e80690a760c9422884b512d20dcc15a806701fe0a240348325060a0c043d883ab018e0b6c1c8843f02ca257c1a5880d0c2218ac39b844681ff257449140bd92da25a40638373011210fc1c885e5017a257451986b1009a1142063c637089a257a05ec96906e60ad44b3896d018e25a41b9896d056a123c1d1844112ce0e445508617051223dc21f89470e6a19fc44b84b5017a27bc41b8962818f113425a826d12be1e9c4b484b502ee17c41a580d9100a258a05ec4b5011225b41c8848f0606133c2de83b304d201a4210826d02ed02b664d8aa309a902a62578399084102963208c26813b0ae432240238606008c4b68967060e258c48e85388097155428a852c8047259c1818307060a0c04028837d0512112c0ef8245161a008c4b5882512320b04357895713f2027409f813b15921144175853d017a012a04ec1df048a0c041828b0d12ce008c4b583070606209448c82c10d5e258c557833708960a2402881af014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd4068413f897212d42be85031155020e65180cd010605cc0068c8f180e2ddc1c5896511ca2f744498527097e03644b38b7319e625b422584f1051222042ba8d6d12be20546ad8d1b19ba109c1228247160604fc1b38d8b0f3e0a8466988210bb610b434c8bc717a1109e066837319ba346c0b98c0716ee0e2c5ee88930a4e12fc06c86ad0aea24744af821f178e125455f83ad0d1a2cd4150898f19a6176c62489970fa225c454984cd189e18d46c5843d027f04fc15a836d084d143615b84508a0718fc31d83308983362c31a4421918e13021adc95f0e4e08da115c6ad11262f746478bd10d32325c1d98999192631343e38ce70f1e133426889a70952048c23787b91b06313c4f18d5b163a1f2c210400d86b608ac4178967123a25941b9800d054a1ab41a784df92da0c1c22883370c05126e4ae837509bd08ae4b28967041b24740bd82ef097215820cccd5f093a188c2bc862c832f231c622873882e708ac5614171992e151c2a5864c81a31f4406840f392ba135c59440d1932e194a041c17102de25a4228808305721dec3bc8cef17ee259448184b912da0a2428689670332247419b8c2110760cc2041c95f118e140c4af88c702ea05cc2bb8b9302de05c44b4845112ca0dcc0bd80d1120612e4106896d09e22a2c144883b0d5a259c48e80f30592020c1e0850b14ca0bfc1708049032e175a079c96d051225a41b9816f02e211445868ac9040a14341a7875f03322034542833681a32594066816f02e225a42288a6f102e2b2407981d500f2034436b40f381b2257c4b4816f02e211444b2817b14de23d44b38bc7102a356c48e8cdd191e231c0ba81730aee2e4c68d8b7716e603cc417840f11a614e43b883310a16210c53287c3093503ce0668c0707160eb426a84bf0542334c49d85db19460dcc0b98d8b137a05bc06c896d1ada13c42ba842d0d322f441b38b03019e165c079450392d61804412850312cd126e1e58bca81e70144079442d989233cc2168c970a8e32ac4b88635189e1334549849b0a951a9e25486a68d8b11bc091407d9a0e342403e88030f7a0c442e488c90531036606c84b112d103664b280cd12d2329c1818a710dae036453746c199ca0d5443a46b7884a0afa1e9cd8b0f710dc66848ad70f7e2d2216ecca305b9081e4af88c714d21cb455f82bf07a6081c3a8873a81f725741b880fb0b8d06660cb819907cd194e4b8865280db0aec024806c8227256408982ba8ca312a432846a78c5a048a34fccfb029a321a31ec367159e00b231ac9ab0c79164e6af84c50b2615e425486348ca72a4c329469788de127233cc9ab0b4a15d46b5466d963a1ee46af85788cd7357c2c9465f8ade33ec4b885650ca7269c26684a9189e19460918d830c59193e549864d92e21334320c9a7189e18f62548d830c6b1274316c7b908dd131626289a88c4713146ba45a5968a26a22c9cb451ae915be67f899a8acb33fc68a45278b4a2602005c00b130114664be898089ab16944bf44af801625fa254cdb30fd111be6d9895a869b204c25c834c87731fac1dc417d93e205f20b0c1610cd906160c2895e887b10f4254446d895e1eaa0d7c1af12d10e8e1b383a2888b149c4b34315862a259a08ec3911065046e08e811a888311144ae43ef888225720ecc3390add00460b181d8801b00340084133828204ca1c4c3ef12c90ce614b84d4846f11bc4af40cd813a03345b98966819b033404e876712cd081e4638338819b033411b896b020a2592066c969096225a4181809d019a259c4b288f50d4e081c2b28947068621841f085930a3214143bd8a0c86b325b42258358819b2594066402d805a2ea211bc23701390cee52d829a813b188c04e846d12d212d44b38389074e0cec4b24389813a188c2368391071225aa236c967013a188c236883d12da251c4734623813a188c316896512d20ad41b988510a5d18b604e84b512d10e264b385c105220e2419846238c46259a254c48b0951115604684548c47188c04e83d112c9188e04e896912d6257c215813f12c9186e3638a7e8937096424d44638072118a19dc96906761144423461191de1742301c13b09050a8e64e82ae819b25a41818373096221a415b82b114de25741cc8255048a03340468b0d054517f614487808a9733cc2a5406d85ee01b22ecc8270c35152e4a781b519fd151e679899b19fe14a666e83b28993235426441b5836a1b520f0c73f12de078222bcb1b0bce2c62147cbdd190a32cc147829302a614a20f0c6970d3906be1ba834c81c30c0c18383d6813b251c04e845712cd02e64b683971011027605c89650d6a259c48e872b12d22574028824501c2251c4b6863d0e562574028854712d6008c1b9828908962c4c04e84431842171c1758a5f178a04d462b40b9928e02e422b8966817302e44a3871d162616f205cc967123a25944b4837312da0a24225895f0d6a251c2b084431842297c032815b01721ad44a3873318321934327854a81732574028824501720a24225813502760dcc4ae85c700a2327462b81e0817306bc49480b912b116f63238410828f07ec0a345a792da0e4c4334589993a27722b0c303060e28621e2cc990789152e4b3891d0aaa0cc40c981188a8f230441286be80432fcc3848bf0803f008400f82c0829b05340a7868c8a7f05540b0868c8033) (q (ReplayFast.packedGroup 6 0x10942da835080af0d5c1af824704960dcc0ae86ad045a056c2258289034a015c049805f175e1e5c4ee870707e6055c23f80950316102a02bc289048e056c431831911b611fc20584310b920bcc0c2404f96e633cc31a89e3163a0b7467d404992ca03644b3812b013625b44b280d912ce2dcc0278bc5026a04ec144844b019a0034116896902ba0dcc22880650632012441e888106b20a0402b803b07ea01b402e835f08162b041a0802a80bb25a4537834f094612ac564810d00ba036a024c96501b2259c5b9896d009e2f1409d800d12d2057422880cd05120dcc18c80650646113409a812b123a08b40ad8a190f6a1ecc02489dd00be20d411284a3031e066c07d831f065a0c9c0c1840a8093259c06c891d025628640278b7312ca25a41b9896d05122f1409d800d02ba1144032817b026a185c22586ad045a056c1ac83cf09d2012204dc96b104a271c5d287b50eba22fc46e88490136211a07dc8c70e761afa027c96d0aea04ac06c896716e633cc48e89651ada1ab44498bdd019a003460386ab18420cdc3bb883910762e946ad89691a3611340bd8d8b191e013c12c8bc70a3212fc07d87b5188a0cc448e86ad118e0d7439d850b0842299445683bd0796236207dcb7904720e2c5e8879f10ee1a646698829192e208c134899712e2269c254812308de1ee46c18c4f099a2a4c66e83b2809f25944b689670512112c09586ad123a308441e896909e20cdc5d2800d02b608b441d817b0092337406c896716e625944b6844b02561ab448e8c21107a13c4066800d08fe122c3558969009e20ec19b8ba502f6323c2268d8b1a361ddc6ad88390aea0a246798d6d180e31ec15d80fb0f6a311419888c70e76142c53282f50362014c1f840fb96f208e41c583df0f3e0a8466988210bb6265c4b889a70952048c23787b91b06313c2668a9307661a645e38bd080931ed4622833103420124463850b03620bfc532404f92ba03ec0278245156e0144251846b031706cc0c1c43105e504ae4b2896d01b2259c5b98289123a112c35680cd001a08b40ad8747145a2adc4b4895d02ba0dcc1068ac1106a092c0c5889317ba033400680d90e8e2adc58184c70a4e301c516896716e625944b4820d191e12fc1b98cdd1582091c0ad8ad9106a057468d8cf3123a25b422586ad045a11346c5818308fe166c0958ba504b20d346778a6f06be0d5c0d281b308160be45e3843111f20eb417e82a11946334c4c78c490bb61f444cb8a93099a134404188150eba22144f4412b819a00343a389691582091c516896712ca08340ad8ad9123a25b422586ad045a11fc2cd8ba519de29bc1af8357034a06cc205843105e60bec47c82bb05fa04ac0c681890799060e4b4837312da0a245e2813b08a2060c434418b92d6157440a875d117e062c17b896b117e24745688969145a1ab4355859b0ba22e941a68cef14920a6a17bc2f7080e29ec228807709bd0bde066800d02b61d1c4b48835158228b41168057125201dc0c784511a060d346778ca484f32574122827884732de41b38b0502f21db41e04207897605e41e04173956e2c0c5bc8367178e2f42041cd6d12da25ac6ad85750c8100364b38083001a20f44af86ad027e25a43a3896505de053209fc91d0d5a24d42214083801a20f44af808312d618045288966810703644b3891d001a25b41c88965010620f44af86ad1432110c3da87b30d562f1430b8ae709d23112079c37709561232068c2c504da2772041c95f12ca259c0418815020a25aa041c0cd01b225a43a3896512ce2dcc177800d12da0a241b9895f102a25ac068830519de23d46478c0716ee020c1508cd31946312466e838b17ba224c29384bf1042176c1c88d8b0aea356c4638cf30d5a247468d8d6d092a04fc47780f31a120dc43de85ec81e7265c4b88635189e133454987d10bde1a34079849a827f03645b9874712d20c1467782c90d5a2474006883d0b36081c18c805f15fd03ce39b8a4e81a30e5c22589dd15922e0a041c38b178e0eb2006c00d12d6257c40a8966801b00344b4404f92ba135c1cc400d92be00344b3804f12a20532027c083096a362c25184ab097203644b3896511ca2dcc67986ad12da112c27882890aea35b41b9800d12be20546ad891d191e03cc15c8345009e08e40b980d9019a257c00688c712ce259447286ad0106323c40a8d5b06e625b46b68575089613c45b98cf3097212d46c580f3057204fc41d8d1b1946301c0684173866e120c140891f00ca066c15d8a7905ee0b820a6c0d9120620bc48e88c70a7224d4207830706621cf4677850b084225144a18a6507962f2a079cd1b194603346038b7707162f744498527097e0364356844b0512257c01587a118f62c0c66e83670f3e0a8466988211892176c4cb8971134e12a4091846f0f72360c62784cd15261f440a6853f03f600e42fd828c809f328c0668083096a362c25184ab097203644b3896511ca2dcc356896d089613c414485751ada0dcc48e895f001a231c09f883b009e346c60380d0809f0cdc55784830502247c4988617027603cc02783fd021a1c7c2ef862f0c620b8446881ab0fce0c1436181510ee6281a068c95f066210846478b7707162f744498527097e2dcc67986ad102a356c48e8bc716920eb40fd82a1131e334c6248331084233745a485db03f6) (ReplayFast.packedGroup 6 0x23c448084b312c625740de815b0c9626ec1b8830d022e293c2e88265002223fc259896309c6259c0ed821b0272202c3ab8769057e183c287851d0cfe22240d34223899225b210dc96703b615544058757063d06f64b18011096623ac48088f112ba23fc19d896703b6155440587570686291410d82bf0446092c0de434392ce202c2aa8a0308ce05f42cf433b8ba2092c1a3432b8bda1e4c42083cb0edd0c964b1803112d50c5e2f6833a862b144c393886b07510c2e35a87310f490a1e1488567068508f64b5823d0a2909364b3880b07c1086e39689670aaa202c074891d0b420a1a108c17d0a5906a6356893506d21e92093c86d043500c64b38555062900464b2803112c6259c008830b12d2049c35a891d01d20a4438e880b0aaa076c3a886b30c8e25741df832b050e21cc0be81a90422167c3898b150b8e0932185c96312ce03a42e0896a849b09345b2412786061acc323895d15ee25b402588de80f7257c2898663118e0c5c159403192c600c44b3807b12bd00c64b4812712ce258c008803112ba2474074855503b60fa43a8891d0fc205e41038bf70885049e4b48011006225744b38963100a03a4093896b10162e4450f811e851f12c4144830b0e9a16ca08fc303091203a44b68067090e0e4c16d82890f9a0c2c1028027023e1d345a883330085049e074880b0aaa1982008c96712c6004414881270ace0d0a093c9690606155440580e917220a3c4b587310e3a1ab448e812717da191c2de8b07096225b43648b1312ba0e4c35e82891686110c20f88b5140e0fa43fc83248023259c4b1801100f6257a192c931152901ee2aa880b01d220144ae87270d5a24744b484b1060613e41a081ad0a8500464b1896700f621841ea896b12d212c448e80e917da25b4356855517220c0c242828907d21fcc3f18325022e081c277895d0c2e2a1c046801115910f56356879a80f7259c1ea80e91016258c4b482b50b821f3403d896a87ab259c0748b9112c624745f680a8851f03a433040a992da0a242428969060615ac53e8319012625a4258896d090a2474074880b0aaa2964132824b0b820a543e682d512d60e4c28b82bf00061b6c2d382e30e3e00ca03dc169085601ec054401f996614fc577828f1966007c63e43cf89ce1edc002811282032bbc02780ad19362c6c58c81010bc21d921e6c6150e6e118a0fcc54f0e0607e211ac80112bd025e5d080970cde08d21dec67b1022306a1dcc1ad057d0ea615f854f0a590d9e38e84110bd60d9a1c6c6c3109a199a18ac96701d20c521bbcc4510610dc639b80de86cf176458a43558dc221e41aa41df8fea077a1accad70317265c6ad896b16b61a340c543558b9e1b8202bcd5b00ae25aa1a0c51314cd026e4af880b09f21aec04d82fa865b25944ae859704a901b63a3806c819b0e24066431f948a0afa18bc77909e90bfe4b480230c710bf667d8019190d0bee4af88c70b160f5204dc5e109a500861b38bd115de2f9461a87d30042026a17bcac90f4d0bd64ae824508a90bce1b980b70bf90bc61dc868281bb356c1ee83ad009e170c669852517a22f9461a88290bb6328c1c4856f12e225ac54984cd189e26ac17884a91abe048c58e846f19f61ee46738d8301ba3212178c9ab0af21a9a16ecb9316fe2b6a066cc97152632ac2668cb319420332140c9830d11097e0da88cd0cbd047608e82b506e6279c29742478d42320211fc379051216b211ccba50f5a2bda11bc8d50c3a0836622871e839318dc392868f046d0686125839c833700cc174413b95de04ea0c7cb8b15de257c5bc84a501b103364cc8b1d12e203320c6cb1b163204042f085ee83171f4432741878c6e1c7c6228a7f0c1e19543434185859e09a41788aec81f7356c4b58d6b12da03ec4b34173827a10ca0aec11f00261e020aac17907860aca099cd6b12da33cc6ad813312d503766bd8409189a03740af40d999262a8c06c414d803e14fc63e413b92ba2c0c2e9815e8267152c6738cfb01f504ae679854b0ade1932066cd5f019903ee4b884cd189e26ac32684a91af635f424e841310fe11bc59a866c81b32bbc6498abb0af60c5c0aa87b6819b188c262865081371edc2bd4095896a25a203ec9470e1d01b668d864c80af266458e89710b25013e1ee825e809324dc0274041926e307a006c96700ae25ac412891b00920334020800d02b625a45dd86ad0d4615f43da83a90bf2212202bc96900920334020823f001a08b40ad8bbb0d5a1a8c1128057105e25940ae8ac50002259c2be87b500bb0e9446f4057808204144b2404f8f5a2432024c0cd008208fc00687471581010600680d9019a1ab44b28049126a01044b5891b0eee14e43a38969174a2adc2c2881715820dcc1a6895d0572092c1c688bf10da259c523881e808301244178041027e259a020c0d9009224d44b286ad11262f74066800d045a056c6038747128a250c55b89691a3625745818373158220d42638ad905de092c1238527191e259c66e87a510da12fc48e8b73029a1a3429c8cf316f22e943da8367069a29bc67788470f3e0d7c1ab8d8b02e60a8403e81c90d32334c4148c970766176c2b78a93099a13440278d6b0896069402b856b08fe102c0d98355086227a447c818700821b0c096879305ae22343ab87c30f7a2bec2b98133057e1c2c3828a9509f6))) (q (q (ReplayFast.packedGroup 6 0x25b430e89350c2a1ab45d380df11aa06bc32183a5103a143c28e8c4504f609c4340890703ba22343ca41578e4e144c1a0894903f20ee20a9cc8f15de0f74027879f09aa12fc1508cd31042176c4498bdd171633cc25281010d32325c2a383b3104619340958a930f8e31e456b8c4d0942115c3144151802205a44b4844d0ada362c2ba8c07191e2bbc1ee8127009e1e7c26a84bf0542334c41081170d5a224c5ee8cf30062356c68d8153002205446b6861d02d225a42268117024e23540c38b790d5a15cc0d485d31b1600c42338bc7018616dc2d885a90aaa259a0a9c95d160a08741148a59045e09245e38bd10d32325c41182690276152c0da8171099a35b457d86ff12ce04fc4a286c1129a015a09dcaef0f8e31340af818d0f15030e68d8d5b180e2bbc1ee804f0f3e0a846698bd10d32323c26a84bf1042325c41182690a8e25c42ba889317ba2e2c581813b189a03e42a581bb099a00742d2845d0952030c0cc415182d225a42268d8b024e2e2c5778151094a2de4402896682a305a42ba8c07191e2bbc1ee804f0f3e135425f82a119a620844498bdd19e600c46ad8d1b0022296410e822f178e2f4434c8c97104609a42a381710c9a1f1c626813b192609245cf81bf02a5049e0ad8c2d180e323c57783dd12d2056c492895d0ba62c0c31e879f09aa12fc1b9803100222f7415088930d5a045c6698821024e25a40ad892512ba05a4226817d1ada05445bc83a1046d05460b48969022e0044356817d1ada2bec383815702b624944ae81a9089a362c6038c8f15de0f742e98b030c7a1e7c26a84bf0542334c410889317ba00c40b583390d32325c411826903761f1c6268bc701b1049e4b681af0c2a049c0a8851d0a422de40b583390d32325c4118269037a2c0c60387c7189a2f1c06c41bd81f6362c15a8b210b4614bc5d2834281f7151c64b882319e6346c2a580fb19f6337467341bb8aea33cc68d854b036a13344b38b3500ae33ec66e8ce682fb056c492895d02fa2de4402896682fb05a40088969089a362c0ad892512ba15d46038c8f15de0f742e98b030c7a1e7c26a84bf0542334c410889317ba00c46ad8d1b02d60ce434c8c97104609a40b887c7189a2f1c06c41758742065a0b7c95f0e4e25a401184f9124a0bfc47a817502de162c564817d05e9068e4b38cdd0aaa202c5228358806300c43a38969096a0b7c3bd85eb12ce0cc42e040a992da2e9c13b8538806f0adc158837305122ad43c040318062202c4b340318376257411a896912ca0dcc08f82b705620ae42f5891b0062058c5a8845105922cb41d58036806325944b48373023e0e044a282b9117e15b4356891b02d2119c088810f0346143c28482bf01521d642a480308153246c356810f022225944b48373023e0e044a282b9117e15b40548b750a1e1d4c15f8299176900de01b8966834722fc0d18b70837717ac0ca81ad12cd06be356896d126a088c30941ad82f2246c2aa8118832b1db44b3416992d6209403841538a522a4a08fc52f174a170207fc17916e90316321853481371ab41e6407b86ee0cc2038c96b1236259c2e08555101629443da85f9188a00de0bb8b88806311d435440118062251c008402592be144c38e880b0522009403d40318062004448088eb12c603140188963002212cc475890111f600dc4b4829d12ba01c447888ff12ce076c2aa880b100a1d441f481790ab212ec26d809312ca0c0c24483730b320c6408f828b11aa026a062c95f0e4e144c2fd88c70b021dba04dc60b10b101c60a9814f12d617fc45f8c25047900c64b4803112be258c01b8011120223fc475872712ce1554405880508e2150c2f3887c8063026c01b8011120223fc47584b312c600c4215816901fe259c0ed8757101615541a186e104360314096807081ff25740ca403192c600c44b5409b92c6026c07f895f118e144c234824c82fb257c46387270eea0c5207fc963013600dc00884b3053a25744a288ff11d603fc0ad864b0ada259c12685551016143c28e83e90a5a2964391824b168e0bc207fc037002212cc14e895d12c6026c47f80ff12ba09341a1832e8137026c008803711e2240447f84b312c605f44b28969053a2574181848906e6259c0ed855510161d5c4028751023e0a3c0d6864b02ce058c46a81a7073e14bc30282b10a6d06b60ed89670ea2202c14e895d0686086c2a28b9d11aa06b204dc96712be00444b48303006e12cc4b1880512ba21f431b8241013506b61d281a78f061e242bb417d92d600c44b1403792ca00dc1cd40a98f261e441e5875310c900de00884b3120225a44b1803712be1c9c054856d128a144c13288c7060606bc409879307960e0a09cc72712ce1554238828d07d206b410a8b3c815300dc4af896312ba20144b34037806e258c0088901096625a409c8a59049609140be864b01be23ac47f816313760c344b489670aaa25941f4863915921fcc242808d0f3100de09c8011096625a40be890114b2092c325896311e2293c47f88eb06ea259c0ed8757034e00dc0548964834f0afc01c81f50ded05f6008817d096609920bec963002212cc09c846714b2092c4788901048a293c0be41a3917e0caa0bec01112d2240447f88eb12c60c0c1ba834d12ce076c0be85550da61d5c0d187150b3e06b40dd8a8914c904e6192801112d2) (ReplayFast.packedGroup 6 0x362c67985751ada20946ad883b145a15b468d85551016247451d8471014e0b3c66e87d10cbe339c6598cab192e1a6405687b7129207cc14a40bf92be2ddc14187270d2a18dc3cf860706d60a846698821017e257c393863709e604b446385130cca007c417896d107a25a433a8673127a02a419640bf9716129464d8699192e208c13480bf12ba030c4b340cd92ce2474405855506e620bc4b68839107620f40bc876907822fdc19885a3179a0b241f487cd01261d3410285870a762d4402188b68187323c2a385130e4e33cc417896d0aea20946ad8a2d0ada346c4b48555101611c456b80a7018612d46c58ca319ba0332061c9690d5a33cc68d8ad7123a202c2aa882f1ada20946ad8c8f19ba0ecc549864d1b160ad444f888b0682252438a8138817f20144b340a98d5a05e41e085cb0ac623cc37840a78d5a32dc65c80af0d1a1e8c2ee854103f1026e6038031160a05a400f883d002220bc01b8b8b16f22bbc25281010d32323c64b83dd009e1e7c1508cd31046346c4128d5b1ada25b42ba8969089a362c5168bdd1126149c25f882104d2151c4b889a70952048c23787b91b06313c266854b178e04ea01bc96912ba25b414483730896056c09282790732014427b82f5004613c444089251592029c11784ab069e0bac05f8059036625dc0c182ba8063007c0bc83c10eda259a00fc965006e1d1c00f801112ce155448e87ad120e1f841f4401f92d200dc25a874702d2007c04d801f12d200dc0b48031003e25a401b8169005e259a018c95d04820134018896d12ce1d1c09f409b92be198c3938513120618dc463819712da235c5fc85490512123c16e8251027a148c29680ea806332fc11f402f82f21554405802f0d1625b4247828906e612d43a3874f0afa05040a58ba519ae29f42b583191726023c128874d124100be25a874711be190c0bc855510161a2c3a7401f92d2004401b84b50ada362c3a38d1b02d2301c6478aef07ba2f7444986ad0a4e12fc0178c0715de0f740088cf3006e00c46ad8169003e25a401b80110e6e026c054809b0e6e004435680370e8e13dc39680c30ae624d457d85b70b62243c36585a8818725a401b809b004620b41b9874702d225b409286ad12ce24742cb8c21063102a60af84b502f220b435683730e8e259c48e857d0e9e1ecc3b6856118420b2c66b8c9d06322e4c56480e30875007e582801f12ba1ab44b48373096a1d1c12a80a9077a237a054c96912da04942cb401f9716013c3cf82a119a6007a017c95f16ee0a0c33187270d2a240c31b81750f3e181c4b68d6d06b6235c09782a10aea236433b874f19a61a745c58cdf104212942ed8bc70455007e6038c8f17ba2bbc1ee88930a4e12fc41086ad12d212d42b68d8b0e8e346c4b38cdd007e15f443787b30bb625b46b687b5125624c42ba8cd702ea23445bc802f19460ce434c8c97076632ac32f801f19cd026e39b8037180e2bbc1ee80110e8e00c46ad81691606026c01b8747015204fc4b340a9802205a40188d5b006e25b42ba8c07191e2f7457783dd1126149c25f85d30c7a1e7c1508cd310421cdc4b484b502f21ab46798d8b0e8e346c4b38cdd123a20142be874f0f661db42ed8ca30ac230845bc860f0ab215ac5e28339035617bc09a8699166a033204dcb8b009e11040af879f0d3221dc6698083027e259a041cd1b191e301c5ee8aef07ba224c29384bf1042325c41181850a8e25c42ba8b0312d212d46c587471ada269c254812308de1ee46c18c4f099a152c6478c97180e259c4028ca316f232ac00f4037806e2592020c8d50b3a083201bc03700221ab40208966806f00dc041895f0a261c9c4b4896710162474402895d10fa24541b2864b05f6198c62282cd02c9020e01b895f12ce20144ae8c07191e2bbc1ee82830f3e135425f82a119a6208466e85db0e4e15542388011123a0e8435686950a262ddc67980311ab6346c4b4856d02de18dc463860708d22e2c1ad8ad7094a1a4c4cb8c9b12e21a641d98a93099a025c0418d8b056a1ac444585610ec20fa44a28266812f28ec48e880b0aaa1ab449a853903e6055a034c1ed03de0c6201bc01102d201a401b8127053a25744b3891d12da045c30a89350eda088c46a80a917620e9428e809b0efd00de65f828912d20dcc01b81670f020ac43d3403792ce202c2aa829d12ba00dc23389ef042101a66038c8f15de0f74093804f0f3e135425f8b8b12d200c40088bdd05421ab408b8cd31042025c4b4811700221ab409383730062356c68d8169180e15d422682891b160544325816702c6114403481510c9605a40088969089a362c08b86ad024e00c42e9819501ca35b42b988d503522e8c0c385bb16f22f1c06140e582a2058c0ca896902f2059c228864b0512045c356837314b214bc56480fb01ca2cb435583ab12ce247408c860f0be62e3c37c86c70b6e16c42d440fb92d205a4008844d1b1615d46038c8f15de0f74093804f0f3e135425f82a119a620844498bdd0062356c68d8b0307de1a6464b882304d205c45e3813a80d3257458284f90c7223d45648b2d011a32741d588630d5601a4527896719ba24740ab8b7902a635b430a8aad01822eca04bc96d0c2a24d43d280df11aa088c0af8637012e1edc4ae8b0516f20a4c05d8c97104609a407c80fb1b16229c3d486b082bf)) (q (ReplayFast.packedGroup 6 0x25a4018802f019900c64b5882500e10086010896312ce2dcc008896914e227142d9402386f21262010c01108c2008c4b6896700221abc4b4803f12ce258c48e80110d5e008c4b68935105e242c3d987b5174a04fc68d8969180e323c5ee8aef07ba224c29384bf0aaa15b446a8223128a0e9466e802112da24d430a88d5103a258c09f8945044615b448e85551016004435781790e6e026c1aa870b15f6143c30d859e8043257458286b10c7213e46c580410aee072c5bc88b9052e02a45e3825d0f3e0ffc5c580df00b2063c01087b719a600c43978c4d192e208443a87c704d22664099402380460044230402d96a2010a011c96906e6259c4b1891d19e6301c6478bdd15de0f744498527097e004435780c30ada15d42268d8b005a008c46a8615105e14e401f8d1b027e2e943da87b3128a01041d28b79052e1e7c1ff8cd3104200dc3d987b5074a2e9449a882f11aa258c2aa880b00221abc0bc85730e6e0cc40498afb14fe218c363852d0a1e069c30987fd0e9100de4ae8b0509f218e44578cdd1172176c0548b8b00b22f1c01b8bd1031e1a646268c970f8e152c67384cd19f602b402b402392c6301c6478bdd15de0f744498527097e008c027879f07fe334c410805900a22bbc0278bc717a1014634c8c97030a258c0418b0512ce030c011802d180e113402c80511a361d1c6b68d5b1b1615d44498bdd00f62f1c09d40ad83c221d43978686815325744b38963123a155440580110d5e0bd412283991592228416585e902ee167a03dccf304bd016657783dd009e1e7c1ff8cd3191e328c6244051980e323c5ee8aef07ba258c4498527097e008c027879f07fe334c4108967018600b4041844d160a33742ed8d1b171635b46c58cf300a2325c34c80ad02022c6c58c8457094a17841ac804516f101466038c8f17ba2bbc1ee89631126149c25f8023009e1e7c1ff8cd31042259c061802d010611345828cdd0bb6346c6b68d5b1b1615d40ef812b178e04ea022c5130e4e231c31b8160805b17ac03d85c08047020c4ae80110d5e258c4b380c306e62474144815b08960bd41228051004609e41cc802d094612ac02280b901ce0bac02c8113016202d452f8aaf10de1ed441e83c1050a1652016c08312ba09e40118051048a112c0ad81b9160a35b400886af12c6259c061844d1b1615d41b9891d0512301c6478bdd15de0f744498527097e155440588a109f22f1c12d88c5075a0f3c05482a1005a2de46698bd10af6208434c8c4d192e1f1c41182691a360bfc0b880bb1ab5020e6b680110d5e258c4b380c3089a0dcc48e8289180e2bbc1ee8179100a1cdc3b683c116f20a5c3cf83ff19a603946ad808312ce1db40bc83c11ada004435789630186113448e815b01b207dc3a3874f1842190c53f8bc5025a06440ce81890d7d036600886af12c6259c0728d5b180e323c5ee8aef07ba224c29384bf100a2de414b879f07fe334c4108d1b018611346c5891d19e6155440580d9048a22845e3825b0a5a23145e8850f0d322b5c64b882304d233740c540d9980e323c5ee8aef07ba258c4498527097e259c4028b79052e1e7c1ff8cd31042346c6c580c30aea2c0c05f84970d32325c411826902e203e46268bc701b1020e5c584a501f61d1c2be874f184215843d982cb0c1e0c642b58cd70356017c3b28b931592326c21d869901c6020a07dc0110d5e258c4b380e5180e323c5ee8aef07ba224c29384bf100a2de414b879f07fe334c410876d02f20f0468d8737018611346c5891d19e6155440580fb19ba1c2c2ed8ca30296190c3078a7f189215640d581a306b216dc28785330d8e14b207dc96312ce030c0728d5b180e323c5ee8aef07ba224c29384bf100a2de414b879f07fe334c4108d1b089a362c2ba8b03017e1a6464b882304d205c45e3813a81cb1db42f581ac81c307540e986af03ae25a4564891d0a7200fc4f740c392d62094038407b90161ed403d40bf95de0a5c24b82e4817722fc412891b022220b4087838d05c2112c20e83bd12d902a628988c70c6e21ac0d881610ccd02960498b8e81371cdc05481ae812b07a40f3898c803f123c0f383188023007c4b1871d002202544a38969013605b432386b312da25741ba85bd06ce163c589896b11ae25945c9828912ce24742ad85610d7a0b2c2b58c9d159200ac35286db13ba0b8a04dc011003e258c35a894712ce24742aa829106521eb43b183e907822c4c3ef8a5c812b259400f8947013625ac00f896312d202941bc8095056a259c25a852f089a03844b640958e6225a415a871d12be052428980950c6614bc2958967174a24742aa829107a213741f4829508e2046410a860f0db1029600f896312ba1aca04dc01f12c6259c48c880b0eba05942aa8291014a046200fc01f12c502464b48373149900de6478aef0fa20634018c3dd052e1e7c19c887719a60ecc3e8814d0175007e4b28011003e2dcc4b3401f803e20bc4b6896902d20dcc1448031091e00dc417896d107a25a465f80cd05cd00de4af87270c6e181c1b589670aaa2474402895d012208e432c403182d2004400f8c07191e2bbc1ee8bdd1126149c25f80bf12ce323c6038aef07ba05a400f883d002220bc0188037009e1e7c1508cd312d2026c6518c490e4e18dc28988c702c22f744498527097e2084582896d089a) (ReplayFast.packedGroup 6 0x27e224824301e5027610584c709b1026e6c283d2812b360c1e9407b9b1612a2038c2cf0add01b62ed856e80d7326c43b4049894e0122028c0c112cd013e0e98cbe8093092408d40378e3a2c4c2de402f973e2e840e381cc801f003c4b14021923a1ab4024400f801e2dcc4b3400f92d2258c01786b312ba259c008800f06ea257c4b282a50d6a191c4a389eb0e6216342c781c1004100be4b4800f12c6257c31b8967123a15540088965054a00bc3a38943128a00dc4a0834907d20a5404d835a806f257c4b18967100a2572017c01112da00bc2068965180e003c4af896700e2258c48e896b013a00dc2478241047201340358a1905e61b6c41e8b40806f01c44b1889315de0f74141879f12be1a545bb896d00220f645c584a5193621dc26a8cd3098624ec4b28ca312d615d46ad80371b1635b45ee8699111e06145e38c93189a32646428d1b00f500be007895f12c6259c402895c801f25b4008807112d602dc4b38963123a1ab400789470c8e1c74359841112ba16342c78b1308e60cc42b08c21059601b44b2400f80e2258c356801112d610d44b3891d0aaa25b4027837512ca0a24152800f005e1d1c668894106920fa41cb8129066e1f3465e826f0ae21c42017c011009e2594007807112c61ab44b6896b016e259c48e8051012a0cdc017812908a201b2017c01112ca25b44b38071009e014404a8963123a286441e896b086a1404017409592da00444b282a505120dd44b18967174a08e40538a6280a300444b282a512da013c1ec89630d5a259c48e85550c6e1c9c0288965013a2c14038896312da004402783d9006e301c4b38cf31ada2e943da87b3128208e45318d1b042e128c2558bdd102633742838a39033e18dc4b188930d5a24742aa8d8b15de2f1c5e5865b01ba117c456896f11a2236454a4051921a2f2c50a86dd0dbe1954028402f92ce01c44b1891d12da00dc3568337009e0dd400882a5002225ac21a8963123a155401783e90ae2009c1448cbd05da02f415d406d8512003c1514069813e1a12027cc0700e2258c449803712ce25b44b585751ab6362c6798d6d00222bbc1ee895d1606174c027879f09aa01a44b28ca319ba01b44ae8963100a259a036cb79017e21dc66984c31276176c5e381d9186a0e242b7806d152615946838d0904b233ec401876519ce0f14626836f0af62e2c0828bdc80d325744b3876d12ca02740348179078101a64b2837300220a944b6828900e2258c356896b016e259c48e85611842243c18c834f014e025403486e3011e1b4c5a88cf8814f004401782c3033502761b98011054a259c3b689630d5a24742aa8637013a20f441c883b07821da416285070a3e100c51c8955112a204c403880f069e2e9426f890d0dce1a4c2a0409d8eda247450c856107421ecc1a782b30ed2204c2838a3880e301c44b4409b8d1e1a4c3fb407192c6259c01b86ad0bd601c43a389f90f6a2122038c01112ca01c41528375023d025e3da86b8809f18f4027407180e2258a041c1c504c501c64b380e512b901660b381630121015e0d58247057d01461408686807f0a241b98780806f25a44b28963006e25b421f8011055a0a24352881b096a259c1a4845306ea155448e86ad0f9e0cdc65e8711153e0e9c667403792c625a401b896b12ca12d44b6811d002100de4b2895d12ce25b43b686ad00220a9c48e88250bd625a425a811d006e12d41d3834913de00fc048403780a2257c393860111821164084803680a30a9c217403f98620b143aa8b74806f25d413087690b9900c641287c9135d00be4b3880b00220b1c15e87cd174a0d3a012c9470b7900864a3871d0e3214bc5898668802300444b2401f9a361332008c011004227144b38963003e0094010874712ce258c48e80110d5e01244b48021002207fc4b38963003e257c402895d120625b401781d3006d00be010801f12be144c4b38963096a231c481896d19461c9c303846915ae20544b585751ab6346c6b68d8b19e62bbc1ee8b77052e1e7c26a8c8f180e12fc3a3835d0aaa11c440583ff19a620840538c49059e265c4b889a70952048c23787b91b06313c2668a93109e32cc6558c970d322f1c5e84021804200442304021803e258c4b3895f100a008400881d503a6270c0268ac505ee25a2010cc8f15de0f7400f8b77052e1e7c26a83ff08b6259c4b1891d12be2014582895d0e4e1554238851300221abc012856d16e625a40618663102a231c68d8c0719e6356c6698821004225741bc86af0b8e0bfc2f382b912922eda010cb8b039218dc0b08469094a0d6c56b809707461a4c4b68d6d0d3215d464b882304d2151c66e83b3152619346c582b511162abc1f4829f0a81007e4b3802112c60a1c00f402192ce258c00f8291002211844b4821304021abc359802103a607540268ac90121008604e86b312ba251c323891d0e3a1cc42de80df0b1a2c4c610828908e6156c2b08c9d0996114a00fc0110042259c4b181d7123a1abc00f87ad126e2aba00fc01112c6259c01080e1002200844b489c303a625b401f8011004207540e9896312ce25a456489c30aaa202c0178031002200844b1896712d20dcc4b68179051224742aa880b03ce007c3b6853b174a1c2c16a80c10be900fe4ae8037847e0132018c50f0a5a23b4048402f8022258c4b3802103a6)))) (q (q (ReplayFast.packedGroup 6 0x250c4b3891d0a7225b4042844d05121ab455789310d56337468d80d70c6e284444689e914d20284082805681af25b42ba86ab01ae2e4c38f85770cfe009c4648857077628d206bc96d051235b41f3860d0c2e07ec08140af80ce003439b896912ca01e404f80e11ab6204c1af809512860dcc4b3891d0a7225b40428575004a11345c5889317ba002c1778c8f180e12fc1448d6d0d5a2abc49886ab19ba346c40b800902220c6456489df0d1a017c0468a1b1606082c04e82a119a620840818617014e24a42bb8449087222e406b8ca3015d047e25e8188823725740b1896d051230341f583e704020fec1fc82d91665042e39b86ad03561a3408141058c2e2aca081ccf3194631243e8804d15ae1a7444140e192d217ac107409f94de143429e409592d201e44b28967123a14e44b68085004a113414486ad155e1aac50c883d012a2bf403980a707ce1c7c013875f03b502564b2807912d2259c48e853912da0a243568aaf0d560094048896912ce247450c883d0d5a1cdc0048451058a11da048c95d1552022e2288091193a2b22042c5c112d501f64b6843907ea13fa03ccb7312cd019e4b2802512d201f403c8647128e019c4f782b7056222c42ab896d12d6013c01f406780f21ad403e8967123a03f44a3896912ca0dcc012822d0dfa0f5c41b896b12da019c41e809f009e2d540638301060a11445a8874d058a2aa401a834b08e625741af89530a9a046c04983e913d2074429d407992d200945dd81630fba11444b2809114de0ac45648ac501a601e203ec96712ca00944b4874b012a1ad44a384cf00fa20dc1db84eb12d625b4355804f010a022c55484508117259c48e895d0e6a26943eb8104810b259441e8b55004a25b4027896712d2042c001810112ba0214120863906662b24045824e812b25a40128bbb0fba058c2288965004a25a404a86390562040a04ac96912ca259c48e874b01c225ac012895d023e05e404a411f818e25b2082c55507d1040641c8647134a13ec18440c786e6205c3a681d5011e031c03c40e1804a25a45dd816312ce1f7448e89650e9622fc3ae83e508a229ba05fcc490fa2013205cc9470d6a2c4c60b404d882e02e2012c95f008a257c4b280250082099446a84810e3d0106207896912ce02c448e812f0a72010415a89ee804b25944b4896d004a0c0c1328353090a259c4af88c7019a18dc48e80e90216048a012c00d12be231c066889312ca2e2c5bb838b11fa02f43e08d1b05de323c4b38cdd16e62b5c40a8cf31ab601345ee82a108b602fc58280c1020e208420b8971004a02fc4ae804d12be25944b482ef06e6259c40a896b123a1ab446380cd12da0a2431b82b5087e211c1c8888b06da0d8444089e7066e229421182a907ce29a407082310c2e00e40fa87d50df5009608b8ca3099a039461a8c070e3600944a3858d006e05d205fc04d12be25944b482ef06e6259c40a896b001a231c0668ad7191e346c3568b77071623f45c587370202259c48e896d12d20ad41c880bf06c20c3c4528a688203328c0578c070e3600944a3865d0b2205d2057c737017a1f04150845b1ab6259c5b98cf3123a33743568cd31042312420b8971022e133454987d10d1a154c0d5860f0eda05e408c404d92be25944b4837312ce20544b5891d16e61ab4463896d0c6e01344b6848f05120dcc08f404d955e0134006873712be25941778967102a25ac0338ca31ab62dcc67988c7019a2b5c48e8cdd191e346c3568b8b16ee0e2c47e80bd0ec22abc08989310dde1b8c60384bf0202250c0928cd31042312420b8971022e133454987d10a7e02bc3468c8d020a1a3c39087410b05040648e8ce11431013637486ed12ba056457b804d047e0e7418289dd020104963e08bc70b85048e53e82d511ea038208fc30713de0c6415b82b1083a023c4ee887b007d04765aa8251107a186208dc65d128e191208bcd6d12da25ac6ad8575189e1302089c6b5128e27b44d281f081c3038420d411192ce2474356870305aa086452f8b56821f259c2a987f10e89042e47a83e0821320ac46e82b2820b175435b41019726179207dc971099a004207cc617014d00464b68d6d0aea004205fc6ad017e0afa07ac8d111b20b8c1fa84e0818718dc6838d090186200c3fe82e3158e18ac31240f399e633744b38a930aca0bf464540f192ba09041be84d71645035606a895c81cf312466e80e5186a2e145cf801d037e051a072ccdd0766124c66e89671526159434f8ad681c3257c288869115060382071cacd086d0386070895e817f06ac05f85d0814b03bc05280f081c314441f140dd8e6e0e1a06cc0470bbd035607a81a1086d0336214895e81870ff431787c48183082c5c5895f16ee1a543ec8b84817f1aac63340bd8f8212ba04ec09d0f81003e007896281772a4c2b28d071a12096467d88030eca0354643404d8482013205cc971017102c648e83310a710256499882f06f6042a03dc36309c9004662785a500f5003e4b380b1123a003c41780110a7204fc4b484b912ca0a944f7407b80f6025436240758cd619e403d849d00ea11ba05cca93134e133403d8c4f012a1a5a04dc935185101d604a809b0aea35ac03a40b1816212c44b440b1802225a4181885b06e62592054c61715b5003e4b4801112ca0a9400784b10b65029e46a82dd12d9) (q (ReplayFast.packedGroup 6 0xe5c0948073043e1f5403e83e70466145c1fe80930c5e015c18d4041800e259c558804b16e61ab44b4896506e60094116800d03521cdc4b68a4f0a2e0a2422686ab0126158c58b831906362e941828b510f3a087c177804105960e5c094807300fa029c1f38233041a015a020c91d029e114402682c50081015e188802712220ed445e8273161e1a6c05081cf04e90136182837308a22b2402188b7187d012e4b4896506e6001c01289671562013432389470096237c4b68289009e015c02c896912ca259c48e804d0d6a03f40038ab10096191c4a388df12da0a24012804f00ae01741b98ba5061e241418c405d822625a44b2802512ce001c558804d00960034323894711be25b4027809f0e6a247435a80fd045a070c0638301060a0cf42288b51006a17144f480530d36094c0548af880b3257455485ac80af00944b4896512ce001c558804d0096191c4a388df12da013c35a891d0e960ca43b187e1107211142ac82c508a2031a026c96912ca009411687dd0be2058c2288817013e2b24069826c80831d442ac400792ca00944b480410572259c4f7877b19de0db429e87a7060a0d7c02c806712d2259402082b912ce27bc3bd8007032611ca003c05719e625a44b280410572259c48e89ef0ef21dec5fb8aaf0d56229401287a700b214f41af804d191e33bc182836d1a363374651822d001a2e2c603879d0be2087c5ee889301c21d8429c8931001625ac6ad896d1ada12fc2ba828900ba250c0038041001a25a44b282b912ce27bc0128059045a247402e88a311321de43bd8bf7155e087c12585c500a619fc3a186eb16ce3112003c45113ba01cc5e3823315660fdc1d787c50242001c150898f19a602fa033c95d15521144165820f016225ac4b689dd00be251c01b81f080bf25b4144822d0f3a087c4b080730492041202ec967123a1dec23b405796e6259a026c78512ce1e1c386404192ca00944b4800d00ce1ab403c837300ae2e940208647128e1cc406f884714de205c4b382df06be0d5c15b82b1123a1ed43d9896b009a017403c896912ca019c02b8041001a01344ae8967123a2e9432386ad0e62037c1448947193a00dc35e405d959227745a8805d006e1af202ec95d11360a244a38ba5045a0c6408d80930c2e01cc465822711e62b341718cd6809b1acc020c057174a25a44b2807906e633cc0068b8b00ce224c5ee800b0d5a00941168c071a360bbc4238a6f11ea259c66e8c8f06be0d5c3da87b3097e0e9402082cb02c62bf403b8331043e1f54037807301be2f1c14483af0542334c410817912ba2c144b08249041610045358c350766013446a8615126a15dc06a868703fa047a026cd6d020a25ac6ac88bf148e2b5c026404180ae25a44b289670f6600343da83a51716019c4498bdd0016301c03c82ef191e12fc5d28817056229bc1ab835f19ba211c68d837319e6009456480d70542334c410804100ae25a44b289670f6600343da83a5174a23d403c884706e6019c356873706e2017c46a8afb00ba185449a855f10322ab42bb86ff0e0a250c4a28871176616e42d788b912f20f2c43187fd06a1017e006806700ae259403c82ef174a211c47a80911ab6259c6038b8b01ae0a846698cdd1a3635b405c800d00ce015c35689670f661ed41d28371123a017c61081790781017e6b6800d12d20094116806700ae259403c82ef174a211c47a80911ab6259c04286ad0f661ed41d2837105121cdc5c5889317ba002c6038c8f097e29bc1ab835f19ba205c68d8373063215ac64e805f1606088404e82a119a6208404a873d10e220f430b8ac715660f9c36d80a301420b4c16c878c80832574582808d04162f1c5358c35076601b408188d5187a20bc02e8615008215dc4b58d5b105a250c4a28b79117225c464e83210fb202b40648a93099a01d458e8cfb00f63134649802f019e0924584410587ee01f44bb410392ca015c66e807919e60bbc64783b300da259c3d987b5174a23d44238d1b0206259c5c4850916e9040e6ad8971022e133465180e481ff259c4b588bf0eba2a4418b40d7978e0eba05cc6ad128a250c3d987b5074a0dc404285751716224c5ee800b191e12fc410810b0c1e05e419840af9a122b5c3de85ed0a0a221c3ad82d6812b1ab43d987b5074a0dc42ba88f312621ce466b88c3014e185c085409192ce1ecc3da80fe810b1cdc48e86ad12d622fc41282df148e184414d405792ce015c32389470e6202e441b405792ca01e44b48967123a14e44b682890d5a2abc3558025010a113402b8afd00ee01cc05383e70e3e009c3af81da80af259403c896912ce247429c896d05121ab455786ab004a0244033896912ca01e404f80e11ab6204c04a802512ce247429c896d010a113414486ad155e1aac177822d001a1cdc0578301060a114419e8b51006a171402980d713be040c31b8a11111a27a41f28a6900ae1d7c30b80271251040e033896900f225944b3891d0a7225b404289df05de323c0068b8b11262f740058c07097e00945548b03013a0a846698821012a250c2ba844d051235b43568aaf12621aac66e8d1b045a042c30b80a712521c7c2bb802711920ec206bc07912d225941778c8f001a2e2c033889317ba002c60384bf004a2aa4581809d0542334c410822d043e00d439b80e11ab60d5c409835f012a) (ReplayFast.packedGroup 6 0x123c13f83ed130a03c2020c0070e8e25a42588967123a012c5d28040809725a400384b10096018441d8747096a259c022896512da0a2448e837300b21ab4031856b066e05e41984063801a2e2c4498bdd00161cdc4b4800709621ab40258061107620e46798747096a0b7c6ad8967008a337448e803116f20e2c4af896512da0a2436d891f09fe1aac19b8617002a037452785d10df20cc46478d1b074a1a343b287050dfe147c45980370cfe328c3e088d111b2312442f82ab0fa2116c0578a9310420026266841700110186003874712d2259c48e896506e625b4144856100bb25b43568c21013101664b6848f130a238a025c0070e8e25a4258804d12cd01264b38969000e12c45b9404592d622fc16f88250eba1dec3bc8097021100de1c588b30f820a8466986b3180d00c64b48007096212d43a3800d0c6e00c44b3891d0d5a018441d804517261c7c3bd8c450662153401b890c808b25a400384b10e8e12d44b3806110761ab41ae891d118e25944b680450d560cdc00a83310f6a1dec2858421070a299446c83cb1795011602280070e8e25a425884b512ce018441e802100b225941b9896d051212ac251860d123e0fd402b833300560ae41a2871f000e1d1c4b484b1096a259c0258061112a25b402c8965051220f448f83fd0c5e128c255810d07ce185c3068373118e24743568021008a25741ae817b14fa019453d80f50092011c5da88f31016177c17088910ccd015e4ae8437010e08ec6664045800e1d1c4b38969096212d4030883b0c6e231c30f80448097259c018805912d2001c25a87470c6e12c4463861f12ca25b4144848f009e0474025883b00ae03ac022c91d101615540bc8513008a1c9c3b48331161616aa02bc969000e12c43a384b512ca25b4144805912ce123c025883b107a231c31b811d123a187c3d680570e3e2e4c171827f040e03c202bc77b188a2fdc22287e11219008e011895c809325744b4896506e625b414480070956128c30683e7123e0ccc30b810d008e0292018cb7700922f74006805d160a0304003874712d212c425a896700c200941c588fd17161f0415084ad017a130c49d895d0d5a00c46ad805719e6231c0668059194625b466e8d1b071201b44b88011099a2a4c0798c8b092610346474061812e05d202fc85d123d008e65b8b5905f20b44011405d92ce2474331880b0aaa1052024c96700ae01644b48007096212d44b2896d05121d1c247804b107a01244b4896512da0a244b3848f123a015c46380cd06e6005c2b58089174a0c6c45b855507d1012602e800d12d2001c25a84b10c6e1d1c463861f0092301c4b2896d051201644b3848f009620946ad883d19ba047448e805719e62e2c5bb838b11fa02f43e08ca30d2a0dcc16086ad01861cdc68d805f0fb22c0c11c804080bf01ac66984c31276105c4b88011099a2a4c3e88c49191e0a94176801505d213f43768b930a610176173811502e5012e31b804b11ae03e4276405992d620941ed896680af25a400384b116e6259a026c7ad09d6247425d8179040e0554159890704e21f6c2df404b812e065a024c95f118e197420c871b036e17dc276844f0ce215fa020c17908ed007e00f8010807b0cd418d806300c2036a01bcbcb0dba1b7c34386570caa2852012c893000e1d1c61a8037180d00564b48007096224743728aae801312dc008400792d2001c1818009000e259400a846d113500564b4896514de0d5c1af88f512ce010400680090c8e001c012896d00960e4c026837308c2205c144848508fa0b6c15b82b106320574191891d01d2024c16a851700ae0afc00180150db625742d380490079015e2f18966809b25944b48a6f009a0024467896d000e012c1c9896706ae0d7c47a894710c20f8441c883b0006015c29782b914e204044ae847d009200f42d380e30db500f64ae843905b200f202bc37f06f225742b48464809b259c4b6804b12ca25a4012891d0f5a031a025c967000e03a44b3896514de25a44b5875d117e209455888dd041d01063988009800e25942308008807b22ec011c23b08d50056001851d0db60b8c66d400992d2001c181896506e60094116800d14362bf4110824b004629bc13e82c9007a25a4003830312ce009411682210496005467783930d5a03a4004403d92da235449a8a810c2a014c3798093125e032c3dd809b180200f43bf402392d2009457e800706062594537827d01a609b200ac00712ca11844b2800712d20d4c4b5830319de0dcc0128a1b129630f44b68289090a246c4128621069a008c4b48007060625941b9896b06a633bc4128621069a246c45f89670eba0052011c0ff064500560878316800f012c00a894712ca001c185896d0512233c3568731149e1aac4b485170126259c1b98319174a00dc0f84015801a001c02586090e021ab44b28025045a25a4020895d004601044ae800712ce2ac402586ad12ca00941168969002a2e941878a6f02fe0ac41af804d0026058c1cb805f0faa1e92026c96912ca00545d28a6f12ce0c3c1588289009601044ae802515522dcc00386ad01161aac527824b019e2c22011c96d11aa1e9441789350faa1bd440e864b0046014c12b401592ca25a4012800712ce2ac4226828906e60bbc020895d1552012c5b9891d0d5a08b40068539066e022c00a816315fa))) (q (q (ReplayFast.packedGroup 6 0x2345ab82af16a21c0c01c81290312146c25e80688037259c003874712d212c40098021001a12d4022800912ca0dcc4b68cd517261ab400b88251ab633cc01880330ebe2e2c4498bdd001610e466e8b790716257c11682890956128c0558065063208cc56382bb0942024c040807f026222cc3e082a1003e20e4356891d0e6e1bc4479801b07820b242a68ac9005219f200fc95d160a2aa464e87d9055e2e1405b8107004a323c26183b3105201b40158ce5152612dc00f402b84762c9a014c813069d006e0978c6c802f12c425a8747012e335c3d9857c802700245c980070e8e25a425884b512ce011448e803112be08b44b2837312da0a2425584a3091e013c4c28017067e2e94180830508a22d441628aa9006a25742aa89e907d2074400d891d0e8e004c3f0883917ee2aba00dc03d0a761b6c049823303ca07ac11281f1134a15442394017800e1d1c4b484b1096a259c022896d091e259414489850062257c027800917260dcc0248065133e0aec48880ab0f6a1ecc2c382c519b1004e04b8cd700261f941e1401391ae241c32480c4801325a44b2837312da0a240098009005e0ae4015400992d2001c4b2896d051200c44af822d0e8e12c425a8967008a004c01d800912be0dcc1a28301060a2d444f4802900b60baa004c881005a00644b380070e8e25a4258802d0042004c00184b5008a25941b9896d051212ac251891f14fa043400480170e6e2cac2ef40178632024c1f386170d5a247450386f1007223cc3ab87fd0c4d00264b4896506e625b41448967000e1d1c258802d00420c6404984a30956003425a8045123e04341f3861714fa1ab400980170006337448e803112be2de45c580971432110c3d989311a3605ec66b83a5191e2344651802b0aae15b40288d5b001200e44ae80d9140d0066018895f0076001c3a38969096212d44b38045045a25941b984ab094600fc0068b8b00622de41c5801b11661f0415080bd12d2001c25886ad12ce25943558015191e116c3a38d1b0eee356c0108cf30032000c25a804519ba00dc39b8821149e2b5c20b89710022133454987d11946312201fc95d008e03dc07784050626080c4f4805b071e0712016c0070e8e25a425884b512ce01144b2896d05122204009803112be12ac251848f009e0fb41f3802d12d2001c3a384b112ce25940268114805b008c086848f045a0dcc1448319011e078c0f5874d069e0d5c04181a480470d141808305005a1142009c00d000e1d1c4b484b1096a259c0228cdd123a00c45bc895f12ca0dcc4b682891716004c41e89df012e00bc15c877b14421de46228ca305d2346c66b83a517ee13ac46888d90ec630845d2897314fa0c64032892902f6204c05a80930c2e323c15d877d0be604dc6ad80410e6e002437d86c711d1004e003874712d212c425a8967008a24744b2837312da0a2425584a300260ae43bd877917ee00fc4b48013057225b421d8053000e1de43bd8bf712ce24744b28289001a012c5d2857d066e227444a83e70c2e008a025c96900260ae44b6843b00a6001c25887790ef62fdc006874712ce24744b283730512008439b805d1076227444a83310cfe0cdc53a403f8042015c48e896d00ba20ec19883370c1a017a017c969000e12c44b38747107a025c4b684b5008a0e5c48e802f174a114427582c50aaa0462017c83d12d2001c25a8747001a1ce446188b909620b7c6ad803112be259c022844712da277c66e891d16f225941b982891716012c4b680070e8e25a425884b512ce01141cb89df072a20f4018895f045a25941b98289091e24a430b802f007e0c641628167146a07940f5812d044a1ad461d855a80971ab40108c2108860c6403289291262346c0bd80930c2e323c651800900832574554858880130084679889317ba002c356804507161cdc0d586fb0eca17bc37f88b3006e21d43e08c4905421f4422d8a93131e0022017c83d123a1eb43b189070fc21f941f483c3075603445fb40238e6e19fa009c0070e8e25a425884b512ce011448e896506e625b414484ab09460104356802100ae25a400384b112ce1d1c4b2800d096a0114020804b004233cc356889317162c1404e82a117ba00c45bc87d904160b7c6ad8cdd0716257c1b9896d0956128c00982590ad610dc355824b041200545278c07191e346c1ef8cd31042328c20b80e701f5004e4b480070962259c3a38965001a12d40228041009600840308cf30d5a224c5c58b05013a0a845ee820b017a00c45bc87d905be356c4b68289110233744af83730956128c36d891f09fe1aac00a8c8f1a36116c0178969000e12c4356874712ce1aac68d8965002a25b400684b5008a1b6c0108b8b160a02741508bdd0062257c4ae8d5b06e612ac2518023002600345c58b05041602f4647845b12d2001c25889670e8e0084679889300622de43ec895f096a011466e801d170a041c012882107920ecc0388bc712e200442668ca30175004e15d8055002602340a18863028a02cc23d8479078d0156158861712ba257c116837305122b245a8812900e601644ae895f045a12ac2518313064e02cc02a843101da08ec2484059863a092c3988224805f0d3c1ab802f170a041c0128821076601b44b88011099a2a4c645814f1946039202bcba5066e183448f833307ea015a025c96d0512) (ReplayFast.packedGroup 4 0x1ab400b803100661d7c3a3802112be001401d896512da10e425a8045123a08b41b982890956128c53e83190126002c41d88390ebe1ab4001891d12be1cdc28b80110f6a23cc19883a5188a1bc428f8385158e1a0c46483bb0301004631382d51661002e4ae804701ee101411d8ce3188d000600280070e8e25a425884b512ce0114018895f12ca25b4027802312d2259400281150062257c4b680070e8e12c425a8967008a123c0048b9306e60a24000896912ca001408a80070e8e12c4026896680030c64047874d000220ec00581790661002e018800912d2001c4b384b5004e1d7c0ed4001812e335c46b80010c96010c0ae40058012259c018801300661d7c0028ba503b500164b48007096200344b380091726004c3568017107620e43a38021006200cc4b2896d087212d4022891d12be08b41b982890956128c00d86ab066e1ed419883a5188a22b40028969000e1ab44b3801b00122e4c00b883b12da247419b8179066100164ae800512d2001c25886ad12ce25943558015191e00345c5889317ba002c582809d0542116c0188b790fb2082c3a38d1b00122e4c00b88251ab6008467984b5008a3374188801d170a041c0128821076601b44b88011099a328c0724005800a10dc043823b093d001616282bb000a02cc13583210126)) (q (ReplayFast.packedGroup 1 0x245c98001107a1ab400b40018012259c018800100661d7c0018001000a25b423f80188007000c5d281da800700344b4800712ce00245c984b10002) (ReplayFast.packedGroup 0 0x258c00780070e8e0004417813f12cd00064b4800712ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004006000008080002000000000000000009000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004006000008080002000000000000000009000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004006000008080002000000000000000009000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 84, 87, 157, 175, 183, 205, 206, 218, 235, 243] 0x8080004006000008080002000000000000000009000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
