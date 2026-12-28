import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b43582d) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xdc5b1360)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023f460881)) (.fork (leaf 0x20220430841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf55e3258)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21d432855) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe6dc638a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1378be)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba1540e815)) (.fork (leaf 0x15e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x136e664ca)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x113e2043e)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc6d8623e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e43b869) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xeddd4254)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121e3c272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b264)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xda1942682d) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc357f23c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe9dcc252)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1408d0)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13466127c)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf15db256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x125643484)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xba15426845)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x133836)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd95ab248)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14167b284)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b43582d) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b3364)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e440879)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf7de825a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xea1942a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe7dc838e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738e3)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x103e00260)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x137e684ce)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c436831) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x114e22442)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfedf625e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc8589310)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13365f27c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021e43a839) (leaf 0x14b866))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b826)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb8569236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x124898)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13e675282)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131ed)) (.fork (leaf 0xe21bc3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf025c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc4d82302)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11fe38270)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d416825)) (.fork (leaf 0x14224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x106e06262)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ae6e4da)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1478de))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe5dc4250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x117e2826c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1308b0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f84e)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12c8a8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13b846)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xee19c2b847)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdb5af24a)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c72869)) (.fork (leaf 0xda1ac3282d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb2362)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf61cc35863)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x5)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12d82a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12a64d276)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe75c738c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c728e3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcf597242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0x15626c45883) (leaf 0x151872))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12f8ae)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc758730c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021e43b839) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x16626c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1418d2)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdfdb824c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2bc4f88f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc3d802fe)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeadce252)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13a66d4d8)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc39853) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcb58f240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d875) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x126645274)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbe15c27847)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x12581a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14267d284)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x144858))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12689c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc4087f)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619430)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x4e01c)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10915d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x131832)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd159b244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1386694d0)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x115623444)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x120890)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124e42274)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1722dc1c837)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ae0e264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd85a9248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13f677282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23bc678af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe0dba24c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11361f26a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfc5f13e0)) (leaf 0x3783f0600bd1742d05603c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11f88e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13065927a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb5563234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1398c2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1328b4)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b66f4dc)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe65c5388)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x118e2a26c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcd593242)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13666527e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf45e1258)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128649276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdbdb035e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1438d6)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1ac3284d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x20238440861)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c460881)) (.fork (leaf 0x12622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129e4c276)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21d432835) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe75c7250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xced96242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11462126a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12f82e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc758723e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xee5d5254)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb6d66234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12263d272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xde19c17827)) (.fork (leaf 0x1a625c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b414)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x141852)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b42682d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b736c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345688d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc357f2fc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea5cd252)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x105e04262)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a66d280)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe45c1380)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19222424809)) (.fork (leaf 0x19a2344580d) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1346614c0)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125e44274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xea1942a845)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd9dac248)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x146685508))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12681c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023f44087d)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x110619268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x87)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf85e925a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12be50278)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc33857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x103e003fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13866927e)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x114a27)) (.fork (leaf 0x1021c428831) (leaf 0x14685c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11562326a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x19a2444688b) (leaf 0x152874))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfedf63ea)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120810)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f4bc)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12b8a6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb8d6a236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x13a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d418)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd7da8248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13ee76282)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b9370)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1358ba)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfbdf03de)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11f80e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12fe5827a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x139842)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b66f280)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe65c5250)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x101dfc260)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x121892)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13f8ce)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf3de0258)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b8c6)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xa213c2684b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb024a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43584d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdd5b324a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c440871)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf75e725a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe7dc8250)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x137e6827e)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021c436869) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe2dbe37a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x17e2dc578a7)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfe5f525e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc7d8830e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021e43a859) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a62cc49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c416)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10e1ed)) (.fork (leaf 0xe21bc3582f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc4581300)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13d8ca)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xee19c2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11a804)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14227c1081f)) (.fork (leaf 0x16224447889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x106605262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13ae6e280)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e61ec39833) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1288a0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11762744c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x130830)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcbd9031e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12c828)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x126e46274)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde19c27847)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xe21b42682d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e88d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x5702e)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf95eb25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc2d7e23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd1d9c244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x140850)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe3dc037e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13683c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xff5f73ec)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x133e604be)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10ae0e41a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x1428d4)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14227c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2026a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x640a813024043084)) (.fork (leaf 0x15623445883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf225c)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc658523e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10a177) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb5d64234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12163b272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x108e0a264)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe6dc6250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x13783e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcdd94242)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x136e6627e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf4de2258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128e4a276)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x144e82286)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83458342d9853a0bfa063c5cd05b1031644880c5018e1c42173c6af09fe190412f425990aa0962120c4eb04810aa63c982a8831f223c0c788e303b10b6642e81d105af1fcc49b87f685ab16cc2d642778d6a09da071cc9d01c6327a156c79305590b36606836d181d0ace5f68bf8855f310c0708c44854b32dc15242ad8a321bdc3c282ab9286092a154c52510de1bdc3c042a79126108417b40eb81d63302152c0eb197d0a8e23985190ebe1e0a150c6f711250a7e3ff87fd11450a463d88397112509de435887c84eb15ec48a857c84e71fc44a487f484e3144c274426f9126108417c425d90c60972136c34911e60d2a135c88f08420762134c8910e2224e438740eb997603ac65e42678b9e1fba132c4730f261bdc12542638c8a190c067426183a220e212fc85d04bb173c333425b8aea247c2bb425990b2228a12ac6410c7e033a121c2431119093e44686950a2e155a0c7c18f111d092e28c87a90f010926306892d0c1d091639c873b1145090e2ab891f0aa909063b386410a3e13a211fc75f0f421e1a11dc63d10ba199a115c765019d08a6449822711ee0bda113c2fb1125089612b8234844322343c985250aad080615b82b3019907fe4478143083a041a0dec2bb037907f6428883a83f7223c2e5860c83d706dc11a41e986d60d9c06841db86d211341ae41d98312223a0ebc00910d6207c42b887c83ab225c4208943107907463e187c5019d073e42d8896839b156c44641c78abe22320dec2b9019906d62e587c50b5906c64478615125218420d6c301060e03420d4ccdb19d504360868b66834304345b24185821a2d8a0c1c10d16c106060868b5e81bf037c541417f81be2a020bec0df14fd05ee06f8a7c82d7037c53d40f981f229d20b4c0f914e5059e07c8a7082cb03e4537416381f229b207dc0fb14ad058607d8a5482b703ec529415981f629420abc0fb149d055608889f082a704444f74151822227b20a7c11113d5053608189ce821304244df414b821226f2085c10b1361044e08589ae81fb268408980fd13250526089898e828b222c37041358efe24f43c141218ebe1e843be411b8b8a184a08cc89308360a74179411796f22dec08ac6df053e224a086cb5b00022d72083c187111d041644485d1028904064e38081139103ee52580d9149903e653485d114d503de52c88dd14b5037e53b80dd14f1029e06f8a208017002c5188a2101ea002c08781111462029c4f089f11406002c5198a19141503d64fa88d313ed029e51089d711922762005c115014e04444f9810f13ca04344ea8109138a03e407b80fb0202041407a800b19d2339c4aa400b8016258a07ac0f512e10416082897a820304044c440fb81f6266207bc0f7135103e608389b6814f044408781030212042c5038a0913ee27c44f089e313b227444df89b1022e03f407c8991132626344c080a712fd045e4d085691339045650e8a0a8227044c4be80d512fd044e07c89808223279c06d89e8821f040c08689d28207043c088810301fa03e44d189a5133a26444c9898d1302028c4bf4111821626ca087c10913810436086810b020e26d2086c1091385042e4d58003135904264dc80d71375041e07b8103134d03de07d80f7132d03ee08080fb130d0406082810112f10416082810719ce33944a9410780162582082c0f512dd040e07b80fd132903de07d80f7130903ee08080fb12ed0406080810319ca338c4a841038016257a080c0f512d903f607b80f9130503de07d80f712e903ee07d80fd19c633844a740fd8016257207dc0f512d503e607b897301f203ec66f8cdd129503ee005895881f303d44b340f781ee03e46708cdf129903e6005895a81ef25a407ac88912c9002e442895680130024486800a81e70024485800a81d70024484800a81c70024483800a81c30024481800a800f0024477800a800b0014459800681bb0014458800681b70014457800680070014456800680030004455800281b30004454800281af0004453800281ab0004452800281a7222c443889e81a32224442889c819f221c445889a819b22144448898819720b400540c98dd6001a063c6bd0005031635d800281871ae400140c18bbe001a05fc5d9000d02f62ea80068177144400340b98a1e001a05bc50d000d02c62858006815f142400340ad8a0e001a055c4e1000502a626b8006814f127400140a38936000a050c0070932001204fc007092e001204ec007092a001204dc0070926001204cc0070922001204bc007091e001204ac003091a0002049c00309160002048c00309120002047c003090e0002041c003090a000203fc0030906000203dc00908fa002a03cc461001101d61d0800880e70abc002407185460012036c15b000901ae0ac800480d3055c002406782a60012032c1510009018e0a7800480c30534002405f8296001202ec1490009016e08c800080b3028c00240578142001202ac09f0009014e04e8004807f026c002403b8132001201cc097000900d6049800480670194002402f80be0012016c05d0009009e02c8004804b015c002402380a60012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2dbc0b24117800e0be41f98b6d022e2df21f9c3f717150be61f98b98821b2cf40864159967605620a7cb39029d060659a814a800f12040c0800716660be45a14007800e2d42240cb1d08ff2c2423ecaf308f72b7c23ccad108ef2aec1fccaa702d7055c54941639476044a0abc3ef07f205ac0b18a5d1472055a1fcca85150d0fbe51183e593f2283a080c98d020106a64c5810082ab06a40aa83e519a105560aa8cd8835306a41f783e5199d0fbe0aa8cd681c7038c64d83ef1925038e0718ca2876f0edc64c83ef19210ede0718ca0834306841f88c4083430abc6264185830a0fc461f4185855e312a0c1c18307e230ea0c1c2af188d05f60be8183022e2e120c1c3f7172505f61f98ba082f705ec0be8117170505f61fb8b9082f70fcc5cf416782ce05ec08b8b8082f70fdc5c7416787e62e720b2c16502ce045c5bf416787ee2e320b2c3f317350436086816505f22d2a0b2c00716b105660d0815905f22d220acc00716ad053e0c2814f05f22d1a0a7c00716a9052e0c1814b05f22d120a5c00716a505260a4817d01ea29840b34149950a2a2a089c11302f605940ac8a5e82272a145444101829e0edc080814b022605241fc4475992a053464b411d81b204f408e439f847204bc0f2439780021bfc36c86c086df00041cf4355840e04a41b78354867b03541cb42d581b20b5219dc7fd0ffe0cf419d427781b204fc08e4009801209da138c0d704e10af615a82bd0242224a235c897109a1efc41d41b581b206d2234ca37146a162c44643a586be23e41b040898166035c044832d03820e920aec363118e0d7209dc0dd07c204ec0c9812b02b905c60b788d902e1119e35a800910521ebc43e40a581b60292232c613111d118e00086c088c31cac449445f8aae223222ec5591119075e3d381d684f3000413c40038006137a22cc7191121115638b8890874f036408e40e181c20e9a229c0dd0bc101be06b806e85c30b84448444f81aa00a20c5c18b111d0ac600282b087f70fec44a444b81b216b217ac2f511250ba6174889085c70b8c44844478e222242079c0f310f5110e38a889085fb0bf4449443f85e6224a21dc83d112d10d64208896886720e444b44239086225a1f3c83f112d0f8e41d889682b7035c274415187c60f9c45040f582b6223407a8a3f146a162c51b410b93ea14cc4fb40f5884605445108a0b142203d4085442f8f1e149409a442d857e0b04066442b8efa24ec3c14429956e187455c41b18762033208dc88f0c32046a05ec88f036202f430d80d287f30fe44cf415182a228a21f4c3e91961109e1f48cae8847054451541018202272a1dbc3b713b5107e307888e88331c4c448406d825a01b40f24417979e0c245e84415960a19d4583440f981a1dcc6074407960a19ec58344018f260c8c3bf86fd019d0ffe44784cf103a0cd21fec2c30efd0da631181b301a6001406842f996821acc59f42e596262c144768b06831b2f3c39f8bd082a70b94448414d884620944494111831a223a087c5030ae9040e44785cf066903ee17c889281f3035425340f786d20d9445040df979e0c645e8400b81ee0ff406f80f90212299c07d8153029a002c081810f0222291c51a8a4913ea282c1ff89f7146e272429c888c87ff273c4f183ff13ee28dc2b189d887ff27c44ef89ef140a28640538a2c829b05344ff8a0b1429054e5058153143228bc0058a4887fb2a1454740f795422a7c1fe80f715210ff60848a6302d205fc0b0ca85151904260b083fd02a228bc084815314350ff65228151145228845218a3711ae28d20a8c109142a282a085c0fd13f5042607e814d140103f60a883fd07fe042408583f901f90ffe08089cc87fb0edc4ee43f987f2266c269899c87f3224c1fc899d09a2266a1fcc88f133a01444cd4007969a001c5a743f7970e00145c443f3972a0b0c5cb43f1986e0a4461c43ef87de323c4088c8c87df22446468413191d0fa6656837f19550f9666580f319990556669800919a9054e0a68a0502aa0edc08789e0829b054c1f2810102990f961db89de878708ac06786ff0ef90f0609d819303190efe44781970086076210ecb05043a2c1a1dcc89704aa08ac41c43b793ae14144ec423b8b9e1a9411d43a580ee01ba1d1c793112e20e43bf86fd04a9062644886fd0f2612bc3884187912e2104421876504a9017e447818700be062216dc2df05b60d32134c89109761e4c13443a181a6036c068439f852e0afc13c4373912e1d5c1b943998e02092a1cbc515095a129a192c3250e7e224205ec88f066a02f43084389864e0c740684387881605ba1c1c04b05e50dfe427843f112d0de62bc80ad06ef16140694375837206ec066437390961edc42143718aba22321b7c8c503c90db6094819302e50d56103812903cd0d4e1ef83e101a10d46449829105f90d3e3a3875101a50b0e44a87030586224a056c579015a15d21a0c1ad05c50cfe10480d0867b168c2d288a28677200c3ff87fd1002034c2ce859f11450ce663a880518ed0cde16183fa866b18344474071911e224c153842104d60bcc0c380710667017c068422b8ece08aa198c6fb019d0c8e3b28322818b224406283238df61dfa17fc51f0ece1dfa16cc41b05b10a8e3c982a285f711241a242f791c2062a178c2f7112509de3d5827685df2af456942eb960a)) (q (ReplayFast.packedGroup 6 0x22f408845dd8a4a176e3c9877e8bb3013c03845d78df6116a2eac3151141174e1a88531085504de09b83a68b8704ac1f083c484ff0d241a6807704fe03322e0cbb911262f5c5ec818d174a11fa2dec85d086506ae55b8ab9035606cc06845bb872a02341ac43778b060dda2c6c89710ba061a2bec579123615f228ac6f70f261e0226fc89105060ba2269c4cf0af10a6e194829b09bd014602884d3112512760978345806205b2130c89710ba09821a1c34312020d12242c7a90a621df223ac58d0939060e28a858d03050abe2c682ae87d311d424241818a2206020b3c51102cd040623a810107d22c920bdc51102f51236288848c829311d40a4410988ea04220abc10108ea055a07ac47501e9045e23a85110202045a003c10108ea1444003447988ea040423c43e588ea04041f2414b820211d4288814b17cd0fce080847507e50fbe23a810107dd120e080847507d22c7a1b4c47502020da20b5c475020205aa0b1c4750202058a07ec475020203f21d0c47502020e8457d417f801605fa0d4c1a90905038e0d480e2876f06a41db43f183520fc2250c5150941127e28a849e830b16340c241a18b1a30a40d045b98a2a31522dbc51518ad147628e8521019d03ce3cc80f2828305041d3402d82da00b40b945ad8136130c1bc45ab81a6139436987f48b53107409f810688772174425843a864f2f3c1938bd08b4f2c1410d8b068b4b225c31e885f0865168e42e85cf0cdd168651b858b146915465f782cd0aa1167e23987828b3b0c0c18288a08b371e843c445998dfa1e343bf4597912a102c1fd4595911e09440a181108b27105c5e1859197462eb22c7cbd717b2105c5d1847e82d30a443d4843e801711d40b4800b0a862a8a005c1490015145662787bd18a111d652c813114b506a623a889482031454080888d097a06a228ac891035200f408045118a2a1444448458d985a30ac1c2888c82b714ac27f815a8a5f14bc26484b08aef10a45484041880a04bc0b6402b808200ac22744dd832613722b8c5050a060d722b6c2910f4a0d8a2b5c52f099203e22b4c29506ce0572064c0c90fed158e295852f019d14362c38589114513d6286888c84db020427a826c8ac3034c26283788abf160c27c857a8abb224422a8459097a20440b6427189fe09c214cc29904f10e163cd83851121156e018844e8ab3140c12d42498492223a064c0c90fdd10ee3db843a8a6b14d422c4557861e03422aacb050cfe2c1a2a9c429154a05922a8cbf30a9f300460940fd941603f22a5cbd70a932eb45e14545956e189c55c4543956e066c55c40a9911e040c2e780a88a7f2be429dcadd15c9072e5828683160d07260e481cb019914e60df81c1019914465b486cb16d50f761ee8510815302a4232453592261152296c44b019d14a66028c168a2b2da41458b6a8a271744333451187b62282287cae515f10306276815a817f030405f866e8a1b12dc2c2837089f7160c27d857a888f224425d880f088d142e2e7850310c6199a283c6950a0d0a7e3c58797053d14262e3866e8a0f1794346450182de236c0ba44f789f2160c2c044f3895e03e2278c5ef0bda033a275c5eb0bd2033a258c4b101f10eae1d683ab019913a6091813f074d139e06e81e885ab17a416a44e18f721eec067445b8d86118a228c7b909c1068e228845b086506760ce81a303d11396400880301a5138e0cb803702e10bde44782f703b11386362839683630ebc0d844df84fe09e226ec12b02e5136e140827889b3064c0cb81e889af04f41d344d5882204bc0b644c78326065c06844c18f7e1f0406744bf870a1e5444843098612224225cc403056a0fea0c1cc53185e060a259cc11183d12ae5f88c0289532fc45ff448197a62f9a003c007177d11fe5d48bbe85f32ea45e2418183020be223ecb0b163d11ee5858b2488f30e8457a447795c22bd21fccae115f50da61b48ad282af055c55743f7952a2aba1f9c1571551059654a8aa88297045c1fb8bd4822f001c1f98bc0800f045c0a58165000e2dc208bc1171755052e1f7814b09022cda1f7c3e908fe2c821f4c3e508fa2c321f2c3a108f62bda1d0c3a108f22b8a1d0c36908ee2b521b4c16b07f22afa0b5c15702d62aaa0abc16302ae2a5a014c00f001a0354025820100510c9e19387410e860c741d042418c3e06ac1b440c78122020c06340d781ae13dc120439d90ea1b3a1c6c875102d044e1ce838c81fb03f4512811307de28f20b1c0fd02c60f9451340e381c60fa2241c48307d1129e6388c80894b31cc63f44a398e231fa250cc5918cd127e62c8c64893b309c0d0449b9812306a24ccc0b1831125e6048c18892b2fb45fd449397962f7a248cbcd17bd123e5e68be0891b05f45da410d96560432245cb2d021912265818b16890f2c0c58c417f95b62bb2005c00b159505a60058ac881fb05a407e89fc82d327e45094155998605520b0ccc3198d03d607a8ab2829303d4558400b81ea002c55a410982922a6207ac48702c205fc0b480f502122992243c149153912160a48a9a82ab33140aa40eb997203aa1f4cca907d1109e653842681c7322c07144839912038a1dbcc87076d0fc664283b6834330d40d0418598660612157cc31055e0fc461e42af855e31221fbcbbd07e7045c5d3417d96ee05f20bdcb7502f5059e5b9816685f3) (ReplayFast.packedGroup 6 0xbbe38482ee87431c2408583a082ff1c240bf400b8e12002c56d8aee81d7181407542a58c0a0a92398c69b17d11cbe3848ad88e5b1c2456b472b8d362faa170c0310051052e1c282e0824b04941d341178e121a6c085811709021c340a5472985d62bc2391c1290c9601a40f2471996222b7423b471786561a8a38ac213114111ee23d814e86b70a443d2835a8e270f9c4a386a289a71ea4269471189fe1c12336c8970eae19b2387c12f0d8d1c365dc832517751816659886519690b9657f82e4833f1814449419d833a067c07b470b89e21aac346421b839a24440e342178436085c06844d7824a135a384cacd038a2b3a171c037060e0b8a1a0c03706811c1e30e8c6c8e0b1bfc38080ce8deb0d5437a470388fa0602312c5230f261bf43c042e985120ba2254c5230e0218920c1c4a903051bd619f80d100fa079a379c36111960d8a08ec12702391bc60858a210b4205aa0b1c10b02c62232377c5e9178d08460d682110b39058e2d0816289731bf425c450b8a061dba18fc89305260e4c17e40ff8d5e142a070c0ff063e0382375c371039a195401e824702d913ce29184f28c0f181c0f486eb01a11bb61b5808507491bae1a982b087132f3c1c48bd08dd302341ac46e7829e2c3c59146e5865203321acc35912020d6a0f5c23903d515462a880588ad307a42b4835f010a0342288c61f083d053e288814e830314440c041598a220562245c51109150436288810c822f144408b40078a22001a0a5c51102951436423850c8dc3115c043835c8dbf0a3c13c46d7912a0ea420283fa87b3050c1ec403b86c600ec1ac46d58456036429746d192861e12156c7a905591b3e197813483fb225c3ab81fc8d9b04bc11c853900ee077a365c89710de1d7c21946c98a2e1a4c346453b96260b9420a853a8d8f11240ef46c586fe21340ef46c189921482314cab70c522ae235fcbcf0e862f42206c40d1022224235ec7ef128a1fc235dcbcf17a2037c2ab45fd800a034a2f1c20703c916ce04180910bc616cc2e481dc84df224c0d6826e841721bc2fe42058416081445046b9979e0d3c5e846b791261094027843e8d6b176c03680d08d5b173422546a3865e10ca34fc88f04a207fa288cb31048e2cba07ac51101ea1a7455640f581ea2b1234ecab715722a944738aa28d372f941978be28a43148427941dd898214b20a0c1b9076a05020ccc8e903b9008e012802302e901560a6841b0fed00fe0cc8195114100d6068833f00fa00fc02a803501491a4654883f715822b0c2a18aa302c91a2e28b868c881f304c60a840f17fa12a2342c1e50bb601a40d644a181f213cc250468191221b0c22345598f5a156233ec1e50c5723140f3461583d20d2a244c7570911069603e80d0833f067c0d281e88c1f1d7c3d2877c8c0308e41b645b7960a085c583434b869623141a644a1807a2242244c84b093d121e2448487160a2c1c57e88ed15e1117e197842a816f117405b845e893f225c1f18931084509de09382768343068425041678342127a0a7c14f02cd05260a48ac48a2303d456344a18b6e12820bec5b718c505ee0bd851102fa2eda2ffc17b176517a60bd8bb0830b30940c245e7845217fa179c2d711261fdc3f98827022a0bca038c60100e1178649986148b5b225c0e285bc8a5f10b406681b10c5504de3078894823f047c09b44b98bce14ba21dc0990b590ebe21d8896857312e444a4299857e0a6214dc2b907660a6a19ec4c906790dbe3b285e085030ebc194828106dd16c631885b10bd2112a228c75508a119ee14588870d990fde1f483f68cf31e3c28c87828cef0f9c33ac473112919c642d84228cdb21441f3466b90be0f9a332c3b3076a0332331c4f10d19197612a843a88ab12dc22a465b9096225a32bc0d908e916e629286a50c7a141a14cc3b3053113466118184847b01342274237847a08dc4504475816602d4066431788ea127a157c313062e2282028c16b06d20bbc2a18aa280730144268888e806b00d401c81e2834f304c02cc5b918420aba02bcab7034e2ae202ac05500b2078a01fc03f00ae078a32ac88d039a243c1b846538d4e1a32190c5a111190c5e5e7831717a10c4e5e88bcf06260c84259c893031a2242192cbcf11fe2f4218bc325062e224a0c1c4b3030519462ee83318dfa0cc2327c04f111d186630c888e8c9b1ea42ba464b82ea22ec0b945db83be014c0f2452795e2105457c8b0e87830f04447423f8a4e176a090c121124208fa324c19702ed191e3c389210ef919163d08892867f081c19f463b8eba1d8406742e5962a0b945788af88c6f224c15a81188c6b1edc27287f685e31d7c3d2842a81f7224c07d88f505e118ae14b832909b5189e05a844e8c4b13342f384ad895a03e22aac5550396034a19ec5e706790b8e448815311e20b8a310c4bf0f0518762db8c608c331084083461586461dfc37e82628c270a0c068461191e20d22307c4210971183609887de8c130d7c47a835c85170a2c3658890866705cc01683328c0f0a1c0684605809e0a9a301c115053a1fe449487f28bb3223c2ec86019126223c023842105e200cc13545ff85e2089c0a681150fdd17f631e885d10890d0644882b5068108ee282808d047516ee1ca85bb06b2141411d44638db6118a2f8c1210f421c041e145e18f7e175a2efc88f0316))) (q (q (ReplayFast.packedGroup 6 0x75a3f3c88f084213e23f0c41d0b2d1f7e2e5852c8f17048c10781e48e5323ec17a4201819a080411e45d58baa223a308c611068d1b461f4888f154a2ab43ef453b95ca2bfc29d44b1819e158c25843a18d5e1464267864c86c7058c1f48aad0ef62b9c1d0836302010f8e44b886f0eae0f8a22ac73d08a91b2e1f2878a86eb06c41ba467391260bd447e822688b71b6422d406f80ee01ba2dec8970c7a16f22abc247025e05b2293c89710b61b2a1afc35f0522118227cc197008e0bda23dc85d09f219ca177c6d10a2904060b183e9155a1dec0b282ef0a4e2b741f281010e5211ea08cc3950231068e13181a28a0f1aac28343198632155a356c1d10d591cbe36d876e8d171a9c31e85de861f0c04187420b8eae082a335c2b3092d083e1808307041d04e609c80d08bab00fc0884311867e0c44102421d960a2c1c10e873904260c442ea420f842a083a187c29305f9037e3ba872f061e037c127c7390e0507f6040824e83f3225c319886f03f907be0f781f903c904760dc811c86eb03341ba811c82ab225c42581548bbf1a54345406b912e18f4335406380c601ac2ef45358a6a224210ac219042a03423efc5430ef51f4e64183f08f8f1c9c39287b08f8b013407d47c391220cc422345758072013c2ba455387ee1dec2a986548f7f011c3ddc30701f51ed61f3894907c51ece58781588bfb19fc2fe82168f631fe449587f48f5f1a9c2af466d912e21bc336414d829a22523d6cbdb092911e6505888d144211e42d08703082a06023d5c18d17491e8e202879f84721e7a12fc7b7015102fe33380bf0cdd02a642e888f0b9e097c2d180a9017f02bc05f479f825e05ca3cec1cb0f37169c2d945ab8d76036c35c42b791220adc2d5479991262eec20b87888193148c26040bf8fee032405f80d28f2f133c326449f880a04bc22483c482ab130424f40eb81d605523c6c78f0ac11e2e20a847a8a4313342904185982606123bbc88f0d561e3239dc5ff178d175e3c586b8813b02744474103911e1a942f784c9020514b6278852c89c313842eb80ce8417212c105472f9776224c5d7821117862e8c20b87748ac3146439d409d89e2033c26686a50205026e42e809b0d4e02742af409b8ac2026a396c70511250c765d288910eea1cc45e78bd1063a11fa388c7110c991cae07e81648e2b2f6c3604559899e1abc2ac420b8f6e082a293cadd15ca0fe4293459d980e305a0d7cab7035e2ae2108c2f90eea1cc40c68bbb08fd060656e83e50e061ca40c0420f8422083c2ce46cd960a2c1c10e87148b671ddc55b448b956e187c55c40118022003436643ad812a18fc2d94277875a06fc13b417b891605ea086c10d02f51236245848c82c3043424640eb81d6058224ac72b09291c4e3958bf68d831cac5fa414982921cba07ac0f50e5d056659481588cab2b0c39646398caa223211fc6f7047d0b8e17188908b531c4c44b44f38bde1b02244c489112d086e10d888c89071bf4279411f876a047a16ac5a9111d0a3631c87bb0b9a0b520a2c115028909e614682788303120c0c042d180fa0292167c2cf05a1053e587847a820304040a7479585de0fe23c8c4770e9e0bba3c6c4c90669153e2a781848d231a44396473197b21cc21b1c415161d096e0ae83630ae20a4412d42e1816a0b823c5c0dd0d751d1e40086d30ff11d0621d80d28b5700c40a9409b8142026c04f85aa88fb05f4636431d8e820c740c0874f05ba11f235fcba51122224c5dd84170e8d18165e78bd10d7e1812262c4c50af917064478aa50a860f92192c731064a17023c4cbc30ee91e1e12981ea8a4f149c1758b0e8f0b2c9c0ac477b95821cb226fc30109bd1de629c87348eef090455c4203810e080a3bacbd70e611dce5f98c008c5b18b40ad476b86020ac23b4c1e111b2078a1cfc2ef15cd0b7e0db839e85bb0bbc23b416f85be0b740b7457f89f215fa3b1cbaf17851d865eb873117e51d5620882df02d90c3e5e7830f17a1163e2c787308ea708e432547518e7200142aa474f956e2ae40d580db0c3d149e5738526893b08e424e4719806205b2293caf10a4e2be438c474d9802069a3a5cb23029d11e6505888d1442168423c454b8a961cc21f7c3ef0301120663a880518ed001e003811709021d2620b8ba28e8f11fc2404273822a09ca3a2c00506ed16b60e185ac8e87049c1d34737813a1cda08dc5c9089502f608d888f01a6130c05e456192561582311caa30c46223a39dc7a90f091cde2b0855e8a972eec4498891174a105c2a542d185a205c2311c3f30c4503e626680f88c470bbc2bb80508b1f2eec4498baf1786163a2b0c09b013e1cda2afc55f0ac113be04d8560813b026404e873684e313bc138461f8c3e188c0694141824605022bfc09f013a0ddc2bf89170abd1ce65828217160d1cde27287f905ae1b4c2e380d28e6b048c1d347338b8e0b5a384c0db01a5052e10d814b0399195632a8371097a05b234dc0070901189e02586268c0b1d0406944a1899a1282213c5d105ad0a9621382a482171d4c3d2867880a31c24085805089031a6c240410182161c2408044958d361252159c69b0565055e0858156800f042c384800688f3042c384847887cb042c38483e487e7042c1f943ef82161c241f7448382161c24241436982161c241b4416b821605aa07ec10b01f9) (ReplayFast.packedGroup 6 0x7e644b81f9129219b219ec85f057f095421941e788e603aa064c51f0191077e447804f0c3106d65dd8893091e124c3a485e88323101409781df01020732055c553152202ac3ff83e902c6282a055c1910b42091c2a98a910bf217cc2fb85fb0d321a542a380ab144217d455c877b01fa0fa40ab8a0a83231b440b18a0a818b0c3410240ab912602ac06282c111290316161833d0a32224c44a8471056a11cc15f8897112214e43c9822509220ff2055c0ab112e11c444a40ab91260e540278871112a11c4237846d0842067c2b080ab038a06dc29c81b505ce03543c540ab8a32089423a80d9024602ac09187930c562242055c7830102077c0f3837f041e22440628191019e08ac05585ae8f070dc42b387830ece192431588908f1708ac130462b841e18ac3c54547902a154c54884a90f521464409889710e2205c2a3815b075a0f0a40bc519095204d41d6822a902b1b440b18a0a902711c444a46fd819a0a5c1b044f38dfa13ca403c6af100d204619783670de52026197836b06c11586449829710110aae155856090171abc27b415d86c2057428288650ccd202615f843e900f133c3d484f68aa7154c0b18a0a8fff223c55184290c351e2629d87848ee31e4c17f476b8252019c0f2473d802a007401a468b83d21ffc06846238c4611da32bc7650e15124632b822a891f123c248870d178d198e3c9852510de0c8c17f86628c87013c210843e88c3224c3d486d90e0a11820b2c16302c918a60a1827a8c2f225420583fa896f066c30b445588aa1cf425b87708c372ab43bd41758106024404a864302e9149e3db85268033007c00c876a8007186c00145a995fa2c4a0c6c893177206343c4410f8d5e043a296c1310c5614b21b2c38f06ca1bca195c32f065616a22a2c4eb0d1513be314854487a3025c1e840f38d2e21a407943d1813213ba080caa5111e2a4408043cd879a0f4205dc08701751f962de828d0d1617ac11540e1872203823b5c1e905061daa306c1310c1a251c3f247598eb209c22b5c8011006157a04dc7b70135064637e856a82e7011c0cb819080cf019c03481728ea700e40ff8894868322441aa840b0682137c06841ef8e6a048c0f7427b84f6223a3a3c023042d193e2e7864f0f7d1d163db874685eb011417a46eb911e013c447813f04f71094083427984f609e236fc01f003604a426387528cdf224c5dd86bb092519263c9866e8bc70c0418380348203150c0804501825e00b2096c12d0bc5136620884d889bb07a430844d989ba13640f480370a01142611585dc838f04b41e24111833a04420a5c1c7029509f633f850884531d1406841cd8dd60734448403384fa1b7a017c0370c91008e0118229006600ba3f1c89108160ad41714771926a10623b7c28b051213943db87e28e331d9c3b284ea8e13102c0d8812f0e31158e2b1866f86621e022adc2bb0ab502be33780af0ccd0a8644a82c307f6106c15045d98bb2224a27ec4fd0ee21dba2a2c5450e1206aa329c63d0ca519c63af86708fd7085c2d14193875a033a0bbc0cd03620492095c193025605da218c37f086210d23f0c893072a0a7435b45f190e21f84041807f0be110e60e2843887a30f4408347e1811e020c2b1467190b619c449784328f7f17442e786188f4f016436ec2cd182510e621c843285a3021c16846898a661a2411a46cb829a0fea2d2c64711191576292886d0f4e14520fdc88f099e208c0fd438b812a024409881dc8273224409c84588437045436e86f2838f071c10d803d807a22420f0c44903c102ee00d8015065e07a430440b1817602c433442758a321e9413a42078106081a0a4c34f0b4904260a48ab701ea042454888e515710e1644683850715104e448841310290446088888e89630cc425845358d9604020a5c14b11190da629a855c86c70da41b146ad81061ab206fc0df11251ee63f0889489f313e4447445b8f72116a2abc6950aad118e3dc846288ab1154448430f861e224a08cc1191125141e28b85068a4317bc29046918f7e224a0adc76702b51a0e3f58894823b0ec408e45fd8d0617f22a9c5530d211ffe03e86108ce319c444b46b5803200540d5463985060d9c1a541cd839a091c31c41a390de08ac0d1402785fa009c21f45ad825e08e42d686b48ffb225c42e83b88ff3100c1fd47b58f6e19c2286c8490a1916fe4a384328b5f1ed444b452d826216d40f241758b7e16bc296402f805e05d23efc3550069081e2e587df0f961fda09dc20702750666097844903321c3a394c3a901a20d4c143849e8b4b08e41718034888718cc426843483b3011c0ec43bf911e095c1df41e180fa078209cc9110885044617b8111008e04e21a4c07d06d60d22215c893084a013c39486b685230a44215406b912e21bc3af806b128e16921f1c84b07c51fd61978757069510be437842e85d3224420182e88fe306b4107843d80fa1da21a8c37f087a10d21a7c1b704720d52184c09701320d3c184422791260a441a888bf044d1b0e148878088c71b0c231415b8c82056a1aec1150dba0d723f7c8970c5e21740ea467990461af2309c0450bcd0d363ab8678868322442058015002e0d02185c4bf03d218441a6807d0c25081618582048adb0d9c149856c8fdb0744067822b072d10be3ab842e8fd7108415a85968fd320441fd46a98d52)) (q (ReplayFast.packedGroup 6 0x1242ad409b8a4a1ea404d440f90de1dfc17f876509e10fd6352866283f30ea422b829507be07e21a6c87308e20d32045c08b0e050fb65d6818c83ff00e426781fe87b3033c27584ac86bf1dd42a8418f97fa0b3424b40438086063a1aecbb911261cec1e94325900a0062050c89306ba0d7a04fcbaf17860c9204cc7ab0d35007e583867f1609007600f801d0249025e04b809902a5005e04f80a102a5005600a801702490f4e38a87ab00e50d3644b885d0619060e5f782cd030507261a68af8827b072409e8176871f1e5415c438988fe2fca1a6c543073d0d1e3ba85fe82d314944378168867f04943ba43378e760b7a039cbad00e5041e1e983d5020d0cce1cf879480e71a64039430d912e1edc22142f991260a741ca842a84db0a7c22e423384662c6a0b4c75f04d902de05b816885ef2bc4317853e82d32a8c4478a21111a282c2d083f302d10b7e38a85930d590ae617586e6845b2b743954059845a0162148c89308360cfa143c41515ba14ea142c51905e109b63c9859a84cf2ebc17c424190ba099a11ec85d0a5508b620785f884470cb4372422185861e02103c4250df5081623b832083f310741ec4169944211a41c7415f8816138a0a9c6b90c0a224420b8892824b1aec1c484b280831eb402084948223058c3ff8a9081df03bc21f40c1853a115c1ca86e8817b082421e40b79546081a045c4ef05b901ce38a86ad00831c345e140218eda2fba00dc2390a01003600d842107ea05340068471112e08c41118473046618f4010889701b20104092884d0ba216bc364822a80831d0c09381f10cf90086037852e8037003411882330036224415c806f0361006e0068471112e08c423982330036008444685dd080a0cda010c06f0361006e00d806f0361006e140806f019a1b5426b888f09e62232006c231044611b42378233058200ac0068449025a00d444680210036010413280fb061a081416f404188e2225c4468473058208c400682330056088c224812d006a0a4c010801b02d20d34227803d0a62224420185e3093a137c07d808b097e1b3a00dc88d04660b040068449046200ac111812d006a0084227803d000a14c40a683ed08420104210888f07ea05340068449046208cc160802b044604b401a8021111a0a1c149853108e2225c239826500360a443398073093d010644884df093a12fc34a80b7017900864468005058203542988223009a0084447855702221e4c0608153111a02dc2fa84bd0081054e0a683ed017a04bc0b640c1852614c4238889708da11bc23982650f260c8c131870b0ece0a442e980c105bd0446448840302a503062a38204801b22342398471112e18cc00680d50a62044427f80c08223225c3198260801b11c444b863303f20b0400780d5001a14c4140822d044611b4237847304660cbc3b387650456074444686930e16223c210804d047a044408382f7007a17442d884050402057c4488265044203ec040826d00ea00fc226844101760d1c143833283fb05341fd401b8eca1d9c27881b708921494437879309e6098c11585070e16172c3d1824708ca064400d85830481022e26e830b03f901be045832d00dd054e4488301050a054a05ec88f0d56179405e45958752106c15a87f8871f0e7c2bb83f685fb224c181838f05f900962ca80250d3d155e2028556807b12f401e416382c61dec32a869d02c91cc616e814e8223044444742bf90ba0afa395c7950dce18c4389c2eb0b511bee447804f04ae017a37cc34f15e11bce51085a107e504461b5836702211b762a182dc8a8f224c14985468da3224c21687e083bf223c12b81de8d93223c2f787768aeb1e942ba433f853a0e541c14315840a0c5419f43118f0a06d2102c20506210e0e449842d07060332360c16505b916a657882dc8aa7224425d8793083103f607e877b0caa1a7439542078b522ab432a87ff15221caa0bfc3f7073e2a442148552821b05fc0864095812a081a0abc5a902ad1ab65ee86c08bff2f74389449597ba1252247c5ff091d1a662ff8bc88bd317a4247415996220562318cb110e9504260848aea8017042400540f581ea2ba229ac0f515d50fe607a800a80a301441fc447780a211da1fbc05115cd058e0b183f687d3058c1f440fd81fa0fda0aec6f302b9147e318851e867b0cf444b4461812a11821c5c08307150d8e1b185348b7321bc2dc46898a32201a33cc75f10110ff61fe888e8b6b1d7c408452d8b6a14b2338c7b5112d006e00d873c8a4f149c44b43e387c6225a05dc75f0175110e221889689bf137c448466d838a1a22321c671112d152e31f86ac81bf037c2a542718eb609c200cc293003105d63e0817488731ef421c45218df21482231c6fb0eba118a2cdc6f70b3518ae3db87ee821b121c3c4810c8b5303f41f4441595e210542d4461981ea002c57584868bf7104409541fb911e17b444786ab03f50fae321889287c31b643fd406380c60fac1f0814d0f61103e255840e813b223c411809c88cb223c35284648bf32fbc25586dc8beb223425d80b68aa7150c44743258f320c943ba42d184120dac168445b8dee1d9422d454791260c3417e452b8b9e19e223fc7750e621c3423f451f8bda1b22285c52b09fe1e5a1c3c239070d08060668031040109c632082708923218c28542fb80ee0bea1fec04f04d5) (q (ReplayFast.packedGroup 6 0xcf438a43ed975a14a45e184d10eea1dcc12943e5810601fc291840084c3024431f826087bf022429742df8e2a0b7c00e80150e721b9a18eca0b063a2232129c499034e0c5c12943dd94161bcc44642f5853a1bb418c82f50c0d0cee600833b17e50f4e56e811115ca2a8c4478a9102ca12c219dc0df06761dd21c7c7ad0082105c2c8433d95ba007400a80170e721d3c398409f813e225c23888948677007400b8790863b28842d08622803f2ee444987850dde0f4c38a86e7003e0c9a0fdc7b30e26056204ec88f03a207ec04e419787da2fca04fc09f112903e60cb80f8813f11cc04f41698eae05a43c6425986760b5a04fc09f112622343ab878f0a3204d2129cc5d09ad081644785c50a21068e10481e0819304d4064848882d309c438240f99546094c447409f912a027c2388896813f027c44a40bf9416081204fc09f11260e3c446809f111e18f4352886f0a4a224c2388259017e223404f888f112616e4205829b011211c4437823901f21c0437f833d03b903e6447809f08e221bc07c85ed0bde08ac0ee40f9813e02fc446888f0b721494437863d0d4a224c23881a308160a6c04482390d1a153407c831d02d208aa18ec09f10de077212cc4d30a16133c18e85890b0e0f7438086ff0e22130438584f10b921a5c1ff825887bb1ea443785250f0212142a08656871f11c4447823d0db221743db88230c7a21bc0ee81d50ece025404e42598a1a09640c3434582b613fc29e8580867b18f43b3822b09e205a2131c7b30b4e0cf20eec7b70b79068e05f888d013e223c44985b908160a6c044863d10de149411c840f026a0bfc0b4809f0eca0274449416981b217241c583450199035e49a8368817f223444982ad1121026e448852108b6098c3db882302d21e4c37b843d10de1494352823d0136173c42e81150d8608ec31a80bf06b2035c0db81a303ea13c429681dc867b1ecc0ac81cb0b660b7218ec85908cd094e23c879b0e05084e56e8aa3111e053c3cd8362832f072c381418d98be113207bc239089210143b5853e813f225404f8471112d027e04f889481c31edc41186af10ba1cda04fc47317de282c1f48add01ea044429d8b1b0f0a223c572888d01c216845108aa307e6045c1ae82cd112615645fe85290a321ea435783a109fe1a24238851d0816043423082b30932133c5dc80f71522307415684d1174a06845d68bc310461edc42e85cf0ad6107c3fd8c830da6122c30f83e50f3e027c62d8bf30e9a0fc207bc4a9075a0f0a070cc83111e224c4468add1416044457283e901ea14ec58d8785021a147419e8895183a11c443880890472065c641888f1126223456e8a0b02222b941f480f50a762c6c3c28bef021a1184159851d067a225460e8471059a2ff424b887101122a8c14d80f715e22be407086e706ba14a426881a104a62a440b28213065e0c7462d83f1034e30045f983dd0319084e446889310e22254238885d0f6e10cc320863f0e0a1ea4323419798d208f43db833910ba173c12986d305ae084c402819705121c2424f419798b6065c258838f0d12122a1eecbad07b70ab45d2431d881608e422482890e12006c24f85c307be1a2a0c6cbb91786224c0c6831c84a7173c42e87b7104612a41d6858d0ffa08ac1cb40e1911e224c4468add1416044457283e901ea14ec58d878517de043423082b30a3a0cf444a829b01ee320c60e846f08da11c41668bfd092e2ee400f85b701c20c9c62d8317042612c41ae852909a20fc40d38c0117e61dd45e18bad055a2e92109caa3141605941248a9081ef08e412940e1960a2c1c10985b70b4e0a241d48729093e0f6c1ee80f706fa0382129c1b704a6050423a82348a7f08e4097801b0bb61ca219ec89310e2225423881210e021bfc19e4397872e1b643e487fa813f027c3ba8703012e005c2aa433d90e21d7c19e8255128e129228fc2ad1749135e226844f82fa113a08bc4b109ae0e3c2bb805081332ee44498099022d14764488893055a22321f8cc5d089a0fc20c9c4a903250fc619c844307e112ce1d684b28a13148428445078c82074412a45018ea21c0a0e8c6d903a213be411824089af0ae425844bd811206f2124c88f0b9e208c26786af049112ce06b80ce89632bc457c86e70f3a1caa088c3e9022112b626881a102fa11f41f8c1a918f60fc40f3419797de11840cb446b912e1d9423544a5912e1d7c42f8676832f0d7415984548087065c12b804288ab2ff41668454893707bc0f343ed813e0fb2243c2570dd50cfe19f8c0088ab125c22a44698f5214642af41d98aca12c20cec19d03b207a222ac31708a9113e0d4844e88cb150c30d41578a86055a22ac52908a9110662e844088c32ee444984930f5617a222ac4a309a206a4383844f81d631ec1f8c3f103dd05f60be84a4889b05f463744438c3a1292220c61d18dd0fe6602849a854b0fe4243400b8016121a0d4cca50351038e65280e283df3294152409581220252050c609014106e60dc81ee801f003c3bc42bf857e225a21ec45511210c56314888e818b031418a4207840e223a160c6ab0a3d06ee049846080570b04015406f837601ba215c595112901461fb8050884b02442a54337866e0d721fbc16307ed0f6628e83d882af055c3bd4415856612621f6c89117460fb219fc33f17e50d361a688948093) (ReplayFast.packedGroup 6 0x21bc448828517fa1e4c29287b702722e8c447834d183a0ab444987e706720a7404b807b18b6320c0834139912e1d5c2f083e2820f0b34175814f17762fbc101834f024903ce2eb815300fa09f43b440c588e613e43ef40bb9092203407940b398d213ea055cc5d089a0ce42274097825e04ec0d18728810f04541c1407b88ae021c1b586e106b6117a02bc8970f6e224440782690486015c3e485230b19019e4478891090e099404486d080af22443c986f70aa61c741774041928e0f9a001c5850612000a01dc88d0076224c44884c5055a225a01dc675111a131444b803b050a224201dc4c5112e041c3db8239112a010433a803b111e223442e805718b604bc140867d00ce01ec44887930dee08f4121871b0f9e0da203dc07b0f0e07c420c407b820e2b74505803b02222b945788af9098a225c33a805718b61edc6418bfd16362e8c1f480f50a761e142448bef059a2eec37782df0a522ff458d8ba314160fa40838add08b6058407a81110a761e142f484c5112e1edc2448bef05660b3424b8895047222440ad805307a61522033c897089210141ca88910f26106c1d480f70542203c1d68553088e1a043b883b90516064c1f285c30271015e58d8ba314160fa40838add08b6058407a803b022214ec3c285e9098a225c3db8239008219d42448bef0566217419c888f17fa307444688910f26019c3c380c106aa146c634832307460cbc641845500ae1c543778bbb047a1c9428a4067912e224444682ad112e1edc2448bef059a0ce44478c1d111a225c5d18a0b0186320c19d4057812e036c09240418cea2c6c50583e9020e2b7407a803b022214ec3c28a21111a1684572888f15460f7408b8ba3098a225c44882ad17761bbc22d81610bd22eb4020818f178614645fe8c1d112a1e4c11c832304e22fbc16680730a520ce43db885d0746320c02b805386722ff460e8239112e04bc20282af0d8e056c33e8c6900a6019c256812506bd015e62d84550a22080c634845706aa02ec092403b898a225c0838239112a01ec33a888d112200ec3db80fd0a361e4c191885d07461d9c2448bef08de11b40278395067231a46418421183a2c6c5d18a0b07d22b7422d816101ea0ab402b8bbb0ac2316c23a80d9024608ac324867d095e159c1b8845d010202ac362853b03aa1e142f486ef0566115438a82df179e031417b407b912222343c984c5112e146433a832316362e8c50583e9020e2b7422d816101ea02dc17287850bd20ab45dd86ef0b42288401d87b7067231a46418543183a08e442e848917de0acc02b8c5b08aa01cc38a82df045a007400a8af900a20f745788a91154a0d5401a84b904aa10c202bc107098a225c3db888d0a3222544488793047204bc202844902b61b1c33e819100361e8c04085830b0a066c11484e50bfa171c22987db0fba1f540c4858c8077225421084c5112e2244446803b072a03f40278675016602d433284e900ae10b437b823f0fd2111202bc0b30da100ee2628897020e1edc19c8b1b1746282c1f48add08b6058407a80b705ca1e142f48891111a0ab45dd85190b42288414e8c83112a10845fe8c1d0f2608e442e867508da11bc191827107462fbc1978767059a0abc1598c5b00761444128814303b2115c1aa836502e6049406882030ada015c28e85628077282c1f48add08b6058407a80b705ca1e142f482b3059a0ce414e84210a862ff411c8aa507ba08b41018bcf0626069403d8195049a175413583c107aa0bb401d81248a3b0eb4548451197fa0b345d18a0b07d2116c0b080f505ca1e142f48bef0566125c18b8bbb0dde22342d0889715e2030c57c8a9105be11dc29480df09a215441f842718a32225c3ab859904e20552222c32f112200f408c873f05b10abe11c815b01ed07de26885510a21069600e8015055e07dc222867d0ed204a40d2451389a214460d084fb88fa19d42274419816602d40bb42f5867212b2103c78b112d04e619782f4820f13142704043911e013c12b8395040e010c0838568807b22443c98419027200f4257828b04560a6406c80cd085a189a270c897109a18aa26fcbfd059a153a26bc1df0ade15cc28944d384261342262c471112912ee25587a684270b342ce41cb829e072c10944b190061cca04bc395012e175c272808506d6180c1b044798eea025c23c40b7911a16845108a0b15ca055c05b448b810208a2242ca9107ee2b7408b8100874f1e9427d40c3875a224425c822b0f260b9c3e180cf0186138210ac3dd0db900ce22480cd044600cc34541f7802a08541574127824e06fc1d341ed83da07dc33e43ed8a2e0fb2212c58509890fb6353857e84871bdc3e380c70c8e189411542198b6a0342101c33707d9029603e821906f602920ecc457036e09440a182090405056e44684bb0a321e4c19184490e1e0644040815b048617cc2fb842503b2192223ccadd0eea163c00a875107dd08a62ed888d0ed600b411481cc81bf2eec318854901bd089656e847881fb08e4112405795ba03f4572816b00a21cac37380570d9911e63ca81fa88e70a4c2da446789be06dc0a440a98c7a223c35280a888b703d415243ff8ca213cc115433b911e2b741f480f5022214ec5788ae515f22a8c548816504c62eec37782a502f606d415983d305be2eb42948bc309a20cec129433d866e))))) (q (q (q (ReplayFast.packedGroup 6 0x282c1f48add08b62e8c58d81610386021c02b8395059a2fbc5fe80f5111a0a7420d87e1052200040138aa302220ca414083b315ca14ec376829918b609e457c878503560a2c39c86e70bd22eb403982b317860fe4294831709a2320c1fd83f1081a15440c480df0eea0b742eb816509662a42025cc6906721edc42e85cf03aa320c0258c5b00e2058c0618a9080e32fbc572853b15f21e142f486ef05660b7c33a845480970e541ef87cd00960bca033c891055a223202bc0230462021c1668bef00762ff450583e915ba03d40118ba31122223458d81b715e2320c60e82ad177602dc1728af90f0a1bbc16f852900ae106c0438b1b112222341568023036e2b7401d81c3037e07042168c83183a02dc51086d718b6144202bc087059a2ff45f78a0b07d22b7422d8ba302c203d405b82e50f0a17a41598497004606dc5788af9038628844468c6901860bd45488551017e037a01dc023007610dc3ab81c5075d00ee0118231112a021c1668bfd17de2e8c50583e915ba116c07a888f154a119429d848d16361e142f482b3092e2b9401181b715e22be401d81c1037e070c4468421183a02ac447842100761bec01181c1037e10b40ef81b704ae070c0278395038a223433a806708da041402b87b710ba051c153807106a21c5c089834900ea0e12055ca910a860efc0b2822d05ba2eb40398529015619d460e82cd0a5213440e081bf085a108424b81c317de22443c98ba30dee10f424087510e0608445f985511802320c25680bb04a502ae36880df18d2154419c8c83095900ee0118231112a2a9404382cd17fa2fbc5d18a0b07d22b7422d80f5111e119429d848d16361e142f482b3092e2b9401181b715e22be4057863100e614a40e081bf0cea10dc448888d084209942168c1d01be154426881a1190600ec05580bb98d21b5c62d40b39416223451085a108ed02be5528215111d026e2a1822c812f150c360409197fa060a020c897008210ca043c023038a070c021c8970ebe217c33a85bf094900f616681848047008c44a403b8672144a011c88d1122131401d8793112e21bc29280bb008618f404384c5112e00ec437888d0a4a224431e80430d4a08e403587930646008c1ca87b710ba173c2de86a303aa1d9c04484f1007a026c04880d902360254216852d0f96053430185bb02ba009c0fa83670fd50246446803b098a224402188970f6e21bc2de876707fd021e44986f70aba148428483f505fe103c260811b0d1e163442387d70fa2091422c403d91221e4c437852506461d9c27880890476173c3db83950c7a1a9411c85b901820e9437680870b460d9c01e80d902360e2c21687470a5900f6197829d11221e4c19880cf090600e408c8673085a047c091831906d224d401e4087865e21bc31e823911221e4c37b82a90a121c742e4803d0716035a029c1dd112d0006000808706dd008e4468891098a225c01d80430a4a21bc3c98ba314160fa451085a109e61aac31e806b0b722ff454881630de20fdc29a82e5054a123404b8bef059a02cc56e823900a2307419182ad11262eec02983ff098213c406c81750b92046c1c5852d0046131444b803b10de223429280430d5618f444884f3016608e450585b915220fa40b18535144216841fb82e517460a942468add00a2014c1ff80970f260c8c27884c1023614b42e4838b055a224c0ba8bbb183a01ac1668bef17fa0bac1aa800d03da07cc0fa81f1041208343d985ab18b619bc37787ad067221742c6847b1906080c35187cb0b66182402a836303d205cc551402395e2098c05f85e90dde0acc19e8c83067221742c685a306a202bc36287db0f9603cc040807718b6015410184f5045210b422a81cb029e034c2fe840918d2001401180470726087407d4053912e22443c9886f0a4a0c8c279809100a6225a059c8970c7a1494437869308d60b04385822b09da18b204bc8970eae1d640aa40538f6e1ff2021c88f14160fa4552846500762244262888d0f2614941a68add15ca02cc5788af9012e225c3db885d0c7a21bc19185bd0ece150c156854511262a441ca816505ba010c0a7825709ae08842d385d880872e8c262888d11221e4c44b803b10de149460e83390f6e04e45f78107111e0d3431e885d0d460c8c2de8767012e0ab46418aa514161514548816500a6010c449405398d22ff416683e908ca14d41528add0a7612345728543044a17a4159849717762eb40398bc30a5211540298c5a8167025c446803b098a225c3db885d0c7a224443785bd069a0d4444782ad0472224c21083950189025e447888d0076131444b87b711221e4c4378525064616f43b385431746282c1f48aa508ca14d41528107069a2b7429d848d15ca04e41668bfd17de0ce460e8a2107ba16841568545044a224c5dd8a91020217a43778bad071e063c0398bc30a5213440d080b31122131401d888d0f2614940838bfd112e1edc09c82cd17de2e8c50583e9111e2a942328535069a2b7429d8ae510ba18f443783230b7a1d9c2a183dd044a28842d08545020201cc29482ad17762eb45e18893054a12342f486ef071e063c54885c10f2a08e41a88339183a02f41aa8097024a31a43ba8c8303ed02ce5788c8308f2154405982cd0a5213440d08551015603dc62d4107912e1d7c2f08526812f223426288970076) (ReplayFast.packedGroup 6 0xbc019407f983a0ce40d48897112a22341568ba5029a1bbc0f38715034901de0eb809f00ee01fc44684a90352225c1d687b70106023c33a87fc8143225c42e87b7057e0e5c2c64099912e114432e4095912a0004044811d037a100c0db8257047207ac024812f08ea04f40d8802f0dea0a3c26d407f80ee208c0d48897111a133c0dd83a109fe064a03bc89503ae027c0d488970f6e00040af86df10ba173c03b8089009206fc04182d7100a025c04c81d715ba282c548816300fe2bc42878c5b0b9e06a444b885d0f6e027c03b808305ae201400086df09de04546348257112a06fc5f78c1d02a60fa407a853b02be07a411c82cd17fa223458d8785023e19ac18b80950cda19d4237846d03ba101c39c829f05060ac4367831b02e1025662d8001112a01dc60e82cd17fa06a40eb809f037e2fbc56e8a0b07d203d454881630a762c6c08f866b062e1e1403f8af10a1e173c44b885d0f6e020c16b88050dbe13bc08a8c6902be07a433a846f08da077438b873902e20a0c04a4099851206c424f40978352225c3db84ef022a21740f48823000222344378525047618f438b835106c2009c18587010d85025618d82b080ff06a444b81d7013e01dc041808f0b9e208c44a8001111a025403f8701099a025c35284f103060e1c29b84a0812f075c04f8077012a1c040d4889710e206dc1758c5b00021b7c3db8083111a0c84277811518d222540df8bef183a282c1f48add01ea2a440b1853b02be0b345fe8b1b01fa1e1408f866b062e077402880a70f5203a416882190c8d025644a846f011a06a444b823910e206dc2e7885d0f6e020c16b880509de045404781bf0002012436f815f03d2061c28383b906fe1c5c06c80350436076c13f8283056211b41c8803f059d020e044889500020a6c04a40778b9e06a444b885d14160fa40eb8add01ea2a440b1853b013e000436f889502be07a43db845b059a208c5dc8bfd111a28841d085a1099e14643d486af0d12014427f81bb01c215ac212816b0ff61d4409081150da611a40f28af10166053c39d81430132225404b80010536223428c87a9084a0e842828689099e1b7c0af81e90472102c41181a9112e020c06a8701019a088c03b80a102d20aac26e83cf097e0dfc3dc834b034604c43b74099819e09540ba81d51636212c381809900ae02ec60e83170352225c42e87b706722ff444a825503aa212c5f78c1d030a07420f2c8710cbe115c38b857083bb0ce42518c5b112a30740d48b1b0dce0d7402b84d10e0e055c0f3815503dd075e0d484e083a31344600817d834e11040be41c9835213820e0c14d03ce07bc0aa8707088231a40d381d9067d06fe44b87b70cea12220d9cc01034e19d40d5417d82fa06be0aa81570935056e042867882a71ac40eb413d86520cb409e822281c7054c25380e302b603aa0d5c47d094e05340d580ea8013215c004401f8a3e007a0d2c1ef00ae06920d5c1ef067205520adc1ef02b60ce463c41a988e222520b8c7390d9a0df431c4037806e06cc0b84045912601143dd41a589a21c1c0aa400b801604260ae8108834705b401682c7059218520cec5b715ba1c0c37c813483370ccc15c85a90c61065e447804f0d6e0f5c13d4195803a005439c414797fa0b340a18417028d00f625582130079050e5dc88930286051c3d5854881332ee44498763013106461f480c30a6a150c09c418f803203420c4c267071106165dc8196830712dc19a4151835e06ac0a8801881330d1c3d58098827f0b3409f417f818607220b5c16b00a207ec3cd87b282e72bc40944161911e2a942a18180822f2b7408b4093912e020c130408f811e024c0e84013890e223a007c013001d05761f484650221038e63e80e282b731f41db415798f6038a0aacc7b0fa5054e62f8c6a829b320c0d441478f5a125a0a1c495092d04fe24a849882770fdc1724139873e0b9204cc47f0bfd001e0038098824b06744474117824a045a04dc125013504d610a831c82531b743114125818605fa08dc0c3154a0fcc0bf811b111d04860bd8460823f1e1408684608237150c3ca411384721c8a087c63b0f421c143be4107841e1fc409481e4820b1c141ec40f995ba223c50583e9154a119457283dd013503ce264810e81bf094418a40d78e0a0482061c157022102d626780c2809302d402440c98002022415a841b05c20316332861681871ea428c86af075a12a411583c3068a04d205fca91000202cc025870302be1ce205dc08718b501d61bc84e704b501ce19b807500e5000e44984c3096a10ec0018226812b025c04a40b783b22bc204bc3b5012d008e44a841d08060ea401183fa81571e3c44b87570191025e09f81bf0e69025623a80490199021e208849d09c608e426a86df04ee1364144844904460d2c00882c9075600ca03ac3db177501c60ec8af1015d008e13b84bc8003008c0e1800080cf223c552809680031384000405797fa0b3429440018002225c0e18022809702cc07c40018002224c44882ad111900060008757004607140e183ae80030004118802280770534210825e804f1edc43781d5008202541154001810e00ec44a805714160fa456e845b01ea008c0e28ba3111a2c6c0e181b7037e07040b08af1085a30740338bbb0096019c5dd8c1d112200ec44a8023037e070421681b715e2)) (q (ReplayFast.packedGroup 6 0xfa444685a11442030c29a81a9000e00042708add0a761e14086800b00fe2fbc166889508420ce462d82b5112e2ff4548815f0dbe150c378819b091e19ac1328c1d00e62e9418b805709a2110c2cb814d03ce07bc0aa8707088231a40d383c7180200640c480d1016e02fa005c88f099e208c0d488970f6e000444a8007056a223442e82490b9e1abc28c87a90742002c2b5850508361fec3698469001e0f3c30b400b90461d143d4888d0a32133c05683d10015003e11c88950002102c44780dd0b8a081420f83870c9600dc018812303d2088c304400b8c6a17141bc4007803e001c0d488970c7a01dc447834d0f6e2254000888d10de082c2de87670eca15140af86df010e027a003c675035201dc447801f0066282c552815d004a2c6c44b885d0f6e138456e8af10a1e001c011800f111a002c1568ba4801f000414488950dce16dc01783b1001e005c24f400b8352007c03b888f112e21743db84e10066001c01184b118d2225460e808917de2ff45058aa5001605740848025050e2c6c3c28121059a19ac224800105122ee41ae854900ae13440d081ab034e30043b08bcf003a00541938239009217ec0d882c5093e01b403185ad0a72045419784da804701dc447801f000e008c0004017900a109a003c1a900ee223c00f803317de2ff45058aa5001605740848025050e2c6c3c28121059a19ac2708add15e20ce45dc8897112a223451083dd0b4214643d4809b084a0d7402b8007010231a460e82ad09a22e940d08549094605340f381ef02aa11f40d380171801001e0008bef15ba2a944478bb9035222545058a9102be021c2a181610ea231a40038185183a024425d84df031a068433a80e2802f061400b8760810300041448895080610741d4827707f619d416182bb037a1e0411184bf05f500ce44b87b70cea122200fc1a9112e1edc446801f10de16f43b387650a8a00ca033c89500020a6c16a80cc806706a444b801f0c7a21743db80950176000443783510d46223444a8525183a0b345f7802515e2282c03b8aa502ba223c1a68add0a1e316c084828700162ff4548815f0dbe102c2a1808302ca019c345830b09ba07ec63484b1000a0204090866b062e00cc0a78b0506ee074c0e6401f98b6282c03b8aa502ba0424012828715e206a444b833900162ff444a8001111a2c6c3c28c1d0242138456e850f01322fbc166866b062e007c04a80770106223a00fcc69094605340f381ef02aa1c1c268852906ba1b9c2db801e802f007400b8195011502660d488970f6e2174446884b03aa18fc0b4409598b6282c03b8aa502ba0424012828715e206a444b87b70672002c4478bfd112a00044468a2107ba16840bf8095069a145c56e812902b20484437820b0f5216f45f784250ece1d9416685450cd62a440af81010a861d441ae83ef00ae06140b38c0109be30740be409598b606a458d807f0002282c03b8aa5001605740848025050e1e140908bb9111a16840d484e101f21cec0a38bef06ba015c0b383dd14422bc456e8129059a0ce444b8bfd112a307415684d1174a110c2a4814d03ce07bc0aa8441034e30040c28761032a1c0a03fc88d0a321ea444b88950f1e1d5c2cf40258352225c3db885d112a01dc447800100fe100c08e8099012a18f41448449011221bc01281bd03aa16f438b87cd0fb21d9c06387ed01aa0dd40d884db022a1b2c3d8409580ee06a404c807f111e138404a409f889206a444b87b710ba000444681d50e2e10cc3e687d906161d9c06383990fd9026603f81a9112e1edc42e8077111e223404c834d0c7a1a9c04f888d013206a42178896813f21bc04f85bd0e32177a04cca0b144201dc447888d0b422a941ee81910002225403f84030352225c3db833910ba002c5dc8bfd16361e14090809917de0b3414484490cd6307415684e1174a03e42a4835d00ae13440d0802518d212c4251814d03ce07bc0aa847d034e30040c28761033a0c9a012c88f083a076401283a903f20d4c0e380d0813f223428c84490002225420181b702be1b7c24e80f7047204bc09e8199061612c4245407f80ee223c12881a9112e1edc42e888d00fe18f443785250d5207542de88490ece1d9404f8695051a13ac082822b0d1a1d4c05186a10cc20b5c12c826c813f06a444b800100fe225442e809f0c7a02ec3db886f0b7a1d9c1a88717111a149403b888f069a06dc0af86df081608e404180bd01a20c2c26e84b1000a0a0c040824b06ee08a41618705029604c42e68687089502ee44b842f111901fe04f8077111e307462d81a9037e2fbc5fe8b1b14162a94084815d09c22b7429d811f059a19ac18b8785112e1edc19c885d17720004041834f18d212c4251832700fd027e03b888f04a206a444b87b710ba2254000888d013e18f435383ed0a2e075443787a904160dfc2de8717084a1d9c3b2854502be1b7c345800501a612c422b81ff052a01d204fc2cd1416288403b888f111a168455283dd0322316c19c800b177206a444b8bfd112a000458d87850242138404c80f917de1cec0a3835d00ae059c60e82ad09a22e942218549069e070204cc89710961edc42e888d0a321d5c0ea80990cb2197c265864c80670ce42518c5b183a06a444a835d00ae1344383815703ce05540f7402f912a000404481bd080608e4024812f0362) (ReplayFast.packedGroup 6 0x2ff4166888d0b42288450583e9018614d4548813b0c32138456e80510de2150c0fd817b036a19ac5dd8b1b090a0cdc02b8167183a134422184170d06053407581ef02aa1c1c2208c69034e0f1c60080190ec202fc3b1401d8672316c00081a9000e224c0078897112a0ad43db801517de2ff4166888d0b42288450583e9018614d4548813b0c32138456e80510de2150c0fd817b036a19ac5dd8b1b090a0cdc02b8167183a1344221840b0c02108434888710d06053407581ef02aa1c1c6348017878e07640c740158cea1222007c88f0b9e06a444b885d112a0004205800711260ad43db84e1001e316c0978449051212740088012801f19d4000888d0b42288450583e9018614d4548813b0c3206a42708add00a21bc4447800f15e2098c0bd8007036a2eec05981cb0e76051c60e8317112e0b9c44a82390f6e0ce428c82cd0b9e21742058893056a105c5fe837317de0cdc02b84d1088605340f381ef02aa1c1c2208c69034e106c60083fb0ec20f1c2a4876300322e94025879306462c6c1d184f10c7a08c41ff832f06a2044c1c5802d0d15004e0d883fb078a201402a400f8352138444a80010816001c4498239036e004c0078c5a802706a4270834f05d6004c0d484e1069e225c3db885d112a0004205800711260ad414d8141083619d41fd8373078e006400a8b1b046618f4037832b06a20334015868a802b307444685a11442282c1f480c30a6a2a4409d86190352138456e805105d61ecc0bd8007036a2ff4166889710ba000444a8893056a19d41b98bef0cd60c5c14e841b05fa11b423783390a322a8c20b8bbb0dce0cdc02b84d1088605340f381ef02aa11040d38c010ec215243b18ba5030201ec0a8401398d219d444a8239111a16845108a0b07d2030c29a8a91027618640d484e115ba01443d9817b000e06d444b87b70672146460e82cd111e173c42e8aa30002102c449841717762ff41b98bef0cd60c5c251814d03ce07bc0aa870709a214a403987150dce0d8c3778b1b0d6a2e9431e805303d21e4c19184f306560d443b382db09e208ac1c5816c801f04bc2248281093a00440bb81f10cf900363838443035d002e1668bfd068e015c26881a10ec206ca003c0010352001c007834d002e225c00588950c7a217443780410eca1d9c446854502be1b7c043809e800f06a444b800f0016001c44a800d111e208c00980c90039004e44786a510460004285810308560272007c895000e003c00982570c9e06a444b885d0112002c00086750f6e10ac09b82d703621f3406a858c8027282c1f48a21111a16840618535000e000428c87a90352225c005800f0cea22541668b1b08060ad45fe803309c210945f78add021a14ec3c28013002a10ac09b80f918d2307415683bb091e01cc5d280190cd6015c26881a10356069c6008189003e11240db8148803f2bc405782e30a01004e44a8449000208e400887090d05003e446888f000e000400784a9001606a444b87b7085619d41d6808f0ff9003e0058007112a003c0448001111e208c14484030352225c24e83df0362049c24f85d10f6e20141e5885d0fed003e124800b000e225414080010806127429c888d0a321ea444781a9112e038427080f68017001c0d48897112a22343db800b001e004c437801f04ae217431e85bd0c9e1a8c1a887670eca151444a800102be1b7c041868b064a0b5a00fc8950016004c0d48897001e001c4478823019200740e4834f012e225444682ad0fc5007644788970f6e02a442e863d0bde009a009c00f0352225c217888c801f002c0d488970f6e000444a8007056a022442e801d0842013c12b87bf001e077c1fe86fb08de11b4092801f072a000444a82b50536004c1e6806705b211d41fd82d30051007e16b880500320e5417084c70b2e021402d82230df9003e44a80070016007412b804f0f7e003c0d48897111a208c1d684a9045619d4050401d801e06a444b888d111e208c2e783ad095208ac33a80a0801f06a444b885d001602240008895000e0e543db82b5111a0b840078421009e095c041815f0dbe1efc16b88050032034400e80d1072a045438f872502b621c42d2401d847a1af40ef87270e42165c33a805b0c8e033414b815a801f2c6c50583e9000e00040d484e115ba03d454881630a761e14086800b001e2fbc1708895081630741668c5b17fa223c33a801d0472225400380010352138444b885d00160e5415a888d036e03043c3852b0a66045438f87250f021df428a84bf02b60d0200ec3d3091e19ac18b8001112a002c60e8089000e0ce462d82b50352225c446807300ae1344221814d03ce07bc0aa870718d2106c33283fa801f223433a80aa801706a444b87b7111a003c43787e5000e00040d4800b001e005c3d4889710de223428b889508421edc15a815f0dbe217431e86a306a21a2c00280190f5e12c41e38596802f225c217888c801f22540058a0b07d222342d08a21018614d419c8c5b000e06a444b8bfd16360b3427085190f5201fc56e842517de14ec0868785001e005455280f904ca123c60e8073174a19ac18b805709a2110c0a681e703de0554383844118d2069c6008189033a22542108001056a165c3f183c70ea20064381807101a100563d4888d0a3221743db88230b9e1abc28581930ad60f82007cb1b1416))) (q (q (ReplayFast.packedGroup 6 0x19605a889680c7035c44b405d850a225a02dc4b3112d015e17b889680a7090444b404b8872225a024c5f1112d011628688968083183c44b403f85e2225a01ec255112d00ee15e8896806f20bc44b40358c7e225a019c641112d00c63db8896805f11c444a4025804a225a016c06500ba062a004c821001100ae0e18897038a217402040298ebe225a013c1c5008500963af86708047000c000888d05860ad43228646803f1e9426185030b0100761d3874080370d1c63483390009006644882b50816119a00bc5330a6208d2009c0030cea004c23888948027225c3db8642801f000c44688710215003633a80ea80172fbc3b0803c800f13842388894800b04fc18b876109a60032001c895000e224c0018005072a000415a83eb0016022414b82e1047214e406681230cfa2254003889300060e5400082b5000a067c237846d041d002e0d484e0800b001c4498005000606a444b888f112a000443780c9072a0ad4446885d0c7a003c2e786a50b72102c00580050352225c42e886f0619002e11c87b700a60cac1a887670eca13c400581a9112e1edc11c8895000e224c001839500020ad41a781b708e6178c3098034801700ec022830f04621dac34540058cea06a444b885d111e173c00c8895000e224c0018001001600140018001000e224c1708895081606a444b87b701120ad41448449025e004a002cc5b01120b8400f8c69075a2eec20b8b1b14162a8c084811115ba0434249853b0f0a1edc19c8c1d059a2ff4446800517de19ac18b800d09a214a438a86ef003a2e92005c675000e224c00180190112225400082e1111e007c6348bbb082e2c6c5058aa30212044456e810d092614ec3c2801707a61cec0a3823908160ce460e81a9112e22340028bef066e015c26881a1001600342a48c5b174a0a241408449025e006c1ef851905ce14e4089875503d203643fa8400803f000444a82b50836031200bcaa314162a440b2800717760004449841716360424088801915ba04342498003183a0b345fe834f0f0e19d40028bef0cd6007c02b84d10342005a00fc00517de001c4498003072a00042998b1b14162a8c084811100322b7429d87850352225c3db885d111e105c5dd888d066e1c540cd86ef0d6a2e9419087930646045c1d180a708e60b4406840198352138200bc339036e000c044800711260304634808d072a000444a82b50352225c20582e10472003462d828905021124097817707be06c40dc83c50ba207f41ac880504e5003e1058896800b06a444b885d06e5000e00181a9112e0014437888d0d2a145c329863d051a014c2f58767040d000e44a80071126003c2108001056a1a440d488970f6e282c1f48a21111a16840618535082e2eec5fe8b1b059a21c40018449050213842448add00222fbc29d810d0f0a124c3358017000611240038893000206a400784e10022225c42e889505020a24438823908161edc002888d075a1a0c1d881b108de11b400e820100620adc117812b0fe1005e07c873b183a005c2248011000e224c44a82810472108400082b5036e0d3c1ba85e30f89005e57880af002e08e444a80010bf600c429c80cd026605da00bc01718d21a0c00583bb0ec600641274017889200440978239112a000413b8729040208bc2ed4003800206a444b80071126003c43882cd1636225421082b50d221edc19c8a0b07d2288444685a1018614d420b8bbb17fa316c270848915ba2fbc29d810d0f0a124c3358003154a03e41ee833700ae059c3418c1d09a2110c0a681e703de0554383844118d2069c1e38c0100321d8439c8763033a1c0c00b817280070b345fe81a9112e1edc00080071126003c438848917de2eec20b8a0b144222342d080c307d214d458d84e115ba0434249866b0a761e1442e8c5b0a32225421082b50d220ce400283ad0d5e1a0c60e8317003a2e94377871500ae1344221814d03ce07bc0aa8707088231a40d3829d1802000c3b087510a921b9c2878af1069e005a00ec519003a225a00bc895000e224c2108001056a1a4400b400f800a223c00781a9112e16e4446400f8cea223c44681a9112e001400388930002003c270802317de10a45058a210b42030c1f4853515460f7409c861916361e140bd81b51776045c39d8147075a217428c87b7082e30742158c69003e002a011c1a9112e21744388372801f22340d48005111e001c1668429141628842d080c307d214d455183dd0272186458d878502f606d45dd8bfd18b6003c5f7866b09c2045c19b805702ce19d40d48897000a223c1d6885d111a001c44980010a320b343db8339082e2eec5fe8895183a1344221814d03ce07bc0aa8441034e30043b0801f8a922e9400ec79309720c8c1dc400f8352225c3db86750911001644a80071126003c2108001056a1a44205888d0a3206a444b887104720db40f4885d0f6e005400e863d0d4e014c1a8843506561d9430888490d1618e403e800506020a4c00c8805063e0e041be826f044e00e427b857900ea0de42c283c900f2171c31a803f0fe605bc3258145025e1b8c1c6839d0cf618340658412803b06a427088970002001c449800f10e208e444a842108160ad400e849d0f4604bc22482810a721a1400880fb02f205da00ec01d15e20ce462d80010352001c449800f112e22543db801517de) (ReplayFast.packedGroup 5 0x162c0008893000a223c28c80030a0615d400e8303060a08dc1bd80a506ae1842011c1e308da083a00fc1ad00c200b402f821f0cf900764498895000a223c21080fa803301a444a888f0842000c3d2888d0a3200a400981cf000204dc33a804b077a11bc23680730c420ba410781e10cfa06b410f805e801301a400180290062073c0338422800b001411c801c800b01a40188003039e22542e78893000a01543d2888d0a32002408a801900f203ca004c0690062000c0e788950b9e224c00280550012223401485030ff6180c40d807904ea011433a8422803b01a4001806b003e00c40e788950b9e224c0028055001222340148503046a008c03480310006073c44a85cf1126001402a87a5111a146408a8019003a03ca011c7fb0c06206c00e8275008a19d4211401f800607140db80fe803b039c074843e803301a400186db006200a433a82be802f03b41cd80e5014a08da002c069111a000c28c801f0b9e1abc3d280290a06073c272880b09920064034800300d62c6c003888d0a32007c40085550dce2eec0098add00de282c0028069111a146400187a5003e139440584c90072036c40086af1006007444a80010c16005c08a86db04de016c36f401780d200c400082f900a50016088853b0f661cec03687a509ca202c264803901b61abc401801d06ee173c0008893082e00a401881cf067222540db801708c61b6c08c8395174a124427e8c1d18d2179c2a480b917de06b40028c5b0892100c0968289048e052a00cc25d01621cbc01e401780d2000c01480310cea0afa003c67500d2000c0098031039e2254505888d00ba00a428c87a5004a10cc01180410c420dfc0e28007002e004c56e8a0b07d200fc0348003004a0dfc014888d0a321e943108031039e10cc02e889515e2024c019801900c6224a01fc50f0ffe282c0ae8aa500d208e44468a21112a00c400181cf005210cc0e2802506fe008c009800100d6019407e889308de11b40748107033d001e548816300ae02f411c80930066001c396401780d2004c56e88950006282c44685a1023601440618a910a1e10a457881b704720ccc1f98aa304a2005c33a80290f4a00fc2cf802500ca12fc1bf8019112501a6238889480c301a4030818a803f161400f407981e203ba03bcbef059a1052017c0df111d001638a802f00090036006802f0299006e00d8894800f001c1a04019800e006203ac1971125007e357801e80e711c41518896804f23ac0134071802603e2008c0070021008e011889480db14ec0868310801b01b4006406f80262b7450583e901e901b601781ee801f003c44b40098012225a033c871112d)) (q (ReplayFast.packedGroup 4 0x110460e8058803f223444a80030a9201cc5d2401b911a225400180730d7d005e0348b1b00de004c56e8a0b154a057403680011126105c5f78c1d0035001e034800f0d66224c002888f000601ac027801d004e01a458d801315ba01bc5058aa502ba14ec3c28bbb000e224c0008301060e1ce4373873b112a223c21086fb035a0c0c1828c1d009e01b420b80030f4a223428c80290cea11bc23680730b3e00941078ba5004201f41bf85490032078c62d801700ea006a007c069000601ac58d801315ba01bc5058005154a057429d878500da225444780011126105c5dd87a5111a146428180070aea007418083070e721b9c39d8c1d003e003c0178bef003201cc62d8ba50a92006a00fc0690002224c002888f111a146400185030aea007418383010026073c03588950f4a007c2bd82570f7e19a410b8023183a108437d81ad16362b740378a0b154a057429d87851776001c39c86e70e760c0c182806d082e00a433a80730b3e00945d2802100fa0dfc2a481e30032005c62d86370035008e0e281b70ccd007e03480030052007c033802a803f0014447888d0a32224c00185030aea007444a84210026000400f846f1129007e00f8009002601f41bf888d0002224c002888f0a32000c2818575003a225401180690012196c03e837f111a) (q (ReplayFast.packedGroup 3 0x43a002c06900620054034806700d2224c000800f0d660014001806b112a223c210800900be00740d6801300fa006462d8b1b15ba01bc5058aa502ba14ec3c28bbb111a001c038873b0f4a007c28c8029004a18841bf8017079a0fec1658342801301a400187a500d62c6c4498bbb000a001c038801f112a223c000804d00120dfc0058c5b026e00440d8400b80d2223428c800700061e9401c857d0012196c0358b1b00de004c56e8a0b000a2a940ae806d177614ec3c2807117de0cdc03b888f1126011c2c28751001e000420b83390ec2084c0b3800b00d2000c32c804280172bc409a87030036002c221800d02aa) (ReplayFast.packedGroup 1 0x348003111a22540008519000a19d401d400580d2000c0148031039e001433a8422800b01a4001888d0a3200140218069000601240198035006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000800000004a000000820240010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000800000004a000000820240010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000800000004a000000820240010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 42, 45, 53, 59, 85, 87, 90, 123, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000800000004a000000820240010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
