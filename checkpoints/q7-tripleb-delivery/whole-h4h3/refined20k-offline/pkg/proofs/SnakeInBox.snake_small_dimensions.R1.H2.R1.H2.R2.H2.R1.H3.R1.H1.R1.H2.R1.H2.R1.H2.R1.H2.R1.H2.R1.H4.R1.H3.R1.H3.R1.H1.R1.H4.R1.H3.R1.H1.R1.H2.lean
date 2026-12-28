import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ba1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c159) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x2022043c841) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x10a17b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x10117b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10d197) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2b853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10815d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16a2cc51833)) (.fork (leaf 0xf61742d853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622bc54831)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1bc33827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da39471865)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10e1ed)) (.fork (leaf 0x11018f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8dd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29817) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4b837)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x79072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x19224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d452895)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac31843) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d18f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c457891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da39462865)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16e2d459833)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3646b857)) (.fork (leaf 0x10716f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1b432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0x10915d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1121ed)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce19431843) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043c861) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10817b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x85)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc558a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xca18c22825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c631461883)) (.fork (leaf 0xea19422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x16a25449815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1b23542c855)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e02195c5090a22022c29f825e864f0cac19343e19686222a1efc28d10861df43bb43dd9706210c1edcb1d160d0f663cc880887af0a343be87bb0eed0f561418bdb04f90f4e52c8a5b04ad0f4626383cf8c4617ca1e6ca29145a2e3a1dac9db07690f2e50e8a17171d0f261e283c704a90ef610089ad076b277c1304327864e09521d9c813185620321d8c6230c4a22421d7c70316ea04141d6c12f0262097a1d5cb2d163a17ea1d4c6270be50e9e2f983a587820efc12a4201970226a410089ac87470e1c1c6825e8743404481042c9859239d21cec2c91ce50e6e1648e7087330b247374397859239b208dc11b1b150e4e08d8d888723046c6c34363823636121afc11b1b050aee15d8d7c869f0aec6bd434b857635e219ec2bb1aed0cee15d8d74857b0af46af4339857a357219bc2bd1ab50c9615e8d5886330af46ab431785b233f218ac2d919f50c4e16c8cf886230b6467b430f858e336a166c2cd19950c361668cc8859f0b3c65e42e1859e32ea160ccad05c20b0464f430b85c2326a184cb6f12310c1e5b986d0811b2db4046405796e2015a182cb77014a0bd624e812085e71cc446242ef87760952176c79310210bae5bf85a305cf0c0c1bc42e584d61bf44c086fa85bb04945bb42d19d0e3a24165c30516fd0b2673480011cd50b165bb8121004e049a15fca5d14be095a02dc35300b60d6a15ecd53051a355215dcd710f3e35ca15ccd61178a358a0d3cd8d034e363a08dcd7f053e3602085cd27021634a2005c00b1a72349c69482b900160b5416c8d39023633b467e8d0f001634ec68b8d20857334045de8d02823734a46938ce317663392005c2e502360b6467f82d519e20b4467082cd19a20af415d82bf058a0b2415c800b203e4074630400b801631ba15cc2b918f90b261648c86858b0b1464a42bf857e329215dc2bb19690af61658cc282370b6416a82c7059a0b3c6898d151a02340c67e8ced19de338c6728cdd199632f408d82c1057a327464f8c99191a0634645411b995a329c654811b05b90b9668b8d2485c30b84644826719150b8615e8c8c85bb1d0c5bb42d999e60a6467a42d5858e0b4466f42c785aa0b6416382c1057a32bc6588ca9193a327c64c8c8d0316322a16cc2cf197d0b561668ccc85a30b4416782cb19810b461668cce859f32dc0018cb8859b33141358cc685970aec1638cb285770afc15d8ca2857f0b1415f8c92858b0b241628c8485930b24165901d2036317a165c00b18d90b2615c8c7a858f0aec1608ca085770afc15d8c90857f0b1415f8c82858b0b14163901b20323172163c00b18d50b1615c8c7885830aec15e8c8e85770afc15d8c80857f0afc1609019202e316a160c00b18d10afe15c8c76857b0aec63f82bd057e40548098c56857f002c63242bd857231ca15dc2bb057a405c80a8c58857b002c63342bb98ea0ae65b88c7080172db463140098012305400542b78012304c00542b58012304400542b38012303c00542a98012300c005400780122f840054005800a2e7c003429f800a2e740034299800a2e6c0034003800a2e64003400180022e5c001428d80022e54001426b80022e4c001426780022e44001426196e62dbc5c5425f96e22db45c4425796de2dcc5c3425596da2dc45c2425380162dac004425180162da4004424f96ca002a124cb63001508f65a9800a844f2bb40054225946e002a101ca3500150806496800683ff23fc00141fd91ee002a0fdc7ad000d07e63d5800683eb1e9c00341f38f4a001a0f4c7a3000d07663d0800683af1dcc00141d58e4a001a0e9c723000d07463908006839f1c7c00341cd8e3a001a0e5c6f90005071e378800283831bbc00141bf8dd6001a0dec6e7000d06ce3718006832b1b7400341938db6001a0c8c6b50005063e3588002831b1ab4001418b8d56000a0c4c0070d5200120c3c0070d4e00120c2c0070d4a00120c1c0070d4600120c0c0030d3a00020bfc0030d3600020bec0030d3200020bdc0030d2e00020bcc0030d2a00020b8c0030d2600020acc0090d22002a0abc0090d1e002a0aac0090d1a002a0a9c0090d12002a0a8c0090d0e002a09fc0090d0a002a09ec0090d06002a09dc67b0011047633b8008822719d400441118ce60022087c63d0011043631d800881f3171400440f78b86002207ac5c1001103ce2df800881e312bc00440ef895a0022076c4ab0011037e18c8004818b0c5c00240c3862a0012060c313000902fe1888004817b0c3c00240bb861a001205cc30b000902de1838004816b0b3c00040b3859a0002058c2c7000102be1628000815b0afc00440ab85760022054c18f0009022e0c580048113061c0024087830a0012042c183000901fe0c0800480fb055c000407b82aa000203cc151000101de060800480eb02fc002407381760012037c0b9000901b605a800480d702cc002406980f60002033c0770001019603a800080c701cc000406180de001202fc06d00090176035800480b701a4002405180ce0012020c065000900fe031800480530184002402780be0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a964d78b808d4726ac5c046a180020b4a34fc9ad17011a761548a3c8d370a340ad44b1855212c234cc29f0f5d1a5e135808081f703ec5ba4105820a2dd207ec0fd16e903fe07f8b748207040c5ba469584ce00aa18dc0050635171e15985c680e3000c0384693851a1dda161c00705850dee1bd8b7e8d230adc5af438387062dfa1bcc37916fd1a3e5858b82801300245b3468d960a2e0a345c8c116f51a264368b788d0f2c345c1468596122e0a341cb071705048e0918b76824304845bb45f58bea2e0a340c27f16f50a061408b7a87ab0f545bd467f8eb22dda33ec26b0df519ee3ae8b768cef1d4c5bb46758eaa2dda339c8bd16f519c645c8b7a8c4b002434043378a8a15245c6431391360fea167c3370626351c6a48d3f1a7a345c5ba813716ee349c6968d1b059e34043998d0286270c4c693862516ea345c68d82cf1a02033c681466d85460a1232ccb7b117630d445f464d865e0cd412a46438c5e05dc163464194123114507463f96ee0abc02581208c7b36fc40f8dc08983130412a4127824e2dda31dc81705d918e61d981e91036098231bc9e513d62e3a31ac05f04bd18ce56f862d9562311c55445958b2a32aa189c3131a6111e623c8fe48c5311e47f14625862634ca2b7c56f19ad15ae2b58ce68c3b00e403083548c373efc2d98fc08c3316b42cd8b8c871f3b6c1c78edc8c2738444508e128c1f3cac4f08f2c8c1b0d4c05e83548c1720b41108261000a097a304ce4f055a3932303ce1f1c222f74709460593ce2e3a2fccb83153e2c1a2f2c8e31171175e39888b88b5716ac5bf45d3860614da2e7c1770a69172e1ad85c997460d5a2e2c0e50cc20a122e1c9dd13b22e3a1e7c3cf17051706171853f0a1916fe38185af96ea04145d1810087c31c4c1f045a78b52066c2ba45998f761f0c12b42ad91ce2dec15688f316ed146e5bd828b08cd09ee5bd828b04f60e7e11a823304a90dfe3ce8808862b1b3c187c37f16fd0b663e987d504ad0b5625e857d0a110b1e2d8851a857b099c35c42bb8f9e1f1c12b42b996f221d4613887082572de458d878110d9046e4c0897d04ad042e5bb82dd176204aa084cedb073e3b72075ca0d18922822005c2b90b32046c15d82cd1ade0af418a830f00160b1c16a82d91a9e34f46a88d011a2e04246808d3d19a603ac5ba410999b633bc0858d031a0234fc69e8ce319ca042439d8b76821733f46758cfb1a2234840858d34861f0c3c6858d171a3d0c5668b83151a4234dc0058d508b33069c6cc42b99b5636a42cc82b91b3516661668d6b069e0e4c19cc1a71b2d0b3619c8599062634dc16683151a4516666a683131a62349c6948d4b1a7e2f0469e4313859a345c68f42cf8582341a166c2c1061e3432160c3130b32169c16682cf0b2a0b022d3c56f19b116662b58ce88b2b16545bb8ca90d9e329a2cacca700aa32a22c4ce5b000e39722c0ce95000a3a5a2bdcea312863a922bccf59084a3d6a2bbcfb50b223eda23cc4791fc218247ef447988f22e0a2b9d001056e400a18bd0090012402a18ac30f1a220c5c2b582d519d90c3e18a85730ade0c3a2b9c56b19d515be6698b7919aa0f8a0d3cd8d034e2dec3eb8d8e8ad7338c0538ce48acb0a6412f456385fa0cbc16944f7970625fc27b45618f26203a1ecc87316f107ce1ec825683b32de40f981d910dd157e4d38b808abb21ac5bc41e9901207a4406455191d61e5c40445399e563cb44f68b808a4f08840ed42ef876e0bba292caab186e2aca290c5f9170514765bf83a304be011c1be40b9882202e420b451b860614b227eca491496095a27dcb7f093a13d6026837880b70d6c02d85110a12031427a44f79632290458644f58116097a279c8cd16ea00ec07f44e38a7e150412f44df81a2035412a44d589aa134c12a44dd96fe10941c144db92d225cc13044d987460d5226bc9a91701132e1da8413099327a44f7826089770e8c1c044af89762aa2256c9e913ce27bc13084ab904e2e3a254cabf126e2aaa253c54102c61432251c54102c6143a184cb81040226a4174830889432dec153849f832e0f5224ac30316fd123e17d853f091314dc5e3853080ab01545bf448785f610c4209448580fe097a1f8c99507e1120e5bd87b910a622ea016c02d16e911f649a825688f7264c49a8a0a88f33f7c7f08b1f170111de4088c19101d11d652b8a5504ad11c66e28dda825304a45bb446993622e02202cb330809119e13d8b7a88cb3f241598fca88bf2f5c13d44599f363e745448a8b04c1113e0958b768883098448889b0887f23ac47782dc824b2ddc5d78124814f029c38a8b76887b3bfc78a443b9eca0aa47b344279fd6109a21ccb77054e0492205c40b1fe9109e2058ff2884b127c5bf4237846e2de444d8894884720f43bb44219032204220fc819103a2e3a207cf9b0a863e72205cfef056a3fc2204c85510a6095a203c3d316090ff64c883fc880b2cf45c7440390a2213c12b44018f7e2ac21ffc7b715690ff64c7825687f72254620888c87f32024617880a87ef2cc459d8b8e87eb2dec3df88c084fb09f45bd43bd877a2e0213cc27916f50fce2998bed0a690fc64c9825686fb2dfc1c08beb06f90fbe49c8aac87030e045bf43ed856a190a141cb7b054e0a0a1f5c84d07c10fa61418b7a87cf17dc5c143e586460c7412a43e38e06) (ReplayFast.packedGroup 6 0xaf20fdc7911136224a0fac1fb03ea224a1decb81077a0ed4380844090030ed413089110d491ffe2bf85a68ffb2e0448a8b2b09ad1fde387867c8feb1f4428d42378f2208da3f7cb7701ca0a8c09047ed965a2e0206bc0d301ae09523eec58300760d4a3edc2570f860af23cac79511251f6652e82bf05b20af23ebc52d08221e7c05383fa898308b426047d591921f363d988c48f93077c5e181e48f8b053c0a68b8c8d5719c461886aa8f871f243e282568f83068412a47bd8926033423047b98f7a1ee412b46bd8d7a0af23ddc4b9096e09523d7ca6109a22e0a3d6c35517ca0d623d5cb810dfa2cac3d4cb81122a1dca3d3c8c90f7e2312260c0d9054112fe25f84c08f4b0c0435047a391c223123d0cb830c4e17cc3c9c231045e09520cec197033a19c23c7c28b052a1aaa3c5c4cf099a0952106c209041a097a150c2a10516065c142478997062c6452386828f0b1ca433e477f949e294412b4779928228223bbca1f17011dd679b8f1f1e063c3216fc2df0ee72e0450d84d68ee32dec3d988c90d151dbe5bd87c90e6e19c23b6c53d0c2e14da3b5c62f02ea14b23b4cf7f1f210e6e7ba8f5107351d767978f3e8eb73c2479047599e123c6a3abcee11ded1bc61688eca8ddf3adc76545899d6e3b422bdc5890af51bb670b8e2c8dd7385c71946e98b7a3802373cded1c0118266f68e0686bf0d7c6ed41a7834e36da2c0cd9f1b6d0e5e0d38db08697367c6d8431186221824771431185a2160476642d185a20c441a583971cfd0b461688eb8862319ac18886f11c8919ae33586ef1c5d19ae30586ed1c31182e2de86eb1c0516f62de86e91bdd16f61af86e71bb90d7e19d835f1b8d0cee0d3833b1b65069e18c81a71b4100ae007800d04ce01341f2802a8b77209410c860a8aef2dec3e488e30e5a22e2211c7c5148a0a343cc878108450ade46882b7144a2b445948b5e8ae72d6448d447996b22b52185c5bd0b7501662de8058811f19ac04742c1858234b418585771a890c6616083190ae634ba232c46508f11bce37984788def119437b47558de61bda3a9cf991f4d1d467cb8fa68e9b3e647d2474b9f2e3e923a4cf7b1f151d0e7bd8f888e7b3d242b5473b9e523cea393cf271e751c967948f388e473c9c79c47219dfe3c5a38fced71dd91c7676c8eec8e373b64777471987323b0a164ce3905911c5e71d82c88e2b383c71147079c1a388a382ce0f1c491c0e6f18df88dff37946fd400b8016374a37dc00b1ba10b0637d82c11a111bee6828d1c862f3fe418b43939fee0c5a1a7cff91ff90ce67fb8ffc859b0b346dd430d859a36e2005c2cd001636f2167c30d1b450b3637d833907260d3c16782cd1ad91bee1868da68df30c346d243179ff60c5a205cfed081511e67ee84788def3f6c23c46299fb218a237acfd70c5111967d984648de73ec423245959f5e16522bccfad0b2915be7d5856e8ad73d5c2b5439d9eaa0e7221dcf53087615e47af443b88763daa304cec90b030b4475a43999d0a0e621c8ce8307210d8e74083628af739f41a542d1872e15ec2c08e7b05a23a2a2c0c5811d3115ee2bd8ea68593392c164433d9c920cf2192ce47064916267218310872f1bc41cb85891c82182472845898b12397a378ce2b0ddf3854376cdff0dd737ac374cdd90dcf370c1afcdaf0677069c6ce43199a860c2a0d3c577034e0d7c19d8d651a820c620d3c1a71b2115de69585739a0a3462170cc9905c10e8664b82e0862f0e8418b8573200d0c5e18b900e87430e842bb8573200915de18b900c88cb11947e385771f7911962328fd08b2b16547e285771f7516562328fce8adf15bc7e185771f7115be2328fcc8ad715ac2bc8f628ad710ec7b7439d873a15e47b0439d88763db21cdc39b0af23d721cdc43b1ed10e661cc839b05a23a4a1cdc5811d410e662bd8eae87230e441cc82d11d210e662c08e9e872315ec756436386c60e441688e8e8723160474e43638af63aaa1a5c34b06c60b4474643638b023a6a1a5c57b1d510b26164834b0c1239621a5c5891ccd0cf61ce833d0c12395a19ec5891cc90c961cd83250c123952192c5891cc50c461cc83110c12394a188c5891cc10c361868391059e35a41a5430d834e3652185c30b06c60cf41928d668617069c6c942e1862215ac2b7830d05c20c2c2ca46e594a21e0442186928dc73d3c7a68a1f170112ae4ee89d909560ed2256c9ed095912ee4a184bb16fd0e9e5c18621074d1b865c18627074d18167958f2d0a72181236fcb7b034a146a240cb81090225d44d64561902e158236ecb7b11c6175a36dc6210ba51b6655885b316fd158e000856282b70a3425c816102b5020613580c7013e020224acadf15c6125429b46d784d6028c04042d380020b6c25b82d2846f08b411b46d595762b6455743c397060f0c1d443d187a22e0a368c825043234fc69e87650c1605145ba4417882e2fb420c42e58e6a20fc17246c580ea01ac20a46c380da01dc20a46c188362ec420a46bf9416308c509427f96f6119c5e7827e8bf72de443a8c1b10e517de5c185fb17fa17da2fecb830bfa2f6c2fb4125824a04a235cc5fb170517ce2f98b828d6f17f45c146b590e22de2359c86f16f11ac600388fc8d5f000448246ad856a2d5a33cc2b70cf104060808b748d5722fc5bd46a991762dea353c2990e4d))) (q (q (ReplayFast.packedGroup 6 0x29c649186ae94df248c492852c94cf28243bc8a6694db2dec42088c90cb129a656f83fe94cf24fc20443ff92720ffa355cb7b055a21343554a65808e2dda530c923124a14da527ca4f16f5296e09982c294b31ce42648a4c94a3237c3b744c98e6213245ba4a4f91be1dc2526cb75119a00d407f4a4585ba01b409047338e6e0fc205cca41058a02e412f40cf819e1ccc5bb4a4396f6237c3e5868a8fef1cac3fb4549875a15244c84a4196ee04bc04d8126947b03f403980fe87532e0c11683a8947736fc6e082190442097a51cc49d146f0294208408983ba02240ef4a358f3e1e742984991826604d45c6498f82d61a6a459c0df04bd218647187d48e873e343a5875508163e4c7d085790dea109c4b8473d80661b8e0d181dc880f2e0c5a0840686330b0418c89531a4d1b16330878888871ddc21284431425186e7d085790de90e5e14f826086bf186c43042e1931e36b45ba82e11a2e0e5c238896506bd0e7630d86e313223b5438d843d0e461cf43a188b31f0a3de41ce8f451e6a3c8c7888efd0d8a3baa435c61b0dc626444354a278c3622ca379c61b0de525ce371873c87372644371839a8adf186c2b7443b8dc610ea37cc98f0df115ee458857a85a3263c458897305a23b421b1c8b106c50e4645883908e3322c438c430d931e0c32167c98f059d069e4b9898f034d0b364c782cc8de325cc4c788b10de11ba64c789730dd1182e4c789730c150c464b9898f11620c4477b4a2592e6263c1cb466b931e25cc3354a23931e25cc1af433b931e25cc19d4319931e25cc18c42c1931e25cc16045bd931e25cc2de8e068e07002c38146ff80161bfa3aac61b0ea9119630d84648def186c37b45958c3616522bcc61b0af11d264c88748944326443a146578dc60e722b5c6e31e9615aa315c9911eed16864c88f78893318ac2d084990562195c3124a1196ea04c401a8104940f05d434d49fd8e56265450449fb860210422bbcb7b0aee238c3e582570e5219c24f9c1dd00a2078a0d7c1ab035e09522f2c5e516f527c60db81b904a927ae55b8abd171d27962128a2f16fe0c0c20849d5851606940ee49cd91c61f2c462410182062e8408049c98d46310c34f49c5930a261c12b443396ee033409343f5909a0fd2215c42b08662e321f1c3e316f126ce5bd819f0a3526c64718812935f243c53749ad96f60a8c065868093570e241c58b8c935324ec4d3ca1b141526965bf8ee9071d268e4c886e31efa3b1c5bf8ebd1d9e3bac77e8f111e463cd47a2839d1ef23e143a98f811eee10ec7a08f311e3e3c3477d890d9dca0e3a3a9c61b1f2a24343a986f70af2268620586f5084e25c24cfc88d1872222a4ccc6610ce120ee41d8b7890df2b1c4374997884a0de237dcabf1565002e4c786fb001623fc6d6400b861a002a4c8cf710f5e3dca4c7cd6102ca358a30dc61b16fd25ce1708b7492e33ffc18b480190022e024b7c72b0e1a19f24b6c06d00d604024b5c0cb034624c24b4c1a512cf168c2ba46bd8e5e1b3435e49658c7a366a4b1c30312c3168c296495f8f22257641288108087068c496402d808600b434a46c59d8e3b3a2dac5b50b4a2ab2250cb7b01961282361c6c50d8604124adcb4114a62c3a4acc2570576255639786cd0579254e69f81371a79036e06d80d91415252e181849108352526395872f04ad24ce12b84750f360f5a498c04d125924be5238b0e925b00bc34a418d831a062c33b467f8cfe064c33b492b97062d0c3424929968618c420d487f8b4a15d21ffcac707fd1e3612b82bb0f1a21fa3b1c2ff0d41025e04b80828ec31d8c3b08b8e924f2dec14581a504f9246e40b8791102521ae7898f2310d524665a08794872b0e5412f4095812a020a48bc81704c1244e271850c90c33e543a98861121b103c7d0490992121aba483c16d0a820fca1d0cb790d66309435a42c19a2e0b02170c3a1007a0b82482cee512073aec7674901832e23ea47fcdbf0422370247ecf2b086e3cb247dc25f041a23e601a87c891ef18bc18184111802107247ac4ab0d3a2e3a43fc2bf10fd23ce2988beb0a6923be7c08f8e91d30ce41c948a586fe1e7445248e79b7e20b46e048dd8c62188434248d39bd237c20fcc791102207e444a48c38f22224c0fc8810918300bc3e448bd825202e41d644c982622dda0eaca5d1179073e79584c91e5907360e781cd0d3d07460ea81d10d3d22fe5638aaa83a711a40e984d686271e4418948bd92161aba30bc29b0556216229ec6170a7a14c245dc333065a0952115c2290456095245cc29b04f922d66df88251b8122ce7c6840f0e963e4c7d08860916339dc1748e7890b314f442c4289851e0a245c648af875a03fa453c79d15be0dfc452c195102121ae39d87750e7a3d143a1839d10d521d644c88748f2b226c3ca48a387c603f20a2cd3f1a7a05140a5825e910f1a4c12b487790ee2dda43fc2570ef61a4a43bc2a7024121d644f8b8e90e73c8c79a408381061a5a438c0f5171921be2cc8aaa90db2b7c1bf486b8e963de443088679f0a3e4c7d048618eaa15e420586f50672109c1c944a189422dea42fcae10011216629d8b8c89430a2c2504237845a07ec60f823690af2274130485586660cb41cf4853958e1edc56f8aac90a31ec43da8256908b37c470248078dfa19f2401cb7b04f22f3434044418d76) (ReplayFast.packedGroup 6 0x95a107c20f04162e325c4cab318662aa21d0cb79163a20e41d04b87858e16c4181852f980a14ba5c2c39f15d21a6a5becf3516161ee25b9cd9b0b0237246e588ff1b5a0d2a5b8cb7b01b20a2c22fcb7b08be09f25b7cb81143e1a7a5b6cb4700112dae485811b0d5d101e000817f073e101c5c14b6985762022367cf311e66183c78c875880ab1b3c02a8b7696cf25fc5c04b6591d60dfa38ac97f0e292d8e4c58a2f14112d8649f894108052d7e5bd846717760a0238acb191441134631084d1058d1c1638a87051c22384c7048bdd1bf92d7650d897f14292d6e4a08aaa96b308b44d64b578022005c17782fd09221042510cb830d06310434348b18e521cb415f45a1819e1aa2028c50d03c6077402884e28ad715ac2d043638ad62882192c32506c50c361868dcc8e930b346e745a18b421d221ccc5a11f0d0e461c888b107323b125aac3911d81195e1c88ebe81d33d1c32b40e781ce03a2413cb81039e20ac41386048b6716cc5bf4295852a2dd2583c4fd160d2c1600a8b048ebb05fc3ae4b5382f605c44a0855c846f20ec11b47f792ea1bf43fb4af592fe2a32576c17f15e91ed64bc8aec8d570a9c35546bd8f6a1af21fac3f516f524c6064893096a32b7c5bf83030b6614b20eac93703a924ce2488b7e8feb1f2c3fa44c18cc213023c2c83f0dfa1e122e7c6230b9d06660c089328097012c0cc427984f22dea4e4c9c917012ce606a8042811b0f8c04645818df21602597cb770132049a573c83715cd2cb615682a3133d2c9e4a0893f04ad2c9659f868682472ddc0948bbb024516162c5858517192c8658e8684963f2d0c3424b1781ee2e32586c8410d051a263be868896173d1432b43dd9706297c1ee4b09809e1a52583c25705761e5c41a8af6960b1e2c3b1492b970625e458e883912552bbe4bc8aee81d303a412a4af78f021a4a57ac17b12ee248c3ae4af3809a04a2348cb290d212bc60de819310252bbe15f8aed963a20e45484aeb9266095a081c103177203ea574c4c3098a09520a4cb7902921a22573c6fd13512b8e24b8460926705f40bc88351265037606e80e104a9033e0678b7492e713f4292492d92e628820ccc0c9033224b256cc33b144611c447f8dac889f2ddc0938ba9089d18ae798843b8c563d0421d4917909219c221ccb7700a610e2206c40d1e31212e40d89169093212c424825695af008400f814516e92b564708b7695a32c94348475d89fa243c357439b8eba0e6a567c98317012b3649f82d888fb24ec23e4acb970617d45fd86b895931cdc39a8474955f1f4c52b8aa8911f2244614888e8fdb1fb45bc4a978a8205bc4794a878f8e2b7c52b8ab094e7262412b893f141129be5bb82a3024d29b60cf81a304a904060808b748abb2b7c15d8aa8829330e42ae414390b2050c0a484e28187030c12f4a619bfa184c7028e1a86332dd468b831890cf1c6471a871f067a10f41c887231d7e25cc7698a211dd21d2c77e87551e22102c79189711e6a109c7a286f50cae15e42d088668c373e4c30d4a438d7e2dda29ac2bf127e1aba05dc52d017614d24c6cadb15c2170a4c4c989131a095a4d4c98d0e2219f219bc133026a0cdc1d646079c42181c6fe8e0488f7286c4bf89a908f6095a13cc281177209e24d3c97f134d281e12a84df0d29101e41c840693e70a2c0ef44d98afa136210fc21b043e2e32492c0a10d2d247606380c904a923362398b8c8c3b183430e825e8f7316847c2473986061b02399c8c9119a19660d08a94815b05d4479405b96ea17b42f485d50cbe19443228b7b00b605845808afb0e660684056865916f2233454b45498e6e1cd412b40ad83421a6c3cf857f0e721cc439b873516ee1dfc251850f140e237c271853b0a922de44cf803513e6029c0f080ad0052216424681288e672c0432f8a4f16f117261f1877287d704845db812285ab2dec39b87b880b7290c32f8b7b0bc217ac536873116ee2dfc2e482d50bd61784521865f16f60a3453687330e622ddc39b873504ae17a42ea805b16fe17b41f5893f0d5d172618186c087d71724491891d124a1e7c03c807b14e62d0c50385a311be29841f5884d01821c2c449825f0006098444d8b7885ab17ac2f085d50cbe2dec521828d14da1ccc3988b770e6e1cd42f4805b170229bc54382d516322134548cb43161d2a1e5bf83030d8129be146825716fe01e42e4893f0d5d17262e485a314dd172616586c080b71cdc146873504ae2dd41748b81121e242c543815f16fe15f419083a30b92016a536c65f02c22a445368b788f7305ec0b887b916f52a6e3bb8a0a9487197c5bd8a4310822de2521cb750cbe290c0b08a9b14da2de2553c04702492a6e5bd81a1152a2a6c32c4a7594ea097a54dc8cd16f12a5e5ba8a958b0629fa548c1a116f62dd401d858303ba2de446688410cb129465288b7a8f7323243dc86a8951f13745074a8d90822c745874a8b909a2d045874a89800610c412f4a7f8076077226cc32109b1290e5c0865f16f61cdc39a8a4307a629fc5bc4a8785d20b5253fc97f16f6210458e8b41161d290e53f865f0bd217842bf8a8916f22dec420807900f605ac46f8771150e037c12f89f3119a290a544c96316fd2a1e36d8b7e950b05cc2964a8193d2098253fc5a316fd29ee34d85170a1d29d6001826094e705ac34d808b0a61)) (q (ReplayFast.packedGroup 6 0x135a416c825105a0982643c193037a2032642caa50d05320e58e8b7883a308040e88260990320e45a0868485032dec1438297050131fe795842d1e5931f63f683ab0a26144263dc1650a19315e45086b291732dec14388b88c232e0c30086110d6d3116019869506d60d5a615c40b084e23a237ac6f5084d2c5e1a9835701de2c5a30acb830c02185435c4b998c02180c5c64ad98fda2cac284431998560c624b8cc5712e1219e5cc8c5710cd289e6228c2b15b11d0e62b874286bf315c1af475398ae1d4a1cecb9918ae0e724d1cc571732268a170cc2b188a0b82435cc5710d51d5e62b8a268e932e643ab42d1988a30ac3a482d08e432e64390443d973210f20d3cc2b034d1bc66158c450de11ba66158c450dd1182e6158c450c1528966158a248cd730ac622866a944730ac6228a22858330ac1604471988a11c22decc45185616f2381cc450e05002e622800b1bc637ea205cc570815109e62b842698f32e6477d4c59988a37825f1cc451bbd17ee5cc8efc85730ae42fd4bd18a22144c35b4b2f86d6049253fc6cd16d1215e44d8856934300cc01546b582c21a6a2fdc6b50bf61fb45e848719816202209cc29d02722cba086c50d10e21424086850c862331145cc8c2b1d8e0c423c4cc570dee268207dc03b01f510260038b8c84e716445608a7e84b72e0c4bf878881532dfc06c80cb01a203540548777019e10245f18a0b127e2504139825b04ee09bc3dd8b7718b2036406580d501521ddc067840917c6282c49f894104e6096c5c08b7716f22f2c63883a507ba095c386878498b30e9c5bc8c71182e2182204c0cb01a203540548b77019e09cc12d827704de0c0c3dd8409170218c43108c5918b62de2204c5f317ae250c4a0893f05a6102426f89cd18e223245bc4c7794a618ca363c6c7088102a605480cb16ee096c13980cf05b6137c5bc8c6318e131d63738c738dd60c92637c055101131b6214861881532e0406782770196036406880d50f76163c5bb826f16fe31b40548c6f17de00ec1a84c6f819e09dc06c80cb16ee034406a87bb0b1e09bc63680a918dd31c601d8c6681532eac5c18621015131be01d835298db163c4a1893906a600ea635cbef06a131a62128a2f0825319e0b08c658b1e0772631c8e110661e9a630c07700be030a4d3c3a30f59079624d86248153286c4d386bf159e17ca045c0a90116079248ac9151275317e0b5815d82ba1a6a62ec58f06a1316e5c1897f16413166310884d1705315e7f386311fd11bfe6228de10dfd3146705860695071e7c3188a8311e531263e188e31189311e053809b0cf531166ea883b1bad30765c18c1d0be5310e02e825e987f1ee47c94c39879611a23e0c7cb0c6506a60d487c0986f1bb42bd44d984be00dc26c4c35897a0efc16d85628daf095426f83a50dad2ed620c8bb5083530ce15181a50516032c32f828490bf28c442f433b98562ddc6948953067530c65bf849d00a630c24c4c25713121aba618cb7f0b520c841bc4c2f964e2aa2616c319185734040678d029853286c613c11b0d7d309632b8ed2927b24dc49e825698470954610c0a3082130766038520982f20f441f82568abf2e042af8c490d4524ee5c08a1b08d11af649d86bc93831c4c4eb467f876a26dc4e0867e950b1e2c1818a848dc700bc3714c15963a20e446e4397886227a41cb4a378c5e28da609c3030c5e28e2608c3251c3638c2605c06f1815119e2f885eb08cd303e5bd82a305160f541f48b7910760f6a605c4e314692ff65fe868c9813017c0914c0582c214220bac17502b50c963a483248af71d242bd433d8e920cf238bc7490e2d0b263a482c88de31d2437843118e920c42457cb75011222ba600cc011701300e5c083e318032c7426b4bff88a2115c2084bfd987a1a1a1cbc39704bd2fee3e588e310192fde5bb80cb026e049a043c3030db6021c2964bf5806a08844f94bf3874a0f9a5f6c8eb0f3a1c244cf4be996ee2f9e0528a6e8dcb1e5c3724be393062e02433c7491bee1c1470482c911a6219a548c98b152101be20d806f08212f8631086310d1d2f7e76a89a487b72e0c4bf83da90ef2ddc029887695ef292c57b49719e1a3c9439d892d0e961d542058971084e1bd42bc8fa11f261ee45858f350eea183c78c48d39c3e181c30988d297bb2ddc029810a97b323f40e7800309c5153e5c1884d167a1a122a6c54d0a9e097a5ebc77708d6282c4bf8b8097ab20cc52743958a323e32084cedb1dba04241ca45ab9026204402a85ab06f12f460b28508979f060c0c388008fbb1ddc50d87dc979b206440e83cc979721044304bc792c2168c5e2c0870a6d2f063668b64977b02642274ba792822e9a5d4c93914361afa36cc5a30db10c3e5bf838317520c3a5ddc8c711ae1a2a5dccab915b62ad25dbc843108e095a26dcedb09b63b725d9c7831136205c34c4bb196fe16c40298378975f11fc4664bad8f2e1a4a3cdc79b0d252eae49c89a692b720e44ad4ba78e5e2d8a5cfc0a50926104238acb83148e1c525cec1a300551d2671f82951c790b363a482cd173636d2166c2cd1b992e6e6df8dc117aa36b25cccef31de2260c5c047678efe221a3b2c7650ece09825cbc7130cfd2e56230846d08c62e325c9c57d05b60d4a5c8c93b08812e2e49c8a3f15be2afc55a472d835224c2394c7290e5a) (ReplayFast.packedGroup 6 0x9e65ba80e501662dfa073c96f150d0396294862116f231ec1dc80e7092610440538b7501ca2dfa0dec91113d224ea072c79d16f603943308b4d037a2cb4401411d91763522073cb7716fe2dec63d8661077214a4291862116f212444a584110f3a23ac053899f168217f42f9810f10aa08cc11a87a51926039c6a48461023a03b430c8b75050e00bc13c80ab0f9131ee63d8b7e9aaf20ac2564c7b98f62ddc6ab85290c4212746808d5b16e92f0e2888bc30a15356e5bd80cb00762e7468382331365268607089a09aaf355c5bf4d59843e097a6abcc7b16ee2dd45bd80cb0a52188424e8d0117b614ac01d8b9d1a0e067c0ad4c7b98f62dd222cc90518f23c343ba8f1f16161ee41af8f8108763cc436788fd191a32a451d845898f72de45bf896f0a32148c5438a1b0eee00ec2c78cea950f1afc4a08b2708ea20d457b8a870f8e1e6c2c88c7a9aab1c044f789c88b1b1fb426b42938b1a180c1494d4f854e0a12149c46d052619e2086c133026a04341d64c6f8e1a1e12603c28b005e228c6004b4d90aa348c603480b84ae063c5b445658cc21a0c58e8b828ab72e0c58e8c80837b2d345a08b83077230720c9c1bd0326202a2accd9b18dd11666a7857a87d73e6c7ce84590ab615642b24005800a1d9213ccb7b04f20f5406a839e86db0fac5bb4365970608b43308c1c81672dec145803b0b1e189c6758a1f06ca340c35f8443033e068c5bb83a501660db451c4365851600ec2c786271286172c68a836506d6308459c8ae91a92319c6a54d49833e068c6a48a6c9aa700cc1ab4cb990c6219434f45d791c2175a105c20b197135461cc8f92996f124418f8cb68bbf250c5ba858f0b960dac59c8c0706ca0a2c01d827504ee022463383a3074a1b0c04b85df1a9533562bd8cd51a9f33843764c07846a08cc1cf8ae91a9102ce151862701660c140268375074a28e2283c50d180e141a654ceb316fe3b1c1c78ca89a9b08cc11a83e51a1e35241cf4d4b8076250c2e58b7f06d6343c5038d49874a3302086c1630219351e1458c649a8b2dec26f851a9a872dec06c851a9a833b3c67a414f9a7e053c69e4ad59a76033456a4d3b819e03643384d398a922eaa64bcc9716ed34de06782770ce134d62d98a470f9618b2699cabf1a6224e439a873709fa2aca698ca1b1272282a672c49319c934be7958f2d1a5b10b421a8b8c904b20943e44d2b80fe23ca632c03b18c92df60b48b7c9a4b051c0a14d23866625aa637c471144e1b446df4c0b860600b459c8c0b18dd348615f8515857618b2289c5150a26347e2a088b29a3b0a6c1f4473d8b1e1cf268dce35067915367cd854d1f39346635f8b7f0eee33aa1cbc437072d27ae4f389ed13d5147e310851f1a021e2a68ac3690b962dd2651c03b194527ee3108255074a27ea689c07f0a61030e0378061018534466e48be299d733ac1a94c4f955a313c5544d0f81aa3112686c7770d7d342e0cf817498470bbc6114d0985460fa2682cd05191d341e1f28cf69a0b250c01c4d0396f61afc5058b77019e0a8c1ea4d018782339267fc09b086e104a67ec30305de1d8c6114cfb8b763702610c3c1184133e6583896f8dfa25ba67bc3a5160a095267acee518f133ce5c18b1d108e1a0a678c03b13e533be0678baa99db0a7c3b24ceb86c20d4254dcca315360d4a30dc34b08e1114621284511425109e78c85eb1e063f5478887551e46102c79a834f16160c5c3dc861b084d31161918c44919b26ac4664ce9884a0da4507877706b12336466835892df20dc4b74ce79e563cb46478435085a087a18dc3870635339605084108d33226c34c4ce388e237ca670c4710dcd337e7958f2d11fa0e5a474c8e919bb15bc314c629084d336e75e8ece872f27bc1cb41f3857607ca66cc6e7186d335e7728c791e1903765bf82f7070e0e02059c62701ba02941df8cc10166104266acdbf1b8228ec14c882c998f1ee47ea8cc699a73c647898cc896332c645874cd19c620c92667c25f07460c6a666c4711be63812459c41b00de22ca665c2fd082100e601c838d06ad3326791873b0eea24b4585874b0f72331e7c98fa10af21e22662c5911561330e5c18bb707b5330617e86a0974b28fc37d435b80de0e8a1acc35b174a0d6265fcd9b1e621b3c47e8c8d0e9228ec3778cbd8cd615ea65dc5a316fd32e614881de92b72c744ad4cb7877211ac06c846087d702941f54cb580aa042a659c54914152e463648b908beb1fb456c85f502c20f22658ca1b12722852594cb2916462e3a15cc8c7057132be39485e48e1f1c3c3c245e591c6179461d86728de31bc43a4838e995b306c1de4cab94a62cfc5464ca98dde1d22653c90b14e1329641a883704ad328e235835299432dd42e585af018a0eb264fc3eb16ed2c365c18b1d1619228670888a11c253276472800896272dec3df88410d51247e58986849213247c48447bd877211ac3de46938f2e1a4a31cc63b04c21b2c31c4c9b91be231264ccb7b0f7e1aa264bc991021532561468b26951336b454449059d8e2dfc759838f12092bde3e3879715ed324e5c186210f4a32461cf85f2951328945444c2b88ca18a46154c8f91fa097c646cf2b08623cb2544c47112ca289a486cec716fe3af4767890c946728cc00441699e563cb447e8a89039d05760b4815c991710dc12f4c89921e)))) (q (q (ReplayFast.packedGroup 6 0x156c3a140598f9609dc138826904ea04ec41985b304b6313c08e8b7f0c4219244a1826b18de0b94181859b16ee2904053896b089e104c3c58d071322317c5a640578f96326a01cc5b300be2dd401c805700b22dc43e88b7b033e068c31687af01862dfa02cc05916fd02ce3098e1a80b30c0c5bc80b30072015c02f862f17062dec50d844b08b6115c5ff8c13014601645bb87a514da015c2d98b79016600e41ee8b7b16ea0364145805f17062c7407c8a5d0d8903e65c18a1b089618bc1818bff014601645ba80d90aca33cc316883b057605d44858c07018501665ba80d90f5e1eec2b28267180e242c5db405780722dec5ba828b00be18bc0598b830b662ea46778a1b127235845bb8a13014a0a8c2128121024e290416281350266138c02b87af095e1f4460740579786090c09d80570b3a065c141863f18c208ac180841280af015414585b302760444333866f00b20c2c02b813b0606166c630841280af015c2dc81a3005e03e43e44243927218bc5bd845f10061f440d1822b15520c0452982430a613186088810f821e2e3201cc03916fe2dd4235803b0b1e33aa01ccb7f16ea00ec02f8b7b00722ddc15180cb0b1e29be182836b06e60d5a01cc0b316f22e0c1ee8b750076017c3178b1d16fe0c0c38a86fd108e33cc395867d0f5e294c0538a970b1e33ac50f8bd7141e1a7c4a18c69086200e4645471580762c9c35f87770b1e33aa07bc03b164e2f5c2c78cea818718bc181849119fa0cb461140918186106a02fc0b317062de45bd805f14362dd449c80db1bce37f453783191c522dcc5f18df114c238c41928715081e3df43098d9b059e0b3462c8df51c12387c71a833d16aa1bfc38282c90722156c7c68c151fa62dfc76385b10b5a3b4c38d89a50bf61c8407b8c6107761154223809098c32dfc5c18fd31bfa184c2ad8f8d06322dcc5f18df114c238c41928f7d081e366c16782cd18b237d47048e1f1c6a0cf45aa8ec71da626942fd86ff0e0a0b241c8871b0e4203dc248830316ea3054037844c81ef2dd47d48f3d1752334c5bb8d2918f2254c48682e119b102465ba828b0b66163c01d84a7147a03f41ae844d18c2023407b8091061616e2630c28b032e123c47d4bbf9b7e370451d821d085210bc30c46c5889624e45ba896f12b20aec01e83ef114625343b9444d8b1e11ac01d831f094e0e8c1ae43298b82097a02fca6f1bce38a45bc80b3170630545bd844d0d8a2dd406c828b08d600ec07f8a3d0e2a163c62e84a71946318402f825f0652170417d816105de24cc20d46c58c26366c16782cd18b237d46fe8e091c3e38d419e8eb30cae1bfc38282c90722156c7c68fd31e323ea479e87151efa103c18c8b7317c637c45308e31064a3aec5ef8ed50bf61c6c3908d5f10d511367148b791bce02cc22684570c26366c16782cd18b237d46fe8e091c3e38d419e8eb30cae1bfc38282c90722156c7c68fd31f523cf438a8f7d081e358a226ca6f01662e0c5bc8839182a38a45bd8de71aca1b145df858f094e2dd4145846b0076328c07f8a3d06a21134630805f08360bec12f435b86060d6a6b2c6131b360b3c1668c591bea37f47048e1f1c6a0cf475986570dfe1c1416483910ab63e347e98fa91e7a1c547be840f1ac70c645b98be31be2298471883251d762f7c76a85fb0e361c846698d5f920a31e2537c0b317062de458e88390f5e1a0a474c43b1f423e042bc8f8f08ca3e7c20588e8816702cc5bf8b7b0cc232dc5ba40e597322f0a059c0b316f603941168b790b662dfc5378d5f016624e450d86be9abf2ddc151880301962dd2537c3031272286c31084b51abe34c435f8a13019e2ddc21280a50546304c2098a6f058a174403b84e3178531ee53681751a8902ce5bf80e501662dd2294c90b129e0aec1f740ed896a163c4d085291a0d03966b18c7b1272286c6cd82cf059a1bfc62c8de71bea1c1471482c916f2184c6fe8e091c3e38d419e839101ca3e347d48b7f1d8e2dd418c8b7317c637c45308e31064a2d54769871b134a17ec3908d6516f62dd41458b7f0b5a16c425a8f3d0c4238a432486bf1426036c5bb8d29084a254c17086e70dda15ec4868c7904f23f542ea85eb17861ce42a08513066e011c01a80ff01da0b726b2cd651272286c35f4d6596ee3532076c0ed0c2d358e2d98c7b16f2357a6b0c939148e1bea2acc4710ab237026afcabf12720fbc37d87cf0f5613f263dcc7b16fd33b669f8d3d19da051263dc62116f62de418184b518f6067c0d18d07074a09ac11a8b750076034404b8d5d174a352c5bb4c7b896a2dec5ba803b18f614ac6a68ba516ed35764a1811d0b1e129c1d185ca9a9b0c0c3108d5b1a971274680452b8b1e35342954d0f84d6356c4b78b7698f72dd401d8b7b051612d4181862118f62dec5ed852a98f72e945bb849d134234046388d06974b1afc3bb858f19d52d36217851c8a57250c01d828b0b1e31c46a58d0f0b9602241d280d1012e0e8a294c15b02c2145c28642799efa103c669411d928224fc58340e58a4614a40728279023a2dfa13ccb7b01ca08b4294852b0a32148c2d9827914362d341518c7b12722e945098bc3084a174451b4c7b900633bc07083a7033e056a5a6c2791272286c35f8b76823b18845bd822d0cc212446108b7501b2350c4d9811c950f00ec23f859319d5) (q (ReplayFast.packedGroup 6 0x18841b286dc8bbf0ee4310894b13ce27b442f8b8e8b73124447b457b877224e43108b7918de15ec556862d057e22c436682bd12a22534600457b91c62de435b87ed139215ec5bf459d96e62f8a2bdc3030922252c2088d5513d2029c0fc826100061b2c438455b8f9600e2295c0590a56198436e452b8f9600e228fcee718f10e667c083990ea5109e19280390b6624e43e58c4e864b01642c78b7508d600ec6758b7e84f32dd401d84f304f10c66156868a84f303fc145868a83ef059435940f98cc232da02cc03916f207dc69887350e6e0b646f38b79007203e418c8b7317c637c468b8d9b03ee34c43988d2916ea2ddc4a98a270c1216cc699830b059e0b3437f8c591bea1c1471382c918a238d419e839100b23cf43098e1b1c620c945aa827885b32e0c15f8b0c84f31cc45bb840f1a523df439b87350c5e3c642d98fa916fe3b1c2d88c131da636b438d89a51e061f2c2fd843d1e2218b47918ac9057e1cec7c68a971faa24b413c874b18f224342bd86ed0c1622d40b48f35084e2c2c3dc875683ef03e402c803916f220cc16c803900b203e45bc8b7503ee0c2c419851f16fd0b665c18b0d07ba316c52e8889110a152417282d90ce1147e2c7803b0b3616b45438ceb08e61f2c46f85d70ce22ddc0678a6f053a116642c80e486171ebc25a8b0c83ef2de407c80390b6607da07cc0590c5e00e42d980f91a62286c49c8d33019e1cc445b87350e6e284c5bb862d155a12bc15f8b75084a02941518591094e2e0c1458a41058a02e4116832b07820efc2e8830a81f303e45bf430b94da19b2088c1a30dc103e65bc803900b22dd4419830b17062c341ee8c5b14ba152407b888905c9016601c8d9b059e0b3437f8c591bce37d43828b790b6637f43098e091c3e1c5c5ba8d1706322dcc5f18df114c238dc19e839100b203e47138e31064a2d540888d311a661cc47be8b771a52254c51386e70dda15ec75e8bdf1daa17ec38d87211b361cc45bb89531a52289c37386ed0af6103c39b87351e7a3c642d98fa90f9618b456482bf1f1a3f54435890d18f104465bf8f19007237f407c8b791bce0c645b98be31be229847138e31064a3acc75d8d9b059e0b3462c8df51c12184c70f8e37067a2d545ef85fb0dfe1c1438b83911daa1c6c390851f0b1e3df45ba803b00b220cc79e85b31f520c0c2d88ceb022236b44828a1f0f96237c528834b18f23c0c2eb86710d163c4c5bb87351e461cec49684591faa3f4c60a82bf096a2aa45938d5d175a33fc65c451f96f216cc0fb40f981f22dfa121c135048503e601c85b10f9636b407c840f1efa01646cd82cf059a1bfc62c8de71bea1c146fe8e0916f2184c70f871706322dcc5f18df114c238dc19e83911a2e2dd479e8f190b663ea4763851f1a6224e431687310e6a1cdc55684af15922ddc69482bf0b22129c7c68953144e3f5437386eb064a3c0c5aa8ed30e36269421e85fb10d63c4463c8f23121a1cec2bd892d0cd61d5c45a8b7c8a3f03e42078f7d1b360b3c16686ff18b2379c6fa87051bfa38245bc86131c3e1c5c01c831916e62f8c6f88a611c6e0cf41c88b751e7a3c647d48eb30076163c1c7865719d61c747698a1f1dd23c0c2fd843d1e223c8c39d892d06162e0c7e98b0d07ba156c3a187af14ba1ee425385491616282c6828f3486172dd4141858f022200ec18180a90c4212d4185862116ea00ec181828b015231bc68c89431aba14ac6a483c10d850c2e5bb8b9d1a02341a141c28b033e31c207ccb79007201645bf8b750b6634cc01d883304b6188414580a90606166c2d68a870f9603e46278943128224fc08e8cf905ca2ddc0538b9d082610441d2851f0466067c62f8285053623342158b4c80b3366c16782cd0dfe31646f38df50e0a37f47048b790c26387c38b803906322dcc5f18df114c238dc19e83911a2e2dd42d980591c4e38c41928b55050634c4699873116ee34a44a98a270dce1bb42bd8ebd17be3b542fd871b0e42389c3098d9b0e6234a451386e70dda15ec39b87351e7a16cc7d487cb0c5a2b2415f8f8d1faa09e44868c788507366c16782cd18b2379c6fa8dfd1c122de43098e1f00720c645b98be31be2298471b833d00b2389c718832516aa1bfc382871707223acc75d8bdf1daa17ec38d872105062de401c80590b6607da141cf7d16fe2dd401d8eb31a2e20cc3098f3d1e3216cc7d483030b620e3c6d68ec7120a1f2c46f8a5118f23c0c2eb86710d1634dc7898f0d16ee34a439a82951e463c7c4a9873b0eea32fc4968b0b08760e647c087531faa3f4c2f085e90bd60afc3618d5d155107de41987cb11be2bdc3388c4f00bf1cd45934059807209c413a85b30f9601646988a1b127234cc31687310e6a1cdc2288b77057e2e0c3108b7f06063404076405980b2163c0888b7e80b32de401c8b750076237c3e5827504ba16cc02c8f7d0b1e1f2404481f712be05a42c7840f1b360b3c1668c591bce37d46fe8e0916f2184c70f803906322dcc5f18df114c238dc19e8eb30cae2dd401d86ff0e0a1c5c1c88f3d1e323ea45bf8ec7071e33ac769871f143e3ba478185fb087a3c443918f23125a3cd458587b900be09dc13a858f188a0c0c12e8b750076319c3108d070bbe34045214243896a2e64195411186e2345207cc7cb0b66313c08e8b7f12861cd4674405f9fa6) (ReplayFast.packedGroup 6 0x2ddc5178a0f143e163c67541bb96c22a42091ccf916ea24fc01d8ba481cf0f143b1402b96f22dec0158b750b1e048c0dd803b19d6287c23585190a46039a0ddc58f054600ec0658a6e82472dd401d858f19d6148c28c846b143e039c5bb402b96f216c43ce803916962dd401d802b0b1e33ac2398a1f08d62dec14585230a3213dc2cd85ad0b6605ac5bb80cb024606ec0b58b7716f6032c01d858f19d611cc14585230a3213dc2cd85ad0b6609940ec84f71286199c1358d4883b3313c2218bc3173204cc227810505ba018c1b98d48837706ec291851909ee343c33341bb989e2aa45058bc30a1a295452b83650fda2e640b281bb100604cc161883b0b7e315a091cb7b16ee032c3ce8b4b0516077c1ea82ad165a0dfc40880a70e161c4402a85bb0cce04bc221812280572de45ba87d10072148c28c84f70b3616b45bd802b03b219845b841d98072148c28c84f716f616b42cd8b75005608b401d8a8705161f440ec8b7500762dec14587d10072148c28c84f70b3616b45ed893512661f44291851909ee0a045bb87c7127e0c9450f858f19d50a064a68d0283b3202c22f8b77019e03540688281145e076450489430c2900ae01d8b7b05161f4427b816b126a2d2c3ce8b77019600ac20385e8929b287c2c78cea926b00ec5bd828b0fa213dc0b58b4b0f3a2ddc06583e90bd20a6c491893f0eba163c5e18ceb08e62e62499c0cb1a11244e009800f15091c8600b801317091c5e49a818116d514d60bd817f0a690e4638b839085930b241c847198e2e1c62205c2c90e310d3e205834e8673102c19c45fb8bf61c82486c5fb1e2524162fd8f10861b0c3462c42cd859a316219ece37067923366e58be290cf002c43346d784561b5a45bccaf16f5101e0bd840691132c9c4ac478d976e1e323d1c83b0f4519be3378b7a90e335545c041bd837a2e022ebc5d716f517962f28b7a90d732045c1485f845a30ca421c7311795202e5ac8b7a8ebb05ec3ae47d980222c123ddc4b3033615fc43f4647930225ba149c64705251e9641a8af68d0f2f545bd41d5930a0752183c055060d199e49f89410a0f11d428344f797062cfc529868709ee199a3c2c1a31341141e12b8b070a0e20d40b2879a8aaf15542ab83ac8a9f11d42a740f592722b2439b8735155e153a079c0f301ea141a258c9e109611d4e0998135132204345cc855517851d0e3e5866e88672ddc4c884328d932ddc0988aa6813f027c12a44418d921102002cd3f1a7a00140a2471587c61a5a178c2f10d411bfe38888068ddb389c66840519696237c02846eb91be1b1e41988c48d8b2d1464e466f91be20cc338466d9c3631ca09cc13916ed171611682a30b8919ae5bb80cf143628bc50746678fda2f0a30ac58f0f76185458b463f945e32c22f4cb7b0fa2177e15d83d50e222cb22bdccad179d15de0dd8ad90779156e1b883730241153e49e8ca704ad14ae23886088a2f0f1c1e284ad94da09ea1ccc43b0731121e5bd82a3045a200a213ca1b1272284a20bc9e113910d961568b2d0e22202a192ca2f1292283a15ecf0d1e4a1d6c79a8f31161610ec3dc8f811f263e3c7d08f9f0af215bc61541d994a600e459f8b1d161e211c421871516fd072649f8aec82d72d2c38988eb00a31e744cf4039807216c45bf403980720d945c18b79161a014452f8a5d0f96210446f85490ce1056e14a83ae80b30f8c080812f114628440e181c912250146028830316fd01462d98b79007201641928b7506ca2e0c58687af1a6a0af41dd83b7082e2ddc0ad83b70776026c5bf8a6d05161f2c691825502c201442c889391559056e01c88df00b20af41db83bb16ea16cc192836517062de4586841716ee109c02c82bd076e0eec5368b75051616cc01c832506ca2e0c5bc8b0d1a6a2fe420b8b77019a1f2c52f8a530f5e210458e88dd02c205ac37e893d155a16440ad416b939233fc24381d909c605ac12f442785de348c5bf415b80a21434520851704c6056a0b5c16b0a61105e52f8a5d16f221042bb828b14da31bc20b41d9800600d426587c903b2257220bc8b10f96297c49e82bf155a099c366859104aa1f640b0803d03b90af615e85b116fd0af615e830316fd0af6192803906ca2e0c5bc8b0d0b661f2c49c8aad10822c7446e8059057a2ddc2498b9f0d82104405388df06262c746aa87cb14be29742a481bd05ca09845c882be857b24e45bf8b791706210458688b111c62ae456187cb163a23742d98491129610440538785057e1b3415e8bfb03d225444a6854f095a11a21b2c03916f220cc1b2440994fa29e44cf436580b20d945ba842716fe2ddc24983b9096a1884181806f08990d961b285b116fd078e63f84090c0907860f18ba103c10d962ad80590a560c9449c803916f216cc471857b0dfa306c20b8365155a18b45618ab914ba2bec45882bf18921b3415e88c712a2253423485df16fd0d961dc862106ca1b7220bcb7900720164192852b0ab615ec60d86fd0e02238c1dc89390b6617a4556862d14ba2bec45882bf189207ec36682bd0d8e216c4a8894d04c2224449980a7082e27a423445e9807201645ba852b0ab62dfc25a85b309220ee431085f311c634ec36e826d10aa302c649457b91c624e425a8b790b6615ec58e8aad0c5a2b0c55c8afb1162273446389c90bbe2dfa2bdc57b0772))) (q (q (ReplayFast.packedGroup 6 0x166c5f888bb06e6034c2248ad516ee1d4c0948063020103ce65d8039024612d45bc8a7902c214340798ad916fe16b45f883731436112422e83bd0006138c56a8b77048604a4035810095ab1cc431f4aa7813604a2474cf3111d12a165bc889b106a1dec3594a7d845e05d22facb1d0be929e646f8833129923e66478ce711f129be3f68b1d17a1290e5bd839f1a8528ce3098c7293db0cf41c849b5859626fc20d442d886210b2074cf3101d11bee06586fa93430334571496f96aa3b4a040c231010125363c8889b129924961d28924910f1f0c443495f983e22524aec79d114a2044410826092b33b1c5bf8ebd1d9e0e3c67a41239976048a087c609016503c6078810e8ccf0a44632439396ee031c333433986720e4a372cb7b0dca19ba4a8c6271841253644a8c1f03f524ee75d893594c23342411cd3f0eca34f2410c82110462e3a2a8c0550aa124ce02a880e8ffb1b3427e47c58e021c2c3534763863e2b8a37dc28b032e353a203c2c10695064677489048247064409185b30f9624e462741c7807611ac07e419181ca2dd40918b7f0b6606445bd80d9038e2de428d88551272313c25a86fb0f9e039c524827b19f225ac5bb41c78fa218b462787af1496250c49e8b7f04d6039c53641919a62286c49c8c4f0df6064427e81c716f21ff2091c123007216cc3e5840716f1048e5ba80e502462dfc1accb7b01b211ac1ac412396fe2de45bd8b7500761d8c11a87c5024625045d247c596ee03946ad476396ea2de401c80e5096a2dec145803b0b661f145bd828b1286250408e812304d62b9c5bb80cf16be1e144d98a6d074a1d8a3e2cc4f174a1f445af8b768a2f34fc3e28d3c86b30c7c1ac836906d6118459c85168f132de46f3861319b110b621b842d1ab11d16485810c8e230da459740e58ace039206fc0df05ee104a372c7350a921f0c3724667814204a230ac90d1991181e7928f348a532d2451942b99b7e08746e040ef945a28a45bc887510662c8c60d82b90799039607280ef007214a407780e50b661f2c55f83ee8a531f2c2948b7f16ea11ac01d8b79096a11345ba866110662b5446f8a3d052a1a2a294c5b3027634cc6988a1b12721cc439a80cf142612d42c78b7916ee2dd45bf8a2d0b361f2c29483ef15862ae43038b79022611cc08685c3000e1162303c2430a4720cc46f8278848704bc09981310485043650d893b18361a92072c0ef0f962dd40728b7f08d600ec2c78cea81cb2dfc01c80ef16f2379c309883316ea00ec30785b311be101c2c78ceb143e15dc5bb8ec71d66366c16782cd001637d43828d17185a16042d88dad069623346f88e0b0c0e1c641c7871f16ea00ec2c78f03087a34a42078f7d1a6e3cf42d98fa912a6289c3048e1b067a195c7698ee9120a1c9449680e51286282c55487350e6e0afc23a8fd51f1a1d2c3aa834f062e1bd42bc8fa11f261ee45858f351e4a3c3467a8ecf1d7633446398e270dce09a45378dfc81cb163c25a8b75150e00ec09d835701ca0e1c08640e596ea00ec2c7835706d612d425383a306d22a1c07281290d1601ac2914577945e1cc45074523852a0412203cc4f0f4a047449f854915cd03be0778b7e878b33ec6df41d999aa1bba077cb7b0cc2076450d89390d7e2ddc1c78d9b059e0b3400585b11b5a36d469482c1069623346fb87050072284c76385b3096a34c40678f3d1c52183c7d48b790c2603bc49c86fb189e1e9452487cf04ae1eaa077cf7d0b1e379c2538df11c16181c68d82c90e3e2dd468b803b0516254c1418a230c123c0c059843d19a22d547698ee9120a1c9449680ef14361afc6948d9b14461b9c3058dfd1b7e22d447385771a0503be61b8ebd1d9e33d4077852904d62dec3c28d0681df103c7be86611e7a183c7818f0d1e4a3cd458587b90e9a286c07785d5078a3002077c0ef072a2f0c4dd87ed12750f165e1853f075d07660ec8b7886cb29b41ea426591d61d1439589490f2e2da20eccb7b16ea0a2c01d81d9033e319a0ecceb31c52366c16782cd001616c46d68db504ca34a4160834b119a37dc382840b071e2ddc5ba89531f5200e40158f8d096a07641708df31c16181c68d86570e3a00ec5bd86611e7a19242d6860f1e0610f41b2894306e60d841b883e51d8e09ac7698ee9120a1c941e28f7d0b1e103c62e892d1bce129c239874b0c1202cc6688ebb1d9e33d407785d51786185c203436596ee2dec3c2828b007619240728365023a09ac68343658b66313c3e88b2b0076341c135858f0576172c6758089121e0e1c50f836489ef2d0c4974407866e0b721e2c5b31656313c15d858f121e1d746758a1f142626d42344365875e135a140cdbf105a3702077c40f1faa1d541a783170dea15e47d08f930f722c2c79a8f251e1a3c0a072c58f094e2ddc2cd85ad19d60d5c077836906d60e8c522861705360392132ce2900563e3425a8b7b0cc207645ba828b1d66366c16782cd001616c46d68db50072345c616834b119a37dc382840b16ea00ec5178f3d0c1e16cc7d4838f0c8e2e945938d5d128204743e38551147a3b1c7be8a1f0e3e103c6f38f03141e37c421e87451c16181c6938d1b0ab2195c3048ed301663ba466889051d761c94767892d19ea1d2c7868f251e6a2c2c3dc8f931f4215e43c48aef1fa9076601c8b7b0cc2033c5ba803b0196) (ReplayFast.packedGroup 6 0x2dec4ba897d1302353415d8b77062e12d413d434f80c603f218bc26706462ce42a8811a81e73b3c67a8f0d0eea3c7c585839901e63cc40c48183039d0af6015897f170509ee4c1897f044103b65f586211a9603b2132c3231aa508de1b4835a844318842f98c93046a08cc1f241d9930e261457f851481db03b40cf8d0683870aec7c6839508ea3314283418f9be229820accb7f1d8e0e3c6a04157876a20ac2e14009945a2d24476800881cf0cb4073402b96ea00aa07bcab3155a1f3c15f402b81ee00ac2c740f781ee24ac5bc40f78072168c5bf40f59bfa1e22079cf310d9e32340ec874881df0b8437340d38e12225205acb771a4e1562055c34f062d01a649c8aac80b337c449d402b9b360b3c6d68db51bfa048c65d840f096a00e43078fa91efa0394166800b16f2379c3098df50e0e382470f80591e7a30b41a588cd1be2298419e839116fe16b42cd80691d662a1c01d838f0cae3b1c675871d1da611cc7748f0308b217ec48282b90e4a11c449686e718e63aec7678cf51e1a3c9479a8b0b0f721d3401581231efa016479e8cbb0072183c5bf8069071e12d45bc86131bfa366c16782cd1bce37d47048e1f1b5a36d4616834b119a37c4530833d1d66195c7638ed31dd200ec6758f03120a166c54385ad08e6116415c84710dce31cc75d8ecf19ea3c347928f3516161ee4005870707221c742fd8725125a056428b8a1f1f52039441985771a2e34a465e8ca90eb63cc421d8f8106be3f546418a9114ba297c2a48ae701ed00ae714802b186e3e346548f930eb623a2034ccbb007201640698b7b01de048c25a8b790c2637f46cd82cf059a379c6fa8e091c3e36b46da8c2d069623346f88a61067a38a46688b550516286c5bf859b0b5a002c38383911e7a3ea407281570156055c65d803900b2034c5bd80ef02462de43098dfd1b360b3c1668de71bea382470f8dad1b6a30b41a588cd1be2298419e8e2919a22d54145893914362dfc2cd85ad00161c1c1c88fa901ca0dc41b980b501e6090c07a86bf08ce04a40348a6c81eb2dec077837106e6166c2d68243087e3df479e860f1e060d8476d871d087a3b1c76989a5120a1c94496828b143612d46f38b791faa03d40c7843f16f612d411b851b1366068c1d3418f877a2b6463e8161046a0f92055c0f3048625ac05585f108ce176c1df89b30a1209540e18067020902ae2cd85ad04863df43078f031d8e3b4c38d843d134a2414392892d16f60a2c71484b516f2184c6f38dfd1faa02ac7be860f1d8e3b4c38d843d134a2414392892d1c52184c6fe84b511ce03d423882ad11d61b9c2278803186e10342ec8ebd178614641ce40ab81563c344ac8c370dce11c46df8dc1116a08841de87ed18360cac14c8800815712d47be8f251e6a2c2c3dc80ab13660e9a0abcf03197600e402c80d316f603bc09184b516f2184c6fe8d9b059e0b346f38df51c12387c6d68db5185a0d2c4668df114c20cf47148cd116aa0a2c49c8a1b16fe002c38383911e7a183c2d98fa91efa0394537818f01ca048c65d84b516f229bc781803900b2034c5bd80ef0c2637f46cd82cf059a379c6fa8e091c3e36b46da8c2d069623346f88a61067a38a46688b55051624e450d8b7f0b3616b4005870707223cf4207860f1f523df41b8837306c23b1c76d8ed30e3e3ba421e89050e4a24b40798953048610fc0ab86bf1072256c694894d1f1a0ef468b874b11ce32f437889590579063e3ec8ec71da61c6c4d2843d120a1c9449680f312d60e7c13d87f50d0229b4156826b02ae109c5d5883916862ab45148a2d15de25345618ab9031e21d440688910956029c38a89c882af3c0c5bd84b51faa03d41de82370c4217ca07ace290c2637f430788e708e21b9c61b89591e1a3c9479a8b0b0f721d5c4538b4b0f3a1f3c3e385e902fe153a079cba916ed03be065866a81a732ec02c89391436048c25a8b790c2637f46cd82cf059a379c6fa8e091c3e002c3838dad1b6a00e4616834b119a37c4530833d07223cf420785b31f5234c43e58a7915aa284c39a80f50e6e345c5568b771a523b1c7c68aef15862ae44a982e11faa03bc3738c7316aa3b4c38d89a50bf626946d68f7d1e060ef448288e7197a25644b840ab896a17c4079405981ca034c1ac80d316f60364145812319762de401c80e516fe16b42cd80ab0b3616b45bd80d905160a4c25a8b7917e20ccc1b98361065a215422a844904f617d43fa8681055a01643c8894d10723074318899f014e1c4c094824316ed01661568a1b051612d45bc85b3077a321c1328b77053601643a9845909622722055c0ab096a039c5bd80d905160f1c2238a6d1a86290c2ec802f005a28f419540ab81561a04156837702ae2ddc44d87910e260fec4cf8b4f1839055e65d859b0b5a286c5bd80d90516048c25a8b790b6600e40728a6f077a02ac6a187f50d020ddc1568b77190e03641458293096a1c4c51786cb04ca055c33a435986b22dfa1bbc293096a26840abc46305361162055c4b501ce166c2d68b7b01b20a4c11a839f14da2ce4055837708b2055c5ca42658e2628bc365875f0cea099402c890b0ee502ae5bd80d9051609f452180ab118103ce2ec8fd5178614643ab40d381e632ec01c8ad516ee039406987bc81e7328c18f8b7e81a7048c65d84b5052600e40798b7f0b5a)) (q (ReplayFast.packedGroup 6 0x2be2838b8316f22c7442088c9015e16a418c819b04ba0c642838b8316f2210446485a916ea09945bc831918c509965bb80530d56127464f80a712fe02c44038631069e143406580cd090611ea12ec57d0f7e15d458982650cc6023c342825d190a18c450580eb069e2dd43bb84250b960e8c4b68c6310ed14365bb8a4505ba04c41d6843989c60be429b431996ea033c2838b8316f221044648c5b0e6218c45bb834f091e12741d687bf0631013e2488049009e0bbc459431996ee014c21c831905b9141e5bc85070cbe1a1a283c4bd0ffd13a6064869489b7238436344d58e62318a258c43d0e4512be23583c9134111763968254881b25d420640af815e0c8222acb8310820f6a1aecb83108209de58e8276815f1efc05785a916ee1274029830306f102be0578b83109a238417988c916f106b65c1884d163d02c65c18841164102be3df8b79119202bc0588b7510660cd42d4845516ee014c24e81ad0d0e032c1538bdd10ee0284326816706ba0eb20b3c15f02ce1c820d6cb7708ba06b415680a1193d1156419873111c22312057c0af0cbe1a1c5bc40af897a2de405785a916f220cc39888c908aa2f92057c4af10662ddc24e80530f7e232422e82ad015e028464f8b74815f16a40d680af06f112be2d4857517c911760d8868a88ab15d40d88c98889b1cd4573440d945e1cc432044098d4a21a423441b5907a1a220d6c1b503590fee2a985c6878f13542ba40878c42021a1cec7370e6a152408d8b270d5d0e6646a868a872b1c4c1da89211696275a1bbc62112c5079630f81e486db160431e8d1086d3189c5f943618c42244a1afcb77025e2ef21aec0b7017a0dea1a7c16d0a8223ca18bc91d0d910af65bb849d06d906b60d6825484f71244230410f9bce37c40878b7884ef1a1462a868284cb09dc2d042379c360cf2110c7af155108764558aa883c700ec23580fe805700ac2d88b7e83872dd468b833a8367006c00c801d11f504ee77485fa822730dc3098b7881eb2e0c25a862107cd03b65bc86e90c2630da047c65f12fe2e0a046ca050ce101660658926805703b4015883316f100ae6f38b7901da237c0d9805916fe168c3e58d3717d600ac4c185b31b360b3c6d68db512ea25f44c0897f01ea12d47ea8b750c4230b41a588cd1be2298401d81cb0b1e129c0f185b30b461f2c5bc81cb081e3df41c786131bfa366c16782cd1bce37d47048e1f00161c1c19e83910c422dd479e8f19096a3ea42cd8beb0276237c39c849d082201bc05381c30c42352c5ba8b790f960fbc55f85910486148c089847308b20a442d7808d011e19a4332828306b1070e7598a870cae2efc763871d08e23b4c3738ee918e617ec75d81590c2a3e340e1840916a5078e5bb86dd04ea09742fe86491a8e27cc361860109d228d44088bf5043a333c636825e8397047462740f5940a266202cc0ed00b220cc5bc405981da2dfc2d187cb01ea00ac0d989830b6625d44be89810c4212d41a7858f094e078c2d981b30056260c07a8b7f0b462fac5bc897512fa26045ba8a870c4225fc25a834f1efa3b1c7598dfd1b360b3c166800b0c261c1c6f38df51c12387c38c838f1b5a36d4616834b119a37c4530833d0cae1c7478c8739093a01bc5df84710dce31cc75d8bdf0bf605644868f230e761dd422683631e7a36b46cd8b79185a0d2c7ea8f191bce3ea41c78eb3059e36d4781834f1efa072c02c41e3846e2ddc132827b0db9076646f82950d1503d6015897516f2184c6fe8d9b059e0b346f38df51c12387c005870701da2dfc2d187cb005616cc0d981d91306237c6d68db5127212bc0348c4f0c5a2dd42c884a7185a0d2c4668df114c20cf41c881e31e06188435b86031efa2de43098de71e323f542d18fa917d616cc6fe849d0e7201bc208844d177e029c79e847103f21024373816918e62d541ce8ebd039603d20f1cb770dba0c5c11041cb9c4e1e1411041b3805625fc5c1410982120a6426d40f388c62162076c2bd00562dec079866112ea078c0e5897d05763c6479e8b7f0b463ea41c78ec716063f5441d8e290b66366c1678dad1b6a37f416680ed12fa0aec627811d16f103b67be840f16f23c0c41a811b164e099c55680ed16ee349c47588890d9a0b0443681e9101a255c0d9834b1f1a073c75988cd10cd0d6631087851a96341a079c1e3107600ac15e8b031306188460e40598c2637f4466805901e50af6015897f1705078e2d9802b1b360b3c6d68db5185a0d2c46682bd03c625d44be898112fe2dfc76385a31bfa366c16782cd1bee3824469800b0e0a38a468d83911d66195c1c7871d1da63ba42fd8b7516f603e479e8fa91faa3c641a78f7d16f2379c78186131be224145308f2319a21cec75d892d01e50d3e15d8c4f023a2de20f1c02b057a260c6cd82cf1b5a36d4616834b119a37f41668df71c12234c00587051c52346c1c88b7b16ea0a2c2d9803b06b204ec32f86610c923ea40ec8f3d1faa25d44be898112723c6415d84b5189e2ab431085fd1efa164455c8ac3128e2de46f3840f050618042538edd1be23c0c5308cd116aa1c7421e8b7f1d8e2fac2cd82371da63ba44828f230e7624b40f18b7506820dc418e83e50822137c1a741e386ba11cc30c82b908e203d44ac89a312e2078c0b48f8d11da2d1c461435980560af45ba85b316fe) (ReplayFast.packedGroup 6 0x22430e81de8b2f165c29d85329127252423e8a0c91232ba412a83a5111b0b6c660487f8b1e1434171838706a121de0b2877d18c91e0e46f89168d9f2254367888c8d9712d442c850e87671b2c40d83b28d331e0c34c47c590ae0ed43e282608f5729543d548698e16277c4eb486791922b2402b41af81aa00c40d746fb8f7e158a2ffc39f0bfd079632a81e482a724fc4a08cc282a3054c0a8861903c918d651e86350f59155e2ab89908cf308b40c7cb791bce063a2d3c28f0cf116965bd81a316e1109e0cb8cf087a725d421343c784661ad2193cdfd0c2631d20cdcb81033615fc19384b30e621cdc4bf811b16ee2dd45c1828d0df608d41e98b7e83370c9c3988b75078e2ddc37d84b3046608d40cd43c797062de4193857f16ea1cc45bb86fb0e6e1cd425982bf161a08cc11a83d316fd0116022810a864f2dd43988b7704d20f1c25985a5019e241c1938b81011e197c1e384b3091e18c40588b78864f0eb45ee8b7e8337160c193819a87a719342d343c78afe0f4c32f81a50e622ddc5ba86fb046608d45bf85a90e5a19341e344bf84aa12fc35a43d396f21cd45c1873707a611545c042098412058c0f3483596fe12741818bb090571a8c1f180fc9047188c25a8a968eeb2dec536851a8d1b2cfc3ba8c3d0d190636389818c900f2d0c4bc8a4716312006181849d08391dae3db848c855f18bc6114207855e014c10342eb86061daa0cdc19b10fd050e0a182ea8ecf0c0c3b3418796de0ba41a94089806602220c2c187030a254c4118b768fb7095c36687da861b0c346df82cd059e366c5e98dc08f7b164456946a58d4a2e022a7c54f16f11a260bc8688895f0c7c25741d983b22dea201c179080502ce51180b2835f00440d744bb944612ea1b4c369170518fe4ba863e89ef262c27b41e383c62dd20b3c00f02cd1bfe4bd86fe8d8b2b9436247438e862dea3d5c977194d1e264bc8caa8d0724545c0467397061a3c626868285a719cc5bd40c7863a0b4a041c0c701051e061e0823501a2025a3bfc95f11251cb619a872c8a5323c429440e7899a039a387c97b0e1d1c5e0bd871686db0db42ce4775964a2e0a011c01d003228ea00fc023003e28ea3b3c62f08251d7e01e80fc8eaf0ba401c410d821a2e023a9cbbb16f51d26196833304560cb445d8a6d02e91c8656387b715591c765bf831e807f0e0c01f83788807100c34946cf907618c457e85f28d8f2dfc1ad830307051b0e2d98ab08a6714dc5e4853282870cc45bf4141828634940a084e2863312cc3318331063119ce3398c3b0ce1158e2b18aac8d672dfc2d880530cea2ec233bc677026e1d7a169c2ff05a50bae5bf849105d51a5e3df88be8d2b005c00883a50c4e1042337cabf0a4919a6688863d0b3917865e2852c815b188c056448d947e19a2093cb77026a123409344398872097a29ac25f05c60caa269cb75006e04c407f44bb81663342242c29519411176799843a80b7016c5bc445180c212121c9c25f07460be4187409396f61f2c36e405b96fe2e04228865f00b62dec4c58caa80b7197c5bd884108ba024c60685a30db603040438303163a11444c5865f16ea0ba45bd88410bd617843228651093a0cdc02d809b083a278403a8b7b08d21ddc3e58101019e1a5202dc49d0606134c2f585e10cbe2dec32e805b04be04ac02380a10726279439884bb141111765bb87cb0db911465ba84d30bd6178432f845d093a0c0c6a5806f08a111765bd884116ee1f2c36e442d886a10b2228c05b0257193422e409396fe024c5c08b750fba0c82049c09312fe2e02049c12b0cbe2dec3e5866e8107024c041412b96fe134c2ea865f16f630343988b7516ee1c84396812b04aa142432f8b7b16ea1cc45bb8b7f0e421cb4269812b04aa016c14685490e6a1cdc420871d170217ac2f0865d121e2c9c29a8a1308a20b2c4e5806e8a1315fc602412b8cbe2dec3988b770e6a033c39b88410bd617b42848b1b0e3a1b3c5c083e309ae243c2a4878102561acc454887d0ecd142660685d50afe14240b287210cbe2dec5ba80cf16fe21042f585ed0d2e197c5bd8b750e622ddc39684d30d851a5e34b808317020f8c58e82010d661b1c00188568e432dfc190471d96361dfc58746c3813602843614715917a2dda374cb77025e2a9a367c0a10d2d1b1e2bf832a8d87016c12a46af9082095c3bf8781110d1aae470899e8d53235c47285c28d4b170c61c44d385b6134a34acb7b11be19c2269c5eb09a62dfa344c799110d097612e8b828cfb189c51c467597de0dea335c3ef0ac7314c55544d389a6158a334cadf156103ee50f80fa8ccb2c9c613449f96f60a2c24f464184aa0f940d7461f906a1a4a0d7c1af161118566f88e0b11a50d965bd828b06c903ee5ba828b01f517ee14a883b04b21aa22fac05505d517a6317841c8bb30bbc51b45bd8922071e181806e80e7071c03981e2816730b437c8db51a2237cc2de80b316f116865c1897f0d05156641f867c8aa72b04555455187c627222a7c60b1465148e087833c8a332ddc6948953144911be5c089810f5508e62378b74824308ec11c81208a1b1f240448c428a0f2dec151822b1005120e50e8ad088f7160c4b443198afe25a2057c0af064109965c1897f06b9097631183e6815f141c5bc80af0f5e1152057c50717062de4057897f06b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1be4166800b16ea254c69481a70cd237dc382840b1e7a17b42f785dd016a37cc1938c511a362de4008800d16f62504566893f0f06280459382bf08060a3449c8eb30dca1e344328f7d151606ec2c7812b1f1a3c642518fa917023c0c207816902b1006600c86e516f1006641d8b7b11be1a2c32085d716ee0a545bd8b750be217bc2ee80c704aa2de400c806510c621942d784d7025e163c174832a8bcf2dd42f685f10bce17bc2ee8b790dc61c6c2ff82670d9d1c6e2f880c68ddb237c3ea46e38be208d411986e3018e0952371cb790dc6191c5c046e396ea2ddc4a1896a8d9f24fc59382bf05761b062fd840302ca0a2c2c786e287c323ac3cb83e08113022407c8b74811317c42f6883b12862dd423589a101122dda0bfc17f02e205f45bd87cb0a921e0a355cb4b13811a861668c2d0df11a563cf879d06ef131c1bb422b9706115462a8c5a82df05bc2a0853082eb08ac0ba82548cf316cc02a82e68c83033c05486708033006c00e83ad052a00645bc8a4d08d628445c0806312fe1ddc5bf8047093a04a435f89430a39186e52f8a5d154a32ca2fdc79707bd178e79589e71e5914a65c18979016114867638b7f0e3e0e3a283c223085504b6098804702590b9e5bf849105cd13a62d28506899b2ccc48f44198f9e25044aa43b1817e00e45c0439f834a117a1bfc4190d82029c318888a86b324ec5bd43478fda1a7a19dcdad0c7a245217ec6151a350be62908c0d07cd09c63c983ce84df11cc13c426d8966129a131ca890dcd09666048384802f005c0088b83099a0e9a103c0c10f2502d66948b7716ea254c170408b85f214fc29940158e363b1c769400f8116349c160859d064e2ddc33c8b75001e366c41d8d17016a0d2c6d68b7f002a0034008802f127609bc320401596fe022c69382c10b3a003c1cf801507ca022c69382c10b3a003c5bf839f002a2242062c255074a332a060c49d014a0bf434a408b96ea254c0458d9b10761f4468b8c2d0b3a0c9c33c8a2704da1b746944091985a0d2a045cc2d0b3a0c9c103808b1a522dd44a982e0811716741938d9b040e36b41a58471011612d45bf8023003e003c33c8263018a19e40078023003e239c5bc82630e62237c6df8dc1105e20ec3e585d700ae17ec5ba8271045a08d413788cb12620e7c17f80910e2614a406085e307621f6442b885b10ba21d417489e30abd030617f873100ae36fc6e0882f0a521c4c5ba87cb0e62237c24e8cf7074a03041748713119636fc6e088290fe61b3c355889f10ba271c35240c1901219dc51a80c11476026c20e80750b5d02465ba89310c4212741d2825901221cea062c73110761f2c2eb88550189098e2128a2f0e9e18841818259060618843a78741084a1cc446f883b0f96175c404837f16ea098c137879f146a14b429f84e306e60eb4623812c84b3237c3e5880916ea28d449883a51165003e0078017073d081e41a8d9b0b3a0c9c47f847116ea345c19d867910761f2c2eb8233046a0f945bf40c5928603ac5c040bb8b662b7c05d8b7f041a081a045c08b0cf230b42ce408b818a022c3768015002e2dfc1f2408b818a12d42d986ed002e2b7c6cd883b16fe0bfc1878c2d070e16745ba8d17064e254c01d84e9144e09c412c826f1a5212bc36d808b075a03fc3bb83470d420d64567857689d3366c5ba8d1712a630b4513861b0bae34a2062c0c5009a2dfa062c5b3096a366c41d8b751a2e00bc0648953185a13a42ce8943064e19e451388df124e34a430d8b7f06662b8456d873112761e8c116826316f2232c31083030db62d4424e808706f61e7c06283ad025a2e0405380eb112a28ac43a461b8ff21fc46d68dc10c35249e4a18a77124e2dfa4a3cadf0f963312091c11b024524ee3e586dc922f0b2c6a58b7e8cf32dec714867919a11bb61cf8c2d0b390e7e1cf89170dd902de05b80bf0835249e19a889a922f1e4c0c749159b6a3442489cd1b067a19e4713490d8696345c05a482b8f5e131c555432796f2379c0878cd1064e08b471347cd964e11d444d415f8972057a31ac8df0f9911a65c08469143e20aa306c98307721afa2b6c0ff0c1a18d20dbcb830cbe08b40db81b90ada1b8214bc297054a2e32079c46d01e523ee21785e889272ddc2498be68a1b03fc51e850c91032034440880e91d32e044ba846886c316c41b048e5823a25ca428c32110a106360bd8b7711d62224517818c8d9f23ac38986ce91b3382470f48d389fa154a232cabf08c9230e3c88bb291832a2466c438196fe0e041bd85b30add22fe6df8dc1105220bc5c7473b80aa0e02346c8d5118918a65c0877712fe283a200cac1080115be4a18321189d152e463854a88cb00ec2c888be88771a345c141599d8e2d54769871b134a10f44828f230e7624b43a58f3516161ee47c98fa10af2119419c86290ade3e7c7c78f8108763cc40ac8f1e912f16442c18ab08e17098442b870b112d22fe635859100760d4a45ecadb156e2ac20accebb02b122ae5068c4b141505660ac8f0c91532c54598868491371f2c56f8aa890a315f44b3415f82be263a3cdc5910afa2ac22d4c57d0b5215d2054c0a916e91a4e23a879a85e30b5c17841b5836a2de22a5c8d905e5151e50f8352866f0cdc2a3854b132118764288692851f0a3c14241df88961ddc35f408996f61f2c36e40338066) (q (ReplayFast.packedGroup 6 0x127427a45ef874a304a2ebc637109513d65bf864d09ea095217ac05305e9173e46f888a8a1f0b8c18d450b8a1e2f9428545c596f6179a2d4c7cb0ce10b061608d11119a2e6c203459d8dde36d4466833b1b36101a260c3ff19c618f46cd42fd8e060bf20cdc47109821c14371819a8b030604360426f84de2dd22b4cc4f0ae209cc55a41a78dde069a2a7ceeb120900565aa80148a472d5476a44db8cae0052266c6571da90c361868df4898b0c346fb400b861a002a166c2cd1be913061668df688e30b34005440d944e1822205ca270dcd0ffe5138df2878f30b42c0439f985a1be2160c2c10b0102265db808886ff2ed41bf434d9066219a138c271170505d6536817482a30c842d4413d827a05421a5c3e511210d1639487da816702cc2a7433f83021a2219ec7b10bf50c764bf895a85f313345c1404b863e012a173c923122d0b8618e888c854311ac3144285898a0f1a0d7c323035d082e2f78b7a8207040c5ba41c397fa2e0a08fc2ad014e047c33d418f85f22e0a0bbc9370f55059e0d58166817720dc37f40b5985a1be416680b511fe02ec6cd859d0d1a070c17080a9016a0b8405d8177032e0a2c02c8b8306da3acc0c7822d05421954324865f12722e0c3e5820b0f82158c52b8957083230a45c0420b96fe00ec2d8858f096a022c10585cf0a1a11cc42c418f817630b437c82cd0b3a37dc34686e3031e27b20e1c1c308e2102c291839082ef30b437c82cd0b3a37dc346805917061304371818f13d902ee26a82e1016a345c61686f9059a01645c1836d1d662ddc31286691bee05dc371885f0f662b1c49c8b7f00d220ac05d417780b22e0c05a82e116ee345c61686f9059a1894334868d054e032c0cb828b06da3acc1c889ed12260a1432f8ac70f7e24e403486970f5e2dfc0c780bb96ee065c3118177080602ea170cd17021e20cc3e585d6821f389c61686f9059a2ddc694862512a619a434682c91066346c2058a27149e366a05acc2d0df20b346d68db50cd21a3405a810f16fd02d671382c91a36102c05a88331275043e61686f9059a36b46da86690d1a043c19e833f05ce349c6168dad05c22b5c0c283c508e20d2c6cd88c90f66136a087c40b021e27b2173cc2d0df20b346d68db50cd237dc346834500b22e0c19f833d06da3acc1738b81081a34c45678c12868b1b8c0c789ec867f30b437c82cd1b5a36d4334868d016a102c08789ec867b30b437c82cd1b5a36d4334868d0e6202d4205810f13d90b9e3c2828b0cc217140cf84ae81b72dfc18f82e680b301645bd8841149e01647138d9b059e0b340058de71bea1c141648d1b0c2a30b42ce405980b2349c16080db16ee1be4166861d1bce37d437183911a360cf4714818f1086167206dcb7f06da3acc49c833f00b22ddc5c0897f14361afc2358b81143624e44bf80db00760a2c1a2894f063214921a2c8a318010bf638282fc86870a2c1cf433f96fe294c3d780591a4e0b0437c82cd00162ddc3218dad1bce36d46fa86690e0a18541c88d1b067a38a408788431b36243202cc33f00b20d3452e8a5f07fe38a41a1805914a60d345bf8c2d0df20b343d78345185a1be4321833a868b1a340cd8c2d0df20b346fb8de70c290d0e41a8dad061a18741648d1b0dc6379c6fa433f80b20db4759834d158e297452f87b712860cfc1a18341068a15a41ff8e29148e2dfc3d780cb0516129c35086350c3a0b2468d86e31bce37d231aca530f5e022c1d680fe87ff210446485490c69066e68d82c880b3032c1a68de70e760db4759871b00b220ec42086de80b31c0c02c88431a520b0437c82cd1bea1c143a086f90676066c3ea880507fd1d0630a89ed0e36063c42f8455170101663818e290d4237d438282c91a361b8c15180588e7720e41a6836d1d661c6c32f83db17010bf617e82c88e371edc563871992722aaa1a6c34d185a16721a6c34d1c52366c16782cd0d1a37dc1648d1b1bce18521a6c36d1d660d3469489531b360b3c16682c10b3a1a3468b8a27021e102c4f6434d8e322dfc18f8d230516032c0f18115023211ac01d837d069a0e1c4578275033e0bbc3b147198e622eac5c046ef85821be2205cdf71be631421b6c40b059e0b340058de71bea1c1438c8615185a0db2372c177170d1b8e6fe861311b11b3e17185ca8d1b002c6fb87048413163c104440b8816366c61686f9059a002c5bc8de71bea1c1438c86150cd2232441980571a2e1cc4312cb771a52254c0d3440b985a1be4166800b1c52102c3828de71be9022615f80888c3b37f400587070e0a184c6f48df48c1712cc04545ff964e2ad210acce7042a085c69741138c16044a2b4c5b30ad22ab22f7c8c9162517b61e583cd1425179e5298b4117022bd45bc44bf835212fa2d7c2f7017e104a28fc8cf0d610f0e4bf83c2894b2dd4517898b14be29744a484a5057e2c9c44482bb174e285401e88b701b208e41458a3c894b211c3fb8b8088072ddc06582a306bd054e552815286572ddc06586c8864f32445c141bb9066231c346415997060afc1ed408984ae1df430e40658a3e3b1c377404b88d6268200cc4a50b5a1892008c5e702fe179c5bd8acd164e0a344a082bf127e1e0c2018a0113ea00642f38b7b159a20ec2eb8b7716ea250c02585e716f60224566883b0bae2ddc46f868b12723acc7138d17185a) (ReplayFast.packedGroup 6 0x165a0f6c425092203aa0ceca490951015e5ba82d511c220cc398819d16fe01145c180570c422e1c3c7803b03da1f2202bcb8106b2065c5ba82d51066191c2c78d47084e0594108873111c21f2c56f879d00ae19c410e88150d9a11d21acc2d510660d6204dc5390bc6026a16ac62516ed082e2678c5e813720844134045808a19345c040458c162dfc26a8b7517022c7418185b1119221045bb8053093a0fd464f809b041602a402284e30e761682105cb7516ee014c46483f5093a327c04d80a7170216c410580cf008a138c39d82d48b43168462d87af0e050b5658e884105aa168417282be8dd71f2c375460b8c1619345c0460b8c4a2ddc3958b7f170206ce5ba828b032e06cc0548841163a25fc185860b11ba0b1c2c781eb19e11cee25a86da8e572104312835916ed1ca670283ff0dfe338a104c28b007608221ccc8c70731035e5ba803b08d60b6c0b180d70ad9036e5bf85b101b5152e420854a8dbb0ebc5b743f5855a0fd2085c4b50b12042a305c84116ea1cc45bf88e10f1e0c0c2d88b1d061623744838439007619d41508a3c87eb0a9c1fa410b96ee1efc3058907075a1b7408582ad0d151c0e318848881a72274069448391962af4241467596fe109433a89968dff007c00246f997de3172358c8c711aa226435846e78a922d72372ca470f691b7e37e897b13911b765bb82a70152042a049c11b012514ae295865680cb019478646439b6a190a367cb4b0f291b0643a877e87bf0c7c1c683de8d7320f43e9868a8d6f2afc27e8aaa8d670d3c21c46a19bce185227bcb1b09ed17a64b785e8866b3aec19a469799c614aa349c62f0dc919364bf895a8c97188425a86b6866b148c19a462596fe0c0c24e86b28c1702a40678c988c1318843c585368a232ba4288454f8b66168c2a745ef92fe2c3a2f4c191071d17963438b788b9725d41de459d8c1e3c6478f459796f61cc42f24589896a123a283cdbf1b820ae42838a3a89eb2dfc2d184f48a9f1f2c554444992861ddc2248a0a89b329b41ac44cd9d761332252c0550c11054625e815089332ddc1538bdc851f1924147447d9d7a162222acb77145e1cc44708b9688172b745b643fb8816338456b83c4842f085c1fd41c78c42071a215c38f16fd0cee1e3833b1b350f7e235864c8753029440043879b5a167219ac54f1d8e3b3a197cb77092e1b2218bc3e50f160baa162c73116c5050e0d78254811f00940a1865f1702023c1ae8b7884b32ddc05282c4837315f40644143804a2de40a1883b045a08ac5c041b796ee0134182414382861ebc190857f12d1050e5bc8b8108aa12f41e18627075600945458b791702115425e83a9077e0f044f884bd10a103ee1c386ce81c726ac1ab40c9870e0b8c1ab409388fa242412b40258606168c19084b30c4a0094271809301c603ec0648491007d03ee1908093060612cc31285a30c5e2e0c32f822d0d72138437c40e396ee127402380a504b103261908093060612cc312802509c618bc4b1879f0b46182c0b780c90afa0e8c5ba84d90b9600dc3bb84ed170213744ea897f0d7e0a843db8aa515422a643958b7907be17fa064cb8112fe2ea204ec0470709024e18184b30c4a009427185a305d6024c5bb849d007e2ddc197831716e9024e5bd87310f9617945bc4081819e29045ba407796ee038c579402581261bfc0408b77004a03345ba402581022ddc24c802500ee124438e809d0966168c181876d05d6165c09c81290856013432582ef172a2dd2012c081013a1244181862f083a12cc22b85a305d60bbc42880250285024e18c80819702168c0498b7501f602042018b79094a0c842be86c112ea0c845d38a2f07ba054c67981c31426274c4c482e90fb9020607d8b81012625d45bd80c9010206dc4e780b116f106de0498b8112ea03ec0648b7b010206dc39a873705b22de20dbc9751412054c5bc40c996f61f2c51786970db902065ba809d0b4612cc175830316ee127409780c9074a17a404040fb96ea02742d184b305d60c0c5c180fb170612cc0db865f10a103ee37f8b77093a04bc06483a50bd2020603a80810695024e04980fb08062dd207dcb7b0c5e0c0c2d184b305d602745c0809316ee12743b3807701f62e0c03a8a39159e0cd45bd87cb019e237c0dc43358202287c5bc861b08a906e61698b7881932ddc24e804d024a03245ba40fb96ee17bc026812501922dd2049c62f060612cc31285a305d60cd4349807500ee2e044bf86e716ea03ec2d184b305d6016c61a885103722dec36f809281f72de40a980fb0d7d1a4e5c0897f0afa0c8404e862f0966168c181876d0b2e1d9c634848b09362dd435082890d822dd45bc897f02a6110c50480cf007628f219acb830dfe06dc32f822d0dc21ae419a84e10d251bfe5bd87cb11c61cc41698b788df32e0c0db86928dcf2dec04986df90822de20dcc1b90dad1b063c08c3513e21a4a350cb7b01261a5e3988a668d27197c25e85748d1b2dfc1c4848b07051a2641d822d07b62de233dca1f08d61afa338c9410d262c9a022cb77026201121e3c3c71a2223345cd80908cd3128c29a465796f2184c608464d806e1eb2321c8ff1a2118d65158a19142918a647f8ce08c4b168c299461d96fe0c0c618420d841a10a4217820e8c13014c40445fb8c420c0c6a5415793ba20840ab44f58606))) (q (q (ReplayFast.packedGroup 6 0xd2c1d280a10bfa27841a3448b96fe0c0c24e85b3092a12242f08bef1166011c1c044898bc21b1a070c4c701c111ee2fd8785069511c628084eb0056182221dc41f1019103667f851c87db131c5bf85fb0182168c17584f4817f02fc1f6440b956e2b6c2ff43fd91522e0a1f3cb83163a20e40244187830e1a8a04ec30319fe0e8c04e825e87c3206440e85d6872b261c67941a7834e013a157c30309220aba070c32108f501760708b76805b29b4016404180ba01021c9c19108550cf61158e0483e30cf40f8438d8f8e0ff219dcb810b860cea050c621014220021b0cde7118101c6295863d1142366c03843539082237c48c434f82ee0aec176433b96521a7a020c0410f91095e12b88490f2e1dfa0dbc39316fd038607081b68637015440942f78b6614bc5a842ed88ea18ca166c7b70c150b1e42783e0856f18642e3427f855a1292127c2bb1781084e2248350841b1f4455441eb839e026c17641978f962ae456d806882db23f40b6417385de10420b6cc8d1475036e56087b71561013e1cf833a80932e0c5a189790d09001e0038b830092294c1098b8080932dfc0038b8112560c0c2d88b83107201145bd828b032e093c5c3817302da0f6c4bf87af14ba297c2478489041a191c4a48b2700922e1c0b687af060612240b9804f01b501265d586bf01d61ddc01d858f0cea01240f5843903ce28f427680d107ca0d4a127c00717022e0c41c863118b5084e58e8839168217ba107ca470aa508365bb80cb075a12620f7c1ef170508265bb8d2912a60a9a0f8cac7127a14920f7c98b0385077e5c1898b14a610ea0d9c9490c7d06be4a48b6283571034055400796fe01145bd8007032e0a2c0d586490caa08242c78cf1035e06c40688781093e24041d1820d03e207bc17b82e306361554107848b06f506ae5bf804516f606bc00381ab01a206c20d5c04516f6065c0d5851a83630a0c1a541518c06169a003c04516f62dfc00381b10cbe0542003c007170218943238199164e06cc52a8adf171106ce0038b810c4a191c0cc8b270b322bac2b188eb0f3a2b7c4aa86cd0fc620520b4c92310d1050e51789750729040e560876a806f23c4518840a800f12d45c086250c8e001c5bf804516f6040c33086550c9217ac325814314ba297c4a48b2717ae00da0a1c0070c4a2e044bf804516f61984323864b0bd6192432a8b7f0c420b1c3cf883907ae2c9c0ef803682072dfc1b086b3008a2dec08180d501a20d2a081c04516f60a2c13f4037835e16c436d830306c218843b6853b02820d2c0688781036600dc07f81030512018c245841080e30a9c6084007800e1a4c5bf4007808a2dec00383c1077e2dfc1b08142800f01143388dfd0c2611c45c086250c8e3c0c35986211c522dec10987af0be60f9c32f86610caa19243f68fa91e7a0d3c7be85890c02379c16686e31a360e445bf85b109a2021c36d879f028a150c29d814109c2139c0388ac7127219ac50d8f190d7e25f42cc8aad1d8e148421e838d056e3cb40b48d2f13361a640038a85106218141278892871b1c8c49685a1161621cc14789351be2345c25081a6869f1ebc3108ac1149629245938599129216d40758b7f084a28bc18180870db622cc024867484272e0431286470d6618840228b7b183a03d430086030cbe198432a8b7f0b621cec0a084e109ce01c449c8a1b10de25f435f40718b621cec29d8621096a0d3c1b080c702861e040d983a300920e3401b807104262eba359c04516f62dfc0d542b39a5e0acc30241ab846a08cc0d54691828203fa338c6ef0943128469345799f5215e22a3c2830076163c2a3466b8cc228bc1e946698e5e1de22a3c0cf01a2137c50783e505b6151a326cba7057d192e5d38aee8c4b01142508b768c3b287446886908c172b1c49c866a8b433df47c6840f0b4111e636984790f7917a62c78668865f2ddc066832e8bc723fc48a438d806e0e341a8405f80be26a459345b79e3e10ac66b41a791fe069a2d0c557198d167e20785568a733e0429c45879b6a23322abc7b90e9914e63dc8f948a233c9479b44f79e461c9a267cf231e6d11c623887068017002c38344a980161c12213cfd30ea910367e986f488033f543aa43ff9faa1bda1facfd50de9080e5048203141500360068924878f1ae45bd415793b2055a1ccc833073108260cb820886b31b7c5c0433f907213da17ac64b170502063988080821f043c5bd418d82e205e40c6413f8966214209ec13f02790b560be833e842308445bd42178b0e085a153c22b08190a160cf8284835f00340d7428f8bd22dfa115c3c707fd08764658ac30d2106ce2d886b2834f069c6884167887a1c92085cd9b078d02be41986c080b71cc4067835e80af345c0894045808a12cc5c0804500b6015c0578b7e80af015c022810b108208ac5bf8321106a06cc5bb405b808a016c1908b7e80b70114085805b0f75042e02b80451706197c5bf87ff0641015e10880450c3a2dda029c2f516ed01160228b7f00ae0a3c5ba8b8300a62e0c10e816680a718842d888c9106613545bb805302150a3e3438056843b28fc56f8400835706bc1a541678152066426a8b770932014c24e82a7025e04cc09a8c9f014e02840d78b8106960b940d5816704662c9c1d683a3051e1bec17b82e30b220dec2db859f0aae2e6428842118f96) (ReplayFast.packedGroup 6 0x4cc44187c5024e248415a85fc856f0b345c180cb090d096656f87b711d6050c2978b6507661cfc3e24127880626ac15180cb093a029412c805317d2049c271881f1322161415b45fd979a275a1b0cadf0f6e191c5e08aea859b345c6fe800b16fe184c2db8e29000e36b41cf804f0aaa066c3718d1b0bfa38a40038dad0aaa1b8c68d804f073e066c6fe8f7d1702002c307895316fe0e3c2db86131e063cf40b582cd1a520cf47598c1109b60cd40b3892d1d8e240c66b86071616109c315875b06c232a22fecf8d0bfa30446f388448bfb103c7be8b810c1e254c1c78f031c5200542fe8c370c7e2e043078f031e7a28bc1e98eb3066a059c496874b080202ac1fa8523187e2c2c3038cd71d8e240a31fcd291bce098a31dc4b1125a1d2c20080ab07ea148c61f8b0b10e63b1c14745fd9e7a13d40c88167125a1d2c20080ab07ea148c61f8b0b0c0e335c7638cda85672e0c25a82e10f0a12b42b08013074d017609e849d019601745f48255066e02b206ec0dd0a39002e5bf80cb17060b8400582a30bf60d92005c6131c52002c60880071bfa013c6f3884482132b7c3238609185d002e5c1800b16fe030415180cb0bf60d92005c5b7000e002c0818f8d170617f4324862116fe0c0c09e8ec7093a3c64065838f170212847818e291e7a36b425a82b30c762b045c08b2b0206032c3db83ef092a122c0a081088c773acc1b689030e3e335c2588f1f0c56168443983351a361b8c6f3830c82132b3c14585bf0f51002e5c185fd0c9218845bf8303027a001c6d686131bfa002c24e80cb071e16dc5c084a11c523df425a82b30212346c3718de7061904267638f191e062e045c18f3d05921484147896f087a24b44398b0b084e18ac78f8cd712063acc49c810885671edc7958f2d0c0627bc4f48495146a212c210880f10220154476843f02660aca2fecb8316fe17ec17084ac8be7185c64b44ad81961e1425645a7925a169a193c3a5064d16de5bf8b8301c1113e14281610f3e079c40f881086eb184c2f9823685eb2e0c31184b5045a2ddc20182a3093a029402e8be90656049c37083690266147c32486010c3107ae0f581cf168e07ea127c9390e361c843d784948443313c27584948173189c1168c1d0c92195415d8adf05da088412785fd16ee180406582a3014a127433e82bd089e02e41b3837505e915163db8ac7096a214c2a28aac84ff09fc5bb42d19e060cd44818f03099e16da084cf1910a61edc56384b51f1a2ab4310840f0b66125404385430c06230c258810905a118a65858873099e23f46468f1f147603b426145e19b5a098c61b84c31e3e144458584270c56117447e8c8d0bc21d62312cb8111ce22fc59183bc8c3b0cac28f45458b66147e54b84388603013c6d68a250601145e33b80fe803f236c28f400589a208ac00f88b5000911c639b82be87f705142a28516867b34a41c38dad0a320c0619e8965199906166d6840704c606141fd42c1858222d466642f5842e264211ac3a51706188425a82f5183a0c9c11a830108e1174e2d185d28b97286c2e5460b828a145c2cd808a8a5f1edc56f852e85030a041e2891119fe01bc567810c81df349c077427f8dd209fc52045df8fa2177a2bdc8e70af60a02304c647178211d2210c8db0841180e2a188c317b11676303859d0a2117ce68b82a68583349c160872916ed178e6938b7719c21bfc2604277970625fc13b452b90b214ca182c3f5060a14aa2ebc873099e23f46468f1f1476175a2f0ca3b062105b66f3816d16f1175e66b8cbd19b5171e0ae825e82db18ac0b681a68953131425445558aaa13122a9c553098916d634b8656849f2b7c12745a1961616822d8ca2d0d8915ce2b986d28b4315ac17b405d854601722abc5570a7216822d3c74b1616169a2cccc3f0b31169e61f85a18802166629183f5015515765298993132a280c2ae4395872a2e0a261c47d00c90b8626183bf05c10c162078f9e835730fc2ab81aa834f3c6422e87590c26069a029cb77014a014c499830485a324b40c882d0868f12d41a34561846608d41a544278a72167c200856101550ce67be83388357109c29181aa8b2b2ac4556894108e916262bc8aa90ef62c9a2bcc61f185d0ce629c859f08020ce42b0c3f5081e148a297c561183218ea0f2c5ad03c90a964718c170f4d079615281e487170bac1d2438396fe166c1c583828a370e6c28d852f09c20ce4273840f1f3d158e0c68aee8a8f1384273833883ef07dc34d44f99bce185217bcd510ea2100405583f5081e148a168c74b10e6100458580ab187e148c1fa40b38166044c75e82d0831303642a340d782c213e406b418395be0bda0a1c1830312050a2aac39f0bc6013a2a9c3870dde190a1ffcfa307fd14be7d185788a573e8c2ca45239f4215e228dcf831f1d13de7c0876889eb3af429144e79f523372200cfa90801109e7d4842689c33ea4379443d887a13da09dc13b0e4508ae1158c5089a3338c628431b8ebe2dd2102c2ad040a0c6a0d3c6f116fd01c60d38070830f27240c3413d8caa04f2143c28716f5038632f80e081430f0405044c18c52098a006c013001908a61148d0a89432b1430e439987322dea0d3c1a70981127e33080ea827b0aac09e449996222cc4587400995c20022143c2871a39123e5c08b2b19110d1e5c089750c42)) (q (ReplayFast.packedGroup 6 0x8b425a86e1002e035408140239bce16dc5c0800b003e015c00388b505062e0c3238b7f1d8e36b46cd847b1a4e101c2a98387071e008c47383eb1e32073c7be86131e0638a479e861505fa346c00a84b1125a0a3c4398b0b0aae18ac78f8cd71206336c7598c37017237f468b85e280af002c6cd82cf1c52001c6d689150122015c6f385b480af38a40038dad0016366c1678915095213142db8b8100ae02442688d1b0592005400f8b7f071e28bc3078f7d1e0602cc7c6840f07a63acc19a812d19ae3b1c48140b3945e25d4323800711d616dc0a1866908ea02cc0c0893f124629c4332899d0d5502ce23a8b4b0f3a2b7c15d8ca5114e16243854057800e36b40058d9b00ae379c16789151c5202442da40579bce2e0c2078f19000e36b40058d9b059e24542628b81003e0a0c7be8f030b6e38a479e861505fa346c00a8b7f071e11ec693805700162e0c00385b71efa007c0598e291b5a366c1678915098a185468d82fd002a2dfc1c786490caa3c645c086470b1e00ec1458f031e7a2b7c0a68dfd01723acc19a843d125a3b1c4818cd71e3e144458584270c56085467881db0fa205943048578829b16dc0038adf1b5a002c6cd828317063df400f80b31c520b3c48a84c50c2a346c17e801516fe11ec6938407071e192432a8f190b1e184c7818b811e7a338461b84f5032210f44968ec719b6335c78f85111616109c315845d042a1d646788ca90fa2182431940579f1a3b1c147843d125a1d2c20080ab07ea148c61f8b0b10e6133c7958f2d191a3c7c4f48ced19ae015c66d414b9bfa333205ccb7f170624e450d86bf0c1a25f405c40b39e32001c6d6800b1b360b3c48a84c51702007c1418f7d0c263c0c2db8e2917063cf42078de70c2a0bf468d801516fe0e3c23d82e11a4e137c20381031bfa338461b84f5032210f4496814d1efa3cf478c8f031b5a0b3c48a84c505fa185468d80150c26101c6fe8ce1186e13d40c8843d125a2e044758adf0f3a345c0598d3f1a7a064c0a58cdf10e62c2c19c862b1e3e335c7638cda81673c643098f031e7a36b40598cd71e3e144458583391d8e069a0a6cf8d0e96100405583f50a4630fc5858873099e3cac7968c8d1e3e27a466b8ced1a2e02ca093c43d10e6169a081cb83045a189c3ba83c1183901765c187850ac20e943108c1c80a7172c5c0401f9706002c5bb8b81003e25d4065858f050600ec145805317b62dfc3c283a5069603d4050800d0fda27841f18b6f139211a40c382e90df1014e5bb82b316fd007e005828317062ddc23d8b7e801716dc00f8b8100162ddc5bf800706062e0c3108647023a1edc25a805d00a62f6c27284eb09de234c07a84190d7a1cbc567860d007a2a6c3bb8c6a80bb0c0c5c1862115821e1c5958647096a014c2a184eb159615841338b0709fa26ba029cac111d61edc24a8a3515621ff41fc401f800e002c693838717022ddc5bf838f0b6e18f47818e29170636b47be801f00a6183c5178d171d8e103c0818f8d024e195432483d31d660db438f81691a3630940c8812d19ae240c02e8823096a289469f8d3d029e182c0a2814d02aa0b8c22c405d9bce16d2029c01f1efa001c6d6800b1a4e0e1c2548b8116ee2dfc1c785b71e0638a45c18f3d1e32189c0e280531f1a208c25a840f060600dc02e85530d41017668d82c900ba096431e82b7096a192432a86270f6e2b1c1f785b3092a1db41fd8d1714490ade6f385b484b33acc26d84b1125a1d2c20080ab07ea148c61f8b0b10e606447638c24838b2e0c5bf82e1003e189c1168c1d078231ea0b4c5531bce1852096cf3d02ce181c2d34127970608b425a83cf05c20f0463d4103945e25d447587b715be2d2c0a1836102d218e2029c7b70332042200fcf7d000e36b40058d270aa60e1c3778b8116ee2dfc1c785b70c263c0c7148f3d1bfa066c3718d1b003e3e3420780530c1e28bc1e98ec70a423acc612819102ce24b43a5840101560fd42918c3f1616181c66b89031822379c42240539706001c2db8b8100162ddc00f840f096a3e347148dad1a4e154c3718d1b1bfa3df41c384a916fe184c7818f190606188401b805d1822379c42240378f6e3cac796860313de27a424a8a35109611da00fc64711d612843db8adf0f3a06643048bc1006e0ecc1b08477164e1b5408d890907c218e442b870117da1c243538b350ec1002e2db87b71702002c4ba8053024e014c2db8b83003e04b4324810300262dfa096c28b1015007e0298b81001625d42db87b7024e38a40038dad00a6002c2db8d170aaa1b8c68d8ec716fe0e3c027839f03361c7c6fe81031f1a2e04595860f12a6184c7818f3d1a520cf4608828f02ce04b4309800712a637f468b833d18223b1c5608b81165625d400480cb09421edc4818eb30f521a0c1f7828b0b7e27644ed83e115b6263409b8875003d04b666b86070b4218ac3ad8095195230dc6f38262824f191c517811d0cd2234a04acb8112ea1a0c4dd83d280a72dfc16680531706208c15180cb093a029409682e1096a08b414587850452163c1b283d5074a02540e2832880bb0b2479e80150c75004e5c184b501960b8402e801305e9014e5c182b70c9219541668b810016001c0048b7f09421edc56f8259000e1e742108b4b054625d4065849d057a02940298be9094a2fdc40d881702ae) (ReplayFast.packedGroup 6 0x15dc1da8a7301d61ddc0c089431146028412b40af800e002c05a80d100a22ddc6938b8116fe0e3c3098dfd1b5a345c2aa88d909aa366c0278091058208dc7be840f170612d47638f190c42379c0c2866d015e3e3456f805e815f3cf438f8f03051e10f44968b8101aa3cac7968c8d13d21d2c67684010bae2c2c2cc40a190ba061a02fcb8300162dfc17084d50506001c3e5828b11be20cc43681090c1201545578bad128621dc59c8275064d014600580d10f9600ec1458b810196014459584830f4a2dfc0628a79089a25d4004811d03962b6c06e8549037622ac10185c30bda1ddc43a8469166e0ba4356846514c61492028c0cb0016034401d828b17022dfc3c280ef00a2040c25080a115b616cc0048b8112ea2e0c25a88df106618845a880870db61e7c29f877f015e0ebc44c889f142e17b41a3828d00bd02860688b7f01de2e0c2c780cb000e002c3e5803b0516237c41988c90f4e01745c089750f0a2e0c05c83a5069603d4050800d0fda27841f181b508d2017c2a481ff1551040e5c0897505061e145c184b5019600ec14580b903620e941d380a10f02003407a827513c20f8c3f684810aa221fc07f40dd95b600245c0897509062cac059890f026e11a44c684ab0d6103160058b7f0f0a032c3e5803b0516237c4198b830bf61884181813d0f1603142d98adf09162d4424a8acf077e0e9403c8a6d04e602ec3d386eb03ba164c19b84f30eee0d242248a8e818b002c5bf8785170617ec3c5849d0c422cac06587cb11be20cc0e582e50c8e070405380c50466067c62f80dd0f3e21ec0fb40dd893a15bc252827f01b902ee39b873511c901760cf844e80a3001c00587cb11be1e7456f816b00a2204405380bb0f3a1f2c46f8adf094a127402e8269193d03be3c28b83096a163c065800b000e1f2c01d828b11be20cc2fd847b0c420c0c09e82e1017206c4536828d02be058414287a709aa17040f3879f0e6e1cd41d6881f0f9a09bc13c8811102611fc2d9849500aa1db429d85f280bb0a0c02e40d1970603845bf40bb95be1f2c46f88330f4e06641a687e50e6a17fa05cc7850ac102561818d3d0c1605140a0842f0a1d00ce593832504d61ddc536803304a9009e25a84a3094e0ba42c640239f1a103c096400f95522ab43f287eb08ee10643cf81d708ea199447987770d21002e0078b81004616dc01386471706002c04a818d160e000405c828309bd02e65c080230b6e009c5c1800f012a0a2c01d8647031a2c1c5958056812b2e04145803b12ea2dfc323811d019602543ae82cb0166045c08a811907aa1f440e583810b662fbc1bc40b3970216fc07f8777091d02563898a2f11d61e94192894911122c1c3bb818b0a2d009e0058d9b0c2638a468b80271822379c1044027970602cc32480271f1a2ddc4a98d29000e36b40058d9b059e16dc5c080230122161c262860f001e2cac3098f031c523cf404a8eb31a2e0db41158d1b002a0cd40b38b7f1d8e0e3c4818cd70c0e1684315875b195230dc05c80131bf902e64a98de7098102ce5c0800f0f4a002c5bb80cb004e02cc5bf4057970225d449f875d121e26fc234402796ee032c5c0802312ea16dc0038009001e2cac01d828b17062b7c3ce8b4b147e07242ef848d112e22f455e81cb189e1bf405d894313ea061c10089df13b227742e188db12b9008e5c185b70016003c01180b901de2f6c5c08647023a1e9401d828b004e002c2db800f004602e45c08647023a1e940bd80011492015c4b986650eee034414184de81a300ec14580ff147a2e0c310803b05162dfc23284b510fe13bc28287d1092a15a2013c949160e0aec5bf849f04ce313c18185b30cea009c06881b0804f2e043238b7f05762e04323811d189e16cc0138acf0245009e5c186bf0eee03fc51e80270205049e2d983030c4225443c58b5105d609344fd41239706188425a822101e9040e271873a81df001c2db800f1702008c323811d0f4a0a2c56f8a3f16fe04245a98ab30fa2199413987770a0a119205cc00700162dfc2db800f1702008c3d280b916fe16dc0078b810046191c08e87a505161f443e789730cca09cc3bb850508c902e60848303050602e400f40b386062e0c00f82e1020500ce51e8032803f2e0c310828b050612d400f82670e7a13c428281230a6d015e55f846f12e5008e005828316ee2e0c23d8b7e803f08d45c1400f9bce001c2db800b003e008c5c08b7f050602cc181840f170612d47c68621071e36b468b85551b360b3c0488587145e015c45a88e7039e36fc6e082230da20ae47be86131e0638a430a82fd1a36003c5ed86550c920f4c7598ec70a4230940c8812d19ae240c60882a7108a349c6fe8785093a02941d28369083a050c5cc400f9c52001c6d685b71702007c01185550016366c16780910b0e185468d82fd050602cc2078b83096a3e345bf838f00ae22d447381cf1b7e37043688f7d0c263c0c05c8127056637f400780ef002a30dc27a8191025a335c7638cda828710a428340239bce2e0c0058283003e008c3098e291822015c6df8dc10da2366c5bf847b1a4e345c1534127874e005c0d18d448047379c011840f1f1a3c645c0800700ae22d447381cf00160a0c7be8f030b6e38a45c18dad061a2dfc1c7847b1a4e0e1c30a82fd1a363b1c06acf3d0e3e0a3c09340b99706)))) (q (q (q (ReplayFast.packedGroup 6 0x5c3108f190c7a103c25a80511b5a349c2a98387071e3e3471480591e7a2a5c0f28095144a134468d84db1e0630940c8843d125a1d2c01b8873161630fc29184e10156139c7cf88ef0c563c7c66b89031bce16d204dcdfd0dc6184c01b8d1b184a04ec496874b1e0606444398b0b187e148c27080ab09ce3e7c477862b1e3e335c4818c111bce2112048cb7716fe005c0028ba7170202440678b63128624fc00f8bb709be1fdc64a4091800a2ddc00b8b81163a2dfc5d384b50122250c49f8bb70fee2c9c15f82c707ae17bc5f0879f1506001458e898b0f6e005c0288b7f0606060c0f289c30f360504145803b0b7e061a048c00516ee2e045d38a2f13fa2bba027c73b03ca0502010cb7f002e038200fc3bf05b61f6200bc005002e2e044bf895a802f013c2c7803b05162dfc00f8b770196005c0028b81163a25fc04d87af0122037441c88dd004225fc58e824f0a7e15041d783ad139203fc1a08102804303d40104091800a007c5bf80071c52005c694804f01363c0c5238f7d0f5e163c01d8dad0aa63c6402c8f3d1d6602746fe86e30c26346c26d80c51a522e0441c8c5b167a016426d897f163a23747818a471efa1ebc181838f070e3c6479e8dad09423b1c0488d170a3103166cd8d17018903d60b185411a56076a010c303093a03d40108a3d19fe1b7207ac0f5003a0b8c015843881eb0e8c1d783ad04be1dcc07f804705d20d04015838481bb2ddc24e832b014a100c3b3862f152e138c28f825f049e0ec2062cb7712a634a46d6833d18220cd421e892d0c52031204ecb77093a032c19582a3014a2fa4201862f152e147c1d6855b0191026e0028b8112fe2c74510404f8b1e00ec1458b7f003e2ddc0658017000a06940278a5317022c744bf8a20809f0c845bb849d09660c0c2d18b8110722c744bf88dd009e2f1c2e9853f0a1a0ebc04e8b6e8123184c3db863d184a064421e892d018a2c2c43984cf0c06026c78f8495146a335c4088903110a052c608404f86421edc5bb849d09660c0c41c88dd0bf225842e98bc70f3e14fc13f851c803f005c0028e2900b2001c5bf838f003e2e044bf83dd1e0603741818ec70e3e013c0028b8112fe0f740488647164d02465c084a1000e1edc5bf800501ba0c0c4bf83dd14ba252458e80eb040628c441c864711d60be446e8089083e1b3407a880c809f366c0278647164d013e4bf83dd14ba3b1c5238f7d1292294c5d48eb3163a3c6479e8dad0d7e03ac1018a1d1462013c2aa80911072191c47582f918b6237415f82bb117e1b342688d1b184a064421e892d018a2c2c439809b01ea2202081c303093a103207ac8130f3e060a06ec005170225fc58e8a20818b3e3420781aa803f2dfc0028007064215f45c0897f07ba2ea40a986bf01f619ec50e8a17051600ec0d28b93018a1edc00f897f163a2882062c28309be143200fca5d153e252407581ed107223ac51885f505f210ea00bc3e71701004e1f1831a801f226444f83ca8017237c4198ac101761e9a002c005002e2a74009800b001e05e4398818102fa20f46248295051a007c5c184b50f2e037443b8886802f2e0400580131706003c3988181007605f441e8c49052a00142d980a9002e007c0758425145e2dfc1818951006200fc31184b5104610e42448a3d0eee1832007cb810026003c3238b26801f2e04005801316fe2e0c00780a90e62005c00f803b0516208c14180f480630c8c18b400f800e001457085b300162e040098b7f0152238c3988017003e2e0c31187cb0942218441f8b27096a03ac2128a2f145607941818b51010e0bac33a89510f3e01541f28813091213743468383083e0e9430683a3056a00c43bb8289147900160038dad018a349c2a980130016003c0bc873103020a946cd83871a2e101c0028b8116fe2e0c070803b02fa20f46248295051a3b1c05a838f0e3e02a400b8f8d0f96007c7818f3d00a2103c25a88230b1e040c4a189390ada3acc0648777028a03bc78c81e501ba379c47c84b106ea30940c88873161615ac3a5840101560fd42918c3f03963df2081cb83096a038401d828d11c61cc40758aa9084a28bc0eb880906060b8406e805512a20f94503400f9702002c0098b7f1706003c01d828b01521cc400b801f10460a0c07a8647164d03d62c780eb084a28bc18182e112a205d41f282671852046c686856c801f002c009873110c220fc5938b831702002c0098b7f003e1cc40f280070f9612d4430883f0152188c028808f051600ec00740c580162e040098b7f0e62005c00f8b8301ea05e40be8181051a20f41528c49018a0a5401d894312722dfc05488230b1e15b43bb80ef08f503d65c0800b00262dfc3988b8309aa03143238b2681df25d42bb40c58f0a03ac517805f8bf606c2009c01f002e2e0c0288b7700262dfa00bcb83096a2e0c00f8b81018a005c56f862300bd031600f800b16ee03145bf4017803e2e0c116865f07a2005c1e089f1027e2dfa06ecb83045a09d408840d18076163c07d82e3042503161518adf0f96237c057c2bd0f3a1292028c47f0b1619240a8401f80162e0400380d10f9601445bb864709aa2dfc05787a5039604242d9830300760a2c5c1858f0e76007c278827503b902be0058b8100a22ddc05488330e622734323803b0516237c2c780af14f225d422a818d145e) (ReplayFast.packedGroup 6 0x734494888e800b0014005831d1701002e0028b81163a0034420897f002e23745bf830300221e1405480070f9600ec145830b0b1e237c010801716fe00443c28005001a0a2c01d8b81001e210412d800b00bd008600f847f08e600842fd856108f606c4142819f02c2317c02e88430f3e079c2e08495103e0eb430b8cb5102500862c7897f06162c7442088dd00760f745868a5d1a7215243ea8bd7089203d459380c90dfa040c5b7401f8b1e25fc185803b1082134c51e80ff09c604d409985370b5a166c2f48b9907ba2c3452e8d390a9233ac3ea82e301ea0eb200bcb81000a003400f87b5089a005c52f88ad164e2f5a00fc01f0b1e00340028b8112fe0c2c0088b1d16fe02a401d828b11461b940d684d3147a17a42e680f50746134c21c84e304be2fac171850f18ba105a00fc00d000a2e0446480178f6a113423886ea802300345bb8731000a210400389cd11962e044bf8ba910862c745bf80a90f9600ec145830b0b1e0a0c0088b7711c61cc44bf8b1d01de1c3c1628ba70eee19344a1893f0f1a228c546867f030d004618188dd0c8e03d4008847f0eee19ec150844912822c9c2128017057e16045d683a502ca32e420d848903b616b42164017884a238c3e583dd161a02c454e8b2704920b9437e80a70e8e2dbc634880d03d2355c265401181fa15b44a183e501d6018c03389e4801f25fc0548841034a03841ee8b0d0c3629743bb8a1b0a9228f407f86ed10fd0036002800d170225fc4ad400d802e00145bf80330196003c23f8473001a04f400f8005002e00cc0658b7f0f0a003400885fb0f1612741818621001e2e044bf87770042291c01b8943023a122437e85b31802036c3ab403796fe0014010800d0066005c52387850bf6149456081b0803f11ec2c780b9033e05844d982870baa1b2a008c5eb0be226cc1d2400d800a2e04008800d15261ed2006c01716fe00140078777170225fc58e803314260034002800f170225fc41c8777142628b45148011163a1f9c3f484a1157621d41ec401180662dfc3c2828b001e2e045d180cb002e00140038011128625042c7801f0f6a2bbc5518a9d04d609541b28283055a0172008cb7f000a003c3bb8b8112fe2c7401980171426003400280210a4a291c2c7800f0eee2e044bf8a13145a28a400b8b0115f61ebc1458b1d0066032c5bf87b709422ab42d98adb006e188c008403790ea223c4dc848111d20f8c2df82e9142204bc25385e90b9a10e2006c785019626ec05c81b109020f8c0064011970225fc33d8aad0886100c2d9861c801f00cc0658b7f002e00140078591002217ec3108303093a0a2c3c2878b006e00cc00b8b7f002217ec3c2800f158206c201bc47b05c202e40d88285033e05844d9820b06ca1edc3f2879f08ce1754102835b14f60dea008c03b051600cc0658b7f002e0014008833f0009004602884b509a603fc51e8133026a17a42ea85cd0c0217744018619055610e45cc89ab042d003e01980cb16fe005c002800f128624e402185fb00761e143c58059002e00cc5bf80430bf61e143c5828b01962e0401d800f093a250c1818383027a1884002801112fe2c740108a47009e00dc01c86d905d21f443fa8469050e119c3248d2d0e7100de4a18087006d0166028801f08f61eb4256836502c20e242ea86170a15013e3db86210196291c06d828b0d8613ec3c5848b16a2119c03d83a480872dfc002800f128224fc5db893912862e0401980cb002e201c3da8aef0f5e09ac00f828b007612b42c785d5094615b201bc4d3147a06da007c03301962dfc0108017000a14943d78a47001e17ec170828b007612b42698a3d006d003e00b800500421494523805117022c0452f8a5d0f5e25fc01980cb16fe06bc0218009051600ec2c784d3147a228c07f85e909c604cc09a85d50b9a18042ee88f30c321fd434084390f3e2ab4156802715b6003c3bf4043800a00842928a470f5e00cc0658b7f002e100c145848709a600de2ea85e880672ddc5bf8021002e001400384b5006e0a0c145803b0b1e2e044bf8ba900b22dfc01b8005002e2ddc5c0897f17522c742c7803b05160a0c25a80510c462a5c044803716ee001400b802116fe2e044bf8ba9145e06245d38b1d0b1e00ec145828300a20b840488943127e00cc5db8a5f0bde270c234818705d20f8c2df83570dae013c1b5804281232e044bf8ba9145e062401d828b00a219ec4fe80ff147a1934027887f0b660832044c2e10606079426f80891286250449f8bb70ada1ddc3238b27057e0aec5d6858102ca06c41d286d703b6028c20a83e3085a1a7a044c2e109be0c0c25a8623152e25fc5d480510cf615b407f83e5009e0dc44a84059907223ac32385630c420b8418184df00b2250c4a0893f00222c9c07d82bf05762eb43cb858102ca034c0d883a503b6025c2dd8477102616cc5a884510629016614182e109be0c0c3108b8112fe2ea401d828b096a014433d80ff147a03f443f87d1034613641d280630822279424d866902820afc24a8aa8806f2ddc0028b81006e250449f8647011100de5bf838f000a0164003802116ee02445c0897f1d8e1c7c3db820f1efa2ea47598303002e188478c840f096a36b46938553070e3e347148f3d0136001c002802116ee02445c0897f1d8e345c3db820f1efa2ea47598b7f0606)) (q (ReplayFast.packedGroup 6 0xfe02c8b8100160014330803f07ce013c01a800300220a2c5bf849106062e0c32d864f01b214dc4a5814100ba017c4758a65087d017e20880a70a5a1e7c41c8b1d0fae222c42b8af9122227a4234405d800a2e040058661170620e41ed4059800a002c3308b8310722e043188c5a807f002c0028b7f06061db402780d90c5e08a4299852d007e0014005864f0cb619840088b81028214ec5bf803517062c7414580d912f203fc082844508c603cc1f1821f052e2724161823b0b7100fe016862f09220c0c20880a30e9200fa016c453076e0eec01682ee809f013c029c7af000a002c3308b83170220e41ed404f801600143308b8117062c741458b7f09220c0c32d864f01b2013c02c844516ce014c41c88dd12da14dc209814100ea040202cc005001619845c1804f17022dfc41c80530b7a18c462d4053800a002c3308b8310722e045bf830309c614dc3188c5a809f002c002866112562e02021c0050022002c33187b7158e010c2d983ee8087002c00286610cc600445c0804316fe0c0c3d78b8309221edc5638b1d10720f9c22b845b12fe0fbc01f88dd1a3e1252021cb83072a07c201eccdb071e335a019c62f05f6104c1d88532802300140058661170603642358b81163a0a2c01d88a316fe0c7c4bf892b107228843d78303092223742c78187006e008407a87b7000a2dfc06c800b0cc22e0c2358b8112fe00ec1ef8b1d1072237451087af00220a2c451800709c612540194037886e104c036806b020d00ce1d0887910fa20443f087df02910046002800b0cc2316a006c0730041002e002800b16fe03e2005c0331706010c5bf800b060629e441c88df03f618c40028313014e2e04248841116ce2c340088b771a460bbc52e83dd001a0a0a008cb8300862dfc003803300160d4c1818a791072237c0fd8631000a0c4c0538b81092210445b38b0d14ba2d5c1dd8a6d07ba1f2c01b879105160044386878d127a1b341a289b1007a2092021cb83006e2e0441c800516fe036449c8c5b0c620c0c18c8043136601f40c187210505010e5bf8b83170220e41818c5b0c620f6c3d7897f000a010c5bb8d23006e002c4958b1d053e0a2c06c82ef0b7a339412a88bb19820bc416f825f006a0eba021cb8300162e04019892b107200145bf849101b2001c47581fb06260c0c31880a70e1a2d5c20883bb0eea0f6c0ac87af04ce1f3c36682ef03d201f45a8403780160a7c5bf828b000a0364235803b063e163c2b64033800a2dfc24883030452010c027800516fe00cc01b808f0452010c47187cb170621045c08b1d12fe24e4398854b18b6065c179830b16ba18d412488cb171e08f44e4810d0dfa0ba416c82670185013e5bb8d230bb1010e5c18b81006600dc4208b1d131614a433983dd139e270c52e8359127a1b9a01bc00516fe002c14f8b83170200cc02180370b4a0364145845f033e0bbc58e849112fe1c74230846d08c60c0c31782af096e2ed42de8cc105e20ba416f825f021a0f8c01a803f086a04140a386188087169406c828b08be067c1778b8116ee100c19784e9135a097c19682d719821ebc34440379706262c0098033800a2dfc005829f05160364235803b063e1eb451e83a2804311ac01d831f134d004e5c0803707ba06ca005c00b1272001406c8b830016250c5c0897f163a0a2c235803b114627dc26b82e90b1e328a005cb8316ce2e0c41c802116fe001400587cb11be0c640cb8b81163a286c62d83db07ba29742a488c5037632c44658405044a043434f89110e021bf41308441057d002e5c1804f008620e40108b7f0516001406c8b81163a09dc1ed8c5b07ba1ebc31883190606002c5bb8013033e26cc13e88b900fa0aac0c185310a5a1c842a0853f01e600e41d682e90b920402009c00516fe2e0c010804310722e041ed8c5b07ba002c5bb8d2305de00ca005cb7f060618c452e8b8114362c74002849105160364323888912920afc01e86bb0316002c22383b70776004c07f8a6d139208043b2827d023e132a005cb8114362c740058929037a0982028c59b0a760fca027c92b1701010e5c18b8112fe0144021802116fe08a45c18b81161a29743d7835d004a0f7405888410f962c740028197009e03742a482670a9632c44e6863505b2092446586fd171e08f44e4405197022e0c4bf800500862dc40cf85a50fa203641a18b8300422dfc027c2ef09222e0458e871d18ee0c0c31782af00de106c25b81bd10e205bc1788a7480872e0c4c5802117022c7402983dd006e010c2a487cb016232c422089b706b20b62021cb8300422e0458e80530006077c5bf800501b2262c1ee80370366100c2718b770546125c18c8a1b0516001c5b887d1135a13a441d82ff096e0ff462d862f11e614cc5418b3b048216cc3f78bf7155a01542528ab91586203c0fe81bf079a23d201bcb8114362e0c58e81d514ba242c0f789bd11d100ce002846b01b22dfc18f827a80432e0c5bf828b000a0364235803b063e20e40108b6717022c74342886b0c620c0c1db83bb07b629b43d7858f07be328c51e856d01ae138c68981e680430c7c13d4017853e07a40fc8055014e1c52008c3031186150c24888390f22205c4758477123607d418985b30cf218c40538537066612e40b9400f8496091c0c1400d91be15243d3400b97022c7441c889d10e2) (ReplayFast.packedGroup 6 0x1472006c58f007611ac4fc800d1146009a01bc83311be1f2c32087a51656072c05d811d160e046c570875d121e11a424e862113d626d201ac00316f6237c41987cb0d1608445bb8b7f018e00d40018b7b008a00145bf803b10661f2c0ec88df073208445bb868b11962e042c183210192131c2d186410012127434a8303010e16ac3bf83af0ada055c42e8480806b17ec09581610e6500b600485c28043335c21540118d9e25d43bf83b510b60282007c1670c0e24b4585874b187e10042918020800b000c1088b7716fe304c001874300062dec5bf8b81001e00144ba821116ee12740528adf0f96033c39a873715921b243e6889b128e108c41e879905aa250c4fa827f01f6097c18588f7094e0ba42044005801e2e040018b7b04ca15f4008800316f608445bb800f15be1f2c5c08627097a2dfc19082e10cfa0b2c002803b0e5a081c01482d3015e179c56482b1053a1e840c785710c8a180407182e909fe0e7454a8295078d004600781df0c4e003c0ef80350c8a19442b3857100062dec1088b7716fe2e044ba857d064203ec3c4801100061a1a008c02d031e1804008803b0a02140c33380e280230b8424e80a50fda00ec190857d06060ea453e88f707060c3c078891d0522004201ac00316f62e0400781df0f1200b43138c1c805b2dfc0018211001e077c5bb872d045e08c41a5402b9e3e18ac29c859f0eb20e6c27b83ff060a02aa014c00311be2dea010c3f5015500160018b7b106600143b8401b880e01c4481801a801f3c0c5c0800316f602d475980451b5a389c5bf838f00521f2c1088b771a52254c60983870aa6183c4ba802b1706031c18586a11bce346c26d803b0b1e003c18f83230f26345c12e851900e20cd40108bef1286208c5bb856f0a0213ac2d98351015a022c2998443123a0eb401640219efa008c66b8ec71205003e759800316f602d471380451b5a00a41088d290aa60e1c01586a11a36136c6f38b8316fe2e045bb8c1312ea0c2c3078953071e3c0c0108d170a3201c419a803500062dec014821100562e045bf8b77182625d45c1858f0076032441187cb1656029424e830311ee14740c386fd00160b4c040800f039500d67be802319ae3b1c481402d86de0492010cb771046163c01d80c9075a11ac0258497019a00841498653005a1eb4092813907120d9c295402b97022dfc0018b7b04222ddc6098841163a01245c08b7f0052000c5bd821116ee304c06389750b1e18bc1858a97005600d45f7803701160b8c06885ad0b360dcc1b880cf0486049201bcb7f006a2e040018b7b04222ddc60980c712ea2104317830b152e1f2c24e803716ee1274191879300062dec041800b006219041b986e8806f097c36488df0c8100d60018b7b04222ddc5c08b7f182625d42c78b1d108218bc1858a9700761f2c06480a5093a23dc0c3800b0c82056c345402f80062dec0228dad0a322ddc4a98d291c4e379c038402d96ee11ac066871106a900ae4ba800316f60c2c3e588410ea62c741088b770906291c49788bd09322cec2e186a507960ba44878a6b0d3e14945588b5b07c61bf44a18b270d5e0a343fd8a83123a12143454029804a2dfa00ec65d0095006e66b842a80273c641684011830e11a41d782e904d9002e00188df16f5001e0678100800b000c46f8b7a8007001400586610cc62e0c0018a53168215740e14003800a002c3308b8300222e0401485b300061ebc41c80368007002c002804305160364017803500b2000c22283b7077629b402080fe8007001c002800b00222e0401485b30cc22e0c0098839006e010c01582e907ce00bc01a801d00362dfc2cd8663163a0a2c24883030cb6193c06c894b0822029c0168a5f14ba0ba441c8003163a23ac1898039130e2be44e282bb127a222c36680f7146a20342c884ed0a4d00e62348871150100b65bb804702620ebc16e829b1a5a157a009c02f001600145bf80d9045200b40028b7f005e002c3308b8109220c0c5c18039000a2dfc017832f001619840088b81002500e65da897f008600d45bf80290b360014005866117062e0414580110cb6193c33180d900720ba40868d2d028e03fc0828239180500be005800508ae00bc002800b0cc22e0c41c8b810c62316a017cb8100160014330802f07ce001c008802916fe12442898b830b6620e401b804300560ba42cd828b0606196c32780b700de252c4798a3504be021403f804f14ba23ac01f8647057d013e5bb804f1a5a25fc086404f8536296a01fc17114fd00de3308b830cc60e5428a89850ac900be01485b300160014330866300222e045c18b1d00860a2c5bf84910606196c32780d90c5e08a40b7804f088a2d9c1db83bb05de29b41338d23005e2ddc45187c9139210b401b8b83163a00fc4e18a5d176e1a1201bc0370ece138c05388f3048209141f48b0d1162156416c404f80160014330866300222e043178b7f060605bc0218229005216cc2488b8300a60014005864f0cb62dfc18184910052166c3308011170218bc0b7804f0025014e0378bb504be0ec405b8987130a030c1338d20809f03645bb8493014a0eb447d899080272e0c4bc8012807f2e0c1ca8515007e274c0ea403f970618b40e187cf071900a6029800500162dfc18180430516013c01a803f0922114c1db83bb14da1f2401480610709))) (q (q (ReplayFast.packedGroup 6 0xf3415686a9056a0d7c08683590a3e138c174801b0b3616b405680e704ce027c21940219a620f4c39a87371452006e5bd87cb10820afc3a983f7151900460018b7b000a003c49c87cb0cde067452585490e85003e001800f04222dda007c00316f61f2c00d80a50c4e003c002800316f60b4c39b8b7f0182127401084bd004a2b240088b8114d220ec41e8c170236242c38b872d005a043416582e70ae2104c67f802704a900460018b7b001e0b4c5bf801b008a1cd439b802515922b7c25e849d019e084405286270ee21cb45c082070afe0044567897d02360f0c0f9879905aa15c402a881102ca1c5410c81e08023006c5bf8003001e1dc439680c1000a0b4c01584bd004a081c56f849d0042033c10880a50c4e00b42b88c13078217441d284bf0a1205743cf85af002100b60018b7b008a001400d800f05a61cd439b857f16fe2e0450d872d040e009456485e715be12f431383ab0dc20a340d081610d6a152404981e10f3e242c40881d3105900ae5c583ec804f10c42e3402180060b4c2cb80cf0d91006e0018b7b0f962e044ba80051436003c0018b7b003616c449c821d02ee0b4c2a48ac9107a2ee416a868b0ea6170c65c401f916a189200dc02516fd004e45a8dad1c4e044c3438d9a801f000c46f8b7a800b000c5bd800f0026000c5bd8045001e2b7c46f87cb0f3a204443688a5106608443438a5102fe1a2c465801b00062dec3e586871066237c345829504222ddc5bf80050e5a0f041df83a5035231c200dc1cb0b2a089c23c830680272e0c5b3835d1701004613f825e801f000c5bd800f17062d9c4208a5102fe0b645c0400f96fe000c5bd80450f96001405a8eb31b5a389c0138f3d04222ddc69489530aa6003c6fe86e30c2620cc46f86871a361a2c6cd8d1709b60a5419e8c1100223df47818335003e3c642fd83bf087a006c496802b0022103c7c680271e7a3df40018b7b008a003c3438b7f1e063acc05a8e271b5a084469485530dc6346c26d86131bfa2ddc4a98d17067a304419a801f1e3210f4496874b0f96237c419868b052a00141df85fb0036366c2f58ec71206004c0108b0b1e3e30fc29185471f3e05b4477402b9bce178200fc00f0c26000c7138b7b008a37f4013821116ee254c68b833d182236b469485530dc6346c75980111e060cd45c0840f1efa20cc05a84db02fe29447c68aef0c1e007c0018b7b04222ddc3438b7f10661f2c46f868b052a00141e083bf0035007e09684c3186e379c1314011801e184c0018e2716f601146fe802704222ddc4a98d17067a3044343803b0f96237c419868b11960a5475980b51b5a34a42a986e31a36136c6cd8b7f0c820e640bf8a51000a2b3c79e8f8d0f4a2c1c27e840b00022e0478180b300222cac4878335026204bc78c85fb08d210f42a6801b03963b1c57089030026181431b802116160f1478f856b01da18ac3a58ca905ee35443ac85eb0a35006e095837700f21962008cb811656243c0168468801f000c5bd80451b5a009c1088d290aa62ddc4a98f8d16fe0e3c3e580b51c4e00ac7be8823081e3c0c68b80310022003c78c801d093a1b24647801b00061a1a00dcd9b045600bc68d8ec701a9003e0088031004e000c5bd804500562e0468b8f03081e3df46d682111a52154c5bb89531e7a3e3405a8eb31c4e183c00780030bc9003e6cd822b1a36136c0178335001e3b1c00d40118062009c0018b7b000a2b3c5bf802b170212d42c788230076188c1088b770f9621042ed8b1d0022000c5bd884117021f2c00582d30ede1cd45774011814a0074181849d001600443648771052a14d401983af006e007a00dcf0316ee254c6948eb300062dec0228dad1c4e379c00d4031804a2dfa015c00316f608445bb8b7f0f9600ac01a800b05a61cd424e83030bf6072c2d98127006213ea01bccff16dd00ce06f8032806b2e04595803b00062dec3e5801d00160b4c39a87371066076402b8b068057000c1088b77000a2dfc2d184c70e5a0e2a00cc2b10031009e1dc8004803b000c5bd80cf11be0b4a008c00316f62104005868a801b2c2c1dc8f3c800b000c5bd883314a205fc013800316f601140bf883314a2237c3e582d30d1608440068adf114e21b4564803500062dec0228dad1d6600143438d9b1c4e042c26286e31a36184c1088dfd10661f2c68b8b7712a60cf460884cd1a52003456f8f0307262e0446f82d31592225c2e288a70f3a02d426d868b119605fc52881d916fe190401d8321003a004479e8f19093a07ac21e827f10e62c2c2b5802b17021e7446f883308462cac08e8b0702361d7448780b3059611a4264839706fd00ae7be81b9147603b423e80650056379c18840358f9a15e40e5889b03020c1c4318865140227d42b98308804f05645c0400d80062dec46f88330f961a2c1088b7702fe29441cc82d30d0e076401d8b7f170200d401b858f096a009c0018b7b008a00145bf8687007620cc3e581d911be0b4c1cc8a5102fe08445bb8b81006a00dc2078f7d1b5a3acc713810b098a1b8c68d86131bfa345c4a9833d182213346948f0307263e3405a84db0c82183c4ba8aef001a04b42618c371bce098a013c5fb093a0c0c31081c701ea009c1f2816118ce17040ed807b04be14b4028853d14b2086c2d68bae804f000c5bf821116ee12742c7803b0192) (ReplayFast.packedGroup 5 0x1e0018b7b0002237c41980050016065c3e5817f00121a2c5288399170225d4003400b80162dfc000800316f620cc0028b8107a61a544e789d10b9d002e000800316f6237c419800500162dfc00183310b461974263821116ee1cb42bf8575034212ba005c1970f9605fc004868b011a29441cc80079196237c5c085c3021a242c12b885b10ba2722000c00500062dec00787cb00021f04564802905a500060018b7b001e08445bb800116fe12740528627170200143e58c13003a1d9c0058acf0d9212d4411800712722dec3e582d30e6e189c2a28771086e1d1460b400780660eb412f8129086e01340868757071500060018b7b001e2e040028001008a084468b810f1c4e36b469485530a320e1c50d897507a628b410e8a29003e134468d852100222dfc69887350e6e0d3c763801b1e063df43078b7712a6001c00185e4800f366c25d828f004600f46f381128003000c5bd8005001e00043e08ac90e8500060018b7b001e08445bf832f16ee125c066801b000a12d45c089751436087449c87cb032e188c149802500062dec002800f17022dfc108832f0c46208c5bb8497019a12d44ba8a1b043a1f2c0cb8001000e115c22d844b001a000c1088b77025e040403a83a8801b147c271825f0b66039447982e9017a1e7c086837d0d521292003c01100062dec002800f16fe084419786230526208c5bb8497019a006c25a87cb0032001c5bf800316f60114007821116ee2e043078e271a520e1c00d8dad0aa6004427c8d1b09520e4468b85191bce254c0028071002a3c0c763828f02ce00046cd840f1f1a3df414c8013007a16741b1874b080202ac1fa8523187e003402540078a3e138c12f85b30b3602b447980690b2200841e4804d000e0492012ccb105a628b451482ad11ae1aa45c7835f0676043415a851f09c615141f182e90b3616b447980e5132200842238100800f04840034021879e184411f82410865004e4ba8a1b1b5a389c08980130af5001e09a8133048626445cc80be8003000c5bd8737000a003c5c08b7f04220cbc3118b77092e006c25a8975143624e42a28099025e016c03b82ad0ee220ec60b85f70002242c2c683e3000e112c223827080372e044ba800316f600140078a1b043a065c010800f00062dec5c087890c4600145bf88230f9621043a98b1d096a25d450d821d04222ddc0cb80cd092e0cbc149802500062dec0228211065e2ddc24b80cd0f121f2c4208753163a25d40028a1b043a24e40cb87350e6e27fc15f801b0e322a342a782510552094c4ec84390d4a016c09c890b128a0ab415888590f1a1a745418af10779009665882d31452)) (q (ReplayFast.packedGroup 4 0x1a3c4c9899507e21f0c30f88650d15001e528817f057d0016003800518822de41ed8b80800f00245bd8a5d14be31042a4800680132dd40018b78800f2dec46f85a916f500165ba8b79000300140018b7b008a000441988df000e002c3e582110e861a2c5bb80cf096a18845bf849d06062e0450d800d00120ee42de808d001e104422580a714b2138c24a8a35002e20244088895032a216c42e81d0801f000c5bf821116ee0ee402540099e062e040018b7b008a05fc00287cb10662944176830304222ddc24e86871b360b3c713810b0336184c69489531bfa345c1808c111b5a13141158237002a24e435b840f1efa3e3478c8f3d1d8e0a3c21e892d0e96100405583f50a4630fc58588730b3a323401e800901d900360018b7b008a0014000883311be1a1c003800b0f9607640bf8a5105da24e435b8b7f1e062e04181821116ee12746cd82cf1c4e042c0cd86131a52254c6fe8d17060230446d684c5045608dc00a840f0c4212d47be8f8d0d16232c3a180cf0732065c78c82bf1d8e18b42a7828f15c21254043843d0c0a14fc1d6887300120d8c076874b007a3c7c0748c3f0a46138405584e71f3e23bc3158f3d03c5002e001800b04222dda005c00700062dec34387cb10662dfc0ec872d0bf60d2c0b0865880132e0451d82990501) (ReplayFast.packedGroup 1 0x300022de2001cb7500062e0a000c00116e9000e0028b7b00062de2002c8df109a00145bc8b750002000c52880070386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000080800010000000000000a0009020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000080800010000000000000a0009020000010200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000080800010000000000000a0009020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 84, 87, 101, 103, 156, 175, 183, 206, 219, 235, 250] 0x4000800080040000080800010000000000000a0009020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
