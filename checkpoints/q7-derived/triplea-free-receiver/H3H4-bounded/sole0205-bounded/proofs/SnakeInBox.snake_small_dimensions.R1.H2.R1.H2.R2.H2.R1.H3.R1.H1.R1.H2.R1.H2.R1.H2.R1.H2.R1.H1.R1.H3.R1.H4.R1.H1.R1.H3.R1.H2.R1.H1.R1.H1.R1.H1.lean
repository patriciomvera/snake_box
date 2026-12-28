import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1408d0)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xb613c2684b) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1fa1f43685d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1822e45b899)) (.fork (leaf 0xde1b435863) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a25449885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1822c454891)) (.fork (leaf 0xee17c2b853) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0x15224444885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21d432855) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x150e9a28c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xe214427849) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1b634c49853)) (.fork (leaf 0x2022043c841) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1c43786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x10f1ed)) (.fork (leaf 0x1422644a819) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x15687c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023f47687d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 45 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x145683286)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xda1342280d) (leaf 0xf3))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233464851)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b43284d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x152874)) (leaf 0x16a2cc51893)) (.fork (leaf 0xf61742d853) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13623c4688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c23045089d) (leaf 0x128649490)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x15b6af55c)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1a615429813) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x18a29446885) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822fc5c841)) (.fork (leaf 0x1021c437831) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b9)) (leaf 0x16e2cc53897)) (.fork (leaf 0x1c61ac33863) (leaf 0x119802))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1622444788d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1a2334658c5)) (.fork (leaf 0x102a03) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(inc h 42 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 54, 6] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x13f6774ec)) (leaf 0x1622a452829)) (.fork (leaf 0x19616c2784b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x620a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2744a885) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1706d95b0)) (leaf 0x1101b1)) (.fork (leaf 0xb215424819) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a448889) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19231442845)) (.fork (leaf 0xfe1e43b857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x148860)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14621441803) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1de1c43784f) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x18c711620)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10e18d) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2a452885) (leaf 0x12fe584ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 40 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 37 [39, 45, 101] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 54 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 62 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14585a)) (leaf 0x1762b45588b)) (.fork (leaf 0xa213c2380f) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e238468851)) (.fork (leaf 0x1021fc3c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1548f8)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1021e43b875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1c62cc528a3) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1626bd296)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742a853) (leaf 0x620b414825))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a899)) (.fork (leaf 0x14e23c44887) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045c841)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1da344668c5)) (.fork (leaf 0x1fa2043e86d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13be70280)) (leaf 0x1622a453829)) (.fork (leaf 0x19616c2684b) (leaf 0x42004))) (.fork (.fork (leaf 0x107127) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1722d454899)) (.fork (leaf 0xde1ac3184b) (leaf 0x11b886))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x1e22c454831)) (.fork (leaf 0xf21642b849) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1922a444885) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32462885)) (.fork (leaf 0xea1942a835) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x153ea028e)) (leaf 0x1622b45582d)) (.fork (leaf 0xe214426811) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea354698c5)) (.fork (leaf 0x14622c42883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1de1c437867) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x15787e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x108133) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b446885) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a29451885) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 39 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 37 [38, 45, 101] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1448d8)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234464891)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1da1f43886d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1722d4598a5)) (.fork (leaf 0xbe16c2981b) (leaf 0x19231444885))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ce32463847)) (.fork (leaf 0x105177) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10f1fb)) (.fork (leaf 0x1c230450891) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15eeb6294)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba1642a853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f841)) (.fork (leaf 0x1e220438831) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b474871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x63e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xda19431825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1da334658c5)) (.fork (leaf 0x1fa2043e87b) (leaf 0x12681c))) (.fork (.fork (leaf 0x104147) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(finish h)⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14267d284)) (leaf 0x1622a444829)) (.fork (leaf 0xba14426845) (leaf 0x64048))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e2384688cf)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1b43584d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2d44a885) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x173ee05be)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b216424819) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822844e899) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1576a754c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x107151) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be35c698c7)) (.fork (leaf 0x18a25442883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101bf)) (.fork (leaf 0x10716f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x13a26c4981b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x18ff1862e)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11718d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b452885) (leaf 0x130e5a4b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 41 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 55 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(bitC h 39 0 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14d69328a)) (leaf 0x1762bc558a3)) (.fork (leaf 0xde13c2380f) (leaf 0x5209404805))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469853)) (.fork (leaf 0x1021f43c871) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422644b895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15587a)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1d234464849)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x14d86a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c236464859)) (.fork (leaf 0x15222443885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfa1e43a865) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee19c31847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13ae6e280)) (leaf 0x1622a453889)) (.fork (leaf 0xd616c2684b) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1822e45a8a9)) (.fork (leaf 0xda1ac3182b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1111e9)) (.fork (leaf 0x16a25449885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x1822c454831)) (.fork (leaf 0xae14c23817) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6989b)) (.fork (leaf 0x19226444885) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1478de)) (leaf 0x1622b45588d)) (.fork (leaf 0xa213424811) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14621c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1161ed)) (.fork (leaf 0x1b22644a819) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x188f0a2ac)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a27446885) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x360680c918c31044048)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15229451885) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 39 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7f07e))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c234466851)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1c43684d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e2644b887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x17a6ed2a4)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19623c4688b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae32463847)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x18220420821) (leaf 0x10d1fb)) (.fork (leaf 0x1c22844e821) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x14a8e4)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1a615c29813) (leaf 0x14226410819))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822fc58841)) (.fork (leaf 0x1e22043886d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0xb0559232))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c718a7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346588d)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15229c51887) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1428d4)) (leaf 0x1d22a452829)) (.fork (leaf 0xba1442684b) (leaf 0x43))) (.fork (.fork (leaf 0x1520c414825) (leaf 0x1c2344678cd)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21b43584d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a25442815) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1736df2a0)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf216424819) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ca33462885)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x156ea6290)) (leaf 0x1622b44682d)) (.fork (leaf 0x104151) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x12a23442883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc458123c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a26c4988b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x158900)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11318d) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2a452825) (leaf 0x1306594b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(up h 38 [37, 40, 46] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x14c69128a)) (leaf 0x1762b45582b)) (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc38841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b47286d)) (.fork (leaf 0x16e25c43817) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x181efc2a8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xba16c2681d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c2364688a1)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b232462889)) (.fork (leaf 0x1021e43b859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1656c3298)) (leaf 0x1822c4568a9)) (.fork (leaf 0xaa14c22815) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c43883) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1822c450841)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e234458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde19c31847) (leaf 0x11a884))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0x1fa2043e83d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19214424809) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15229c43827) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x13e6754e8)) (leaf 0x1622a452889)) (.fork (leaf 0x1961ac2684b) (leaf 0x54028))) (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61ac3182b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x16fed829e)) (leaf 0x1e230458831)) (.fork (leaf 0xf21642b819) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19222442809) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa32462885)) (.fork (leaf 0x108175) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1546a128e)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe214424811) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea35469895)) (.fork (leaf 0x14624c42883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1c43782f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18bf102ae)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d639c71863)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e3346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 40 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 37 [38, 53, 101] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14968b288)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234464851)) (.fork (leaf 0x1021fc3e871) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1da1c43684d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e25c49887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x17def42a6)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x15626c4788b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1b2324638c5)) (.fork (leaf 0x108177) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1141fb)) (.fork (leaf 0x1c629c528a3) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215429815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64899)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045c8b1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b468871)) (.fork (leaf 0x11519b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3346584d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x109147) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x143856)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xba1442680d) (leaf 0x70060))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c888))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x115195) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x1762d459893)) (.fork (leaf 0xbe1742d853) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x113189) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x157ea854e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1a615c2a853) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c69897)) (.fork (leaf 0x14a23444885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2b5)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b4b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 47 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(start h 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x14fe9828c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xa213c26849) (leaf 0x11221404805))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f438841) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d83f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x13225c4a819) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x184f022aa)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x19a24446885) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x168eca29a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xee1642b853) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x15226444887) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1e43a835) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a66d280)) (leaf 0x15229c52829)) (.fork (leaf 0x19613c2684b) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1fa1f43683d) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54899)) (.fork (leaf 0xf61b435863) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x16a2744a893) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1e2304588a9)) (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15226444885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21d432835) (leaf 0xced96242))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x14785e)) (leaf 0x1131ab)) (.fork (leaf 0xe214426849) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b2354698c5)) (.fork (leaf 0x12621c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfe1c437867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1121ed)) (.fork (leaf 0x1b22644a889) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1887092ac)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10315d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15a27446885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d6534a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x145e84286)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x19a1742680d) (leaf 0x7c078))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2384688cd)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21b43282d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1528f4)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2981b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15623c4688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae32463887)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18220420831) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x14a864)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1a616c2b853) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3105209411822042804) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62744d81b) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x2bb)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1c619c31823) (leaf 0x119882))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1da344668cb)) (.fork (leaf 0x10317b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 42 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x142854)) (leaf 0x15229444829)) (.fork (leaf 0x19616c2580b) (leaf 0x60040))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfa1c43686b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1508f0)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1aa33462885)) (.fork (leaf 0xfe1e43b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1488e0)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102151) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c698c7)) (.fork (leaf 0x12621c41803) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1de1c43782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x158880)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x10f18d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(up h 37 [45, 5, 101] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 39 0 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [67, 73, 1] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1458da)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1442780f) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1021fc3c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1816fb2a8)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfa1742d84d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a23445885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d2364648c5)) (.fork (leaf 0xf21dc3a859) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c868)) (leaf 0x1e2304588af)) (.fork (leaf 0xea15429845) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a859)) (.fork (leaf 0x18e23c44887) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x202304588a1)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23a458871)) (.fork (leaf 0x1422744d81d) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446688d)) (.fork (leaf 0x1fa2043e85d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453887) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13be704de)) (leaf 0x1d22a453829)) (.fork (leaf 0xd61342580b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x10b127) (leaf 0x1de3446788f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1822e454899)) (.fork (leaf 0xde1ac3182b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14f8ee)) (leaf 0x1e230458891)) (.fork (leaf 0xb215c24819) (leaf 0xa213424845))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6989b)) (.fork (leaf 0x15222442809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32462845)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1be2844f88f) (leaf 0x124641274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x153ea053e)) (leaf 0x1da2b45588d)) (.fork (leaf 0x1a21c42884d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1aa34c62895)) (.fork (leaf 0x11621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe1c43784f) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b22e44c819) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1578fe)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1be1fc2f857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ca38c51863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(bitC h 18 0 5 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 46 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 76 [92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x148e8a288)) (leaf 0x1762bc568ab)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234464851)) (.fork (leaf 0x1021fc3e879) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe21b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x16e2644b817) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1538f6)) (leaf 0x1722d459895)) (.fork (leaf 0xf616c2984b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x19231c43847)) (.fork (leaf 0x106a0b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x110a1f)) (.fork (leaf 0x1c230450821) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14b866)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xea1642a853) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822e4588a1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc958b240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12689c))) (.fork (.fork (leaf 0x105147) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x142e7e284)) (leaf 0x1d22c454829)) (.fork (leaf 0xa21342280d) (leaf 0x6604c))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c808))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x151872)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21e42c819) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c6b85f)) (.fork (leaf 0x110189) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181c5)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844e899) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x157ea8290)) (leaf 0x15a2944682d)) (.fork (leaf 0x10c151) (leaf 0x420740c815))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12a23444885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2b3)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1c619c32863) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x11e22c4380f) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1b633c6584b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(bitC h 39 0 5 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(start h 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1468dc)) (leaf 0x1762bc5582b)) (.fork (leaf 0xde17c2780f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021f43c841) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1c43786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644b895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba1542681d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a24446885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d236464889)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac51883) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x14d8ea)) (leaf 0x1822c456891)) (.fork (leaf 0xbe1642b853) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23644c859)) (.fork (leaf 0x19222443885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfa1e43a855) (leaf 0xccd92242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xee19c31827) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d42e83d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc788e1)) (.fork (leaf 0x16e29c43827) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13b66f280)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xb61342580b) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45a899)) (.fork (leaf 0xf61bc35863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x1e22c454891)) (.fork (leaf 0xee15c29817) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x13222442809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15369f28e)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1a214426849) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235469895)) (.fork (leaf 0x12622c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x14226444819) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x188f0a612)) (leaf 0x1ea2d452835)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x101133) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2344280d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de544a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 61 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x144858)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1c43682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x17aeee2a4)) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x15229444885))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ce32463887)) (.fork (leaf 0x101177) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10ea1b)) (.fork (leaf 0x1c230450899) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x15e6b5294)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1a616c29813) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3105209411021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822fc50841)) (.fork (leaf 0x1e21c436831) (leaf 0x120810))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2bf)) (leaf 0x17e2dc53837)) (.fork (leaf 0xea1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a625c4a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346584d)) (.fork (leaf 0x10a17b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x141e7c284)) (leaf 0x1d22c454889)) (.fork (leaf 0x9a12c2280d) (leaf 0xc3))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b43582d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x173ee02a0)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21e42c849) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444809) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19a31442845)) (.fork (leaf 0xf21dc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c23045089f) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1576a7290)) (leaf 0x1da2c45682d)) (.fork (leaf 0x106151) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c69897)) (.fork (leaf 0x18a23442883) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18ff182b0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x10915f) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da394718a5)) (.fork (leaf 0x11518d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2a452885) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(bitC h 39 0 2 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14ce9228a)) (leaf 0x1d62b45582b)) (.fork (leaf 0xde13c2580f) (leaf 0x3205404805))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f871) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1da1f43682d) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc5f6)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c629c51883) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x165ec4298)) (leaf 0x1622b454891)) (.fork (leaf 0xea15429815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c236464899)) (.fork (leaf 0x18e23c43883) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x20230458841)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xde19c31827) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1d43685d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ce2a453827) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 59 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x13ee764ea)) (leaf 0x1d22c4548a5)) (.fork (leaf 0x1961342580b) (leaf 0x5b036))) (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd618c2582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1706d929e)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xf21642a849) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15226448889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca32462885)) (.fork (leaf 0xfe1e43b867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x124e42482)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1546a1540)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1a21c428849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12621441803) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1de1fc3886f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x18c7112ae)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 40 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 37 [38, 5, 101] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 46 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 62 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x149e8c288)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xa213c2580f) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1e238468891)) (.fork (leaf 0x1021fc3e841) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1da1c43682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49817) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x17e6f52a6)) (leaf 0x1722d459835)) (.fork (leaf 0xf616c2981b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a177) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161fb)) (.fork (leaf 0x1c62ac528a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba15429845) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822e450841)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23b458871)) (.fork (leaf 0x1422744d895) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xca18c22825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19a32c4684d)) (.fork (leaf 0x1fa2043e875) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212423845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1438d6)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0xda17426845) (leaf 0x73))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1a233464891)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1c436865) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13225c49887) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1776e72a2)) (leaf 0x1762d459833)) (.fork (leaf 0xba16c2984b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6785f)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1e43b837) (leaf 0x123896))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1a616c2a853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18a25444885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xe21bc36851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc76871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x2b7)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c619431823) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1151cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 38 [34, 46, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(start h 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x15069928c)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe21442784d) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e438841) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1b22844c895) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023f47a87d)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1696cb29a)) (leaf 0x1822c456831)) (.fork (leaf 0xb215c29817) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1151d9)) (.fork (leaf 0x1922a444887) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1ea1f43c875) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d2394648a9)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8be679822f987a33d2007c00f045f0894117c22b045f0044117c22d045f08a4117cde7045f02cc117cdc7045f3794117cdd1045f373c117cd4f045f3584117cd71045f3604117cd97045f36c4117cd91045f364c117cd87045f3624117cd7f045f35bc117cd5f045f3534117cd45045f351c117c155045f1dd460540b3802202ce11080b383fa02ce11280b3845602ce11480b3845a02ce01280b3816608be07f822f9b2a08be692822f9b5e08be69d822f9b9208be6a7822f9b5608be6b0822f9b2208be6b88d8080230044117c22d1b050046008822f845235ca008c22b002300446b1422b844a08ae1178d52844b0894115c1fd1a7908961108225845634aa110c1fb0443089468741fb9a0e07ee0fd8d0881ff03fc6db400f801e08861168221845208860088221845e08860fe8221845608866e582219b9a08866db8221804a08866d78221816608866ca82219b0608866b982219ac608866a982219a7a088669480ff9a3603fe6238d1c816736dc059cd87016731746c440259b6e00966ce802598c2367a007c025001f08bc007c011001f08b4007c229001f07f4007c225001f36cc007cdb5001f3674007cd9f001f02cc007cd3d001f354c007cd63001f35cc007cd83001f3654007cd97001f361c007cd81001f35c4007cd61001f353c007cd3b001f003c07fcd0f01ff349407fc0ff1a35003e683800f801e3422059c22b01670894059cd29016734ac059cd1d0167343c059c0b31a1100961108025845a0096114802580220096117802583fa00961158025844a009610c80259b3200966cd80259b0e00966c180259ae600966b180259aa200966a980259a8a009669e80259a52009669580259a3600966888025804a08ce6798cf8845f07f4117c22f1a7d07f669981fd83fa34d2110c22d044308846c2422d9aee08b60018d78844308a4110c2211ae908a66b3822983fe35a2110c011044308846b24011846a004611780119aaa00466ab80119a8a004669f80119a6600460088d3484430884114c2351ab1088611482218442350a114c22d045308a4698422d846608b61168d18846708dc119c2331a0908de8738237a1ca33c211ac221046b08bc6a04221845208861108d2e845308b4114c2291a2d08b6119822d845a340a119d0e50467438c677422f844208be1158d2c844308a4110c2211a2908a6116822984523402116d0e3045b4384676422b844208ae1128d12844308a4110c22119fd08a68708229a1be33aa112c221044b086467e4221a1be088686e8ce88433437410cd0db19cd085684f8215983e426a005c00b1f09084e0058f828423002c7c0420f80163dfa106cf7d001730547bc40098012002e64e800a84170024105cc9b0015001e00480079932002a002c005000f325c0034209800a082664a8006840f0014103cc93000d0816004820598de002a001c0050007316400340018002000e62a800284070004101cc5300050806000820198a2000a0ffc00103ff313c00141fd800207f6624800283f700040fdcc430005078e61081e3982e30c20e5cc1f0397305461741c3982e070e6108c2c837f30540dfcc1f185506f658a800a83772c4c00541b9961e002a0dbcb0d001506d6584800a83672c1c00541b195e2002a0d7caef001506b6576800a83572bac00541a395d2002a0cbcae700150656571800a83272b84005419195be002a0c7cad500150636569800a83172b44005418980160626567800882f3002c0bccacd001105d60058175959200220b8c00b02e32b1c004416f9516001a0b6ca89000d05a6543800682cf2a1400341659506001a0b1ca81000d0586531800682bf297c003415d94ba001a0adca5b000d056652c800682a72954003415194a2001a0a5ca4d000d05265238006828f290c0034145800e051652080048283001c0a0ca3f000904fe003813f947a001209dc007027728ec0024137800e04de51c80048267001c099ca37000904c65088002825f283c001412d90d6000a095c8690005049e4328002823b2184001411b8f76002a08cc7b5001504563d9800a82271ec4005410d8f5e002a085c7ad001504263c6800282031e2c00140f78df2001a078c6f5000d03be379800681c71bbc00340e18dda001a06fc6e9000d03763738006818f1b8400140c38d5a000a05ec6a3000502ee34f8002817319dc00140b78ce6000a05ac671000502ce33780028163143c00440af8a160022055c509001102a62838008814f141400440a58a020022051c4fb0011028627c8008813f13dc004409d89e6002204dc4eb001102662748008812f002404bc4e500150216004808589c2002a041c00901071374005407f801201fe26d800a80fb12b4002407b8946001203cc487000901de23f800480eb11f4002407388ea0012038c473000901be236800480db11a40024061800a0186230800680ab001402ac45f000d013e21a8000809b0a2c000404b85120002024c2870001011e1428000808b0a0c0004043836e0022020c1b3001100fe0d68008807b06ac004403b832a000201cc193000100de05c8004805f02dc002402381660012010c0af0009007e0538000803b000400ec09f0005006e000801b813a000a00cc0010033026c001401780ea000200ac0730001004e0388000802301bc000400f808e0002006c0390001) (q (ReplayFast.packedGroup 6 0xe865c683a192760e865fc8bee87230fdc60c43898f02302a1c3c63b070f0d4c1d3438196920e065a381e286ff2ae460e437d8afa0df62bf88ca860b0c14607437b8a4a0dee296822a86f32d4c1bccb5703c502f660880bd981602f63ad80bd8efe02f605e892886ef302c1bbc32106ef070c1bbc7570f010b963f182e486eb31ec1d44373944e0dce515856a86e3304c1b8cc0706e321f44bc436d983a0db655c836d99b22b021b5c0cf06d7034446a421d843a30321b4cc0906d31b141b4c9890cc50d9e221856a86cb074c1b2c7d518190d7e0e6835e86c70a841b1c52706c718f42b54361843a30321afc1cf06bf074c1afcc0906b71c444654359983a0d6650a8359952a2b021a4c21d18190d1e38883478fa223521a2c353068b0a841a2c52704e90d0e24c8c188683302c1a0c7a10ef5094e60d82539832094e4c58252866f0cdc8104335866a41ba19fc33720450cf619b902486770cd4838433998160ce63af877e866f407419bc209203d0cd68358335841641b2188c83306210c5618a903486670c5481b4331862a40e2197c93b18490cb6609832d8c820cb615083ac86570a841d643298f4a0ca63cd8128864f001c2784325927625fa191c92d18210c8638183218e2e070a18fc207063f15ec23c421f843e303218eca1b15710c6e248831b891606fa18cc94312fd0c5e00383178a6613c218ad031062b001481942d98f8a209a118c83d04610a7e0e9829f85b2232a098c29f02632214606412b984a04ae5f7812b97da04ae0958131826230a2189cbed18490c4641681e2861f224c469430d819e0c36386830d8e120c2e0bd830981163022183c89311a50c0e606830384360c0e10e8303807a0c0604f81ca85ff1b144fe405d80ba0bfe3458c0885fb303417ec06704350be659d82f98a5a306a17bc0a705ef02bc2b942f396920bce5ab82f18ae60bc6648856c82bb057406ec0dd03850bbe60782ef91e60bbe47682ef912e0bb60ae81c285d72a3c0e142e7981e0b9e44a82e78ff223ca16bc0cf05af074c16bc2d711950b963f781e285c70a742b542e19456307216eca1b18350b4e349881c85a315f4168c58717990b3655d8c1c85971f3c165c7c103c507860f0827485931e84164cc0b05930234164c0c902f50b1e5cf8c24858b3044162cb95058b1d9c49642c38126306a118c83f046308c4161c1e30587082c0e542c198260b060d08978857f25e460942bda1ae43a2000c0011ff90aee0008ffa857300047fc42b780023fda059c0b31d750ad60598eb8856302cc75b42af81663ad2156c0b31d650aae0598eb0801f003c72440fd81fa38d2152c0fd1c650a5e07e8e30852b03f4717429381fa38b2100c2011c1d0a461008e0c851b0804705428b84023822144c2011c0d00460088dfc850f00446fd42218442377a142c2211bb9053e0a78da88507053c6d340d581aa3632139c0d51b1508b61168d7c84e308b46bd4229845235b2136c2291ad505360a68d5c812b02546a54267812a35220fec1fd1a7109860fe8d3683f707ec686425f83f6342a10cc21919f5097610c8cf884b3436c6724257983e169212acc1f0b15094e60a83d084a330541e7424d98120936015824d986600b2125c97f182500d601a8c088493224c124c89f048f0c2460742438f96232a120ca27183908fe079823f819608fe246812484771f9c11dc7f703c508e660c8239944608e65188239983608de1db83f684572e345e44225853209d2101c541040715240e540019fe600060008ff481673ab4059c2031d5d004611080119bc6004600880b28443053c110c225044100461128011802236c20a7c0d5029f053c6c74225829e08961158d9281ab361c06acd89019f033c06acc0b01ab1c5406ac0d5181108866d682219b8608866e28221804a369a0a7c14f044308b46bf414f829e08861148d6e829f05340a7c2251abd053604a814d8442353204acd45012b351c048c0950123302c048c6c701230244604400f81fa003e0078e3681fb38a407ec2051c55003e00780fd802203f611580fd9c4a03f670980fd846a03f60a680fd9b8e03f66d780fd9b6203f66ce80fd9b2203f607e8d86829b08040a6c00f029b08840a6c225029b08a40a6c22b029b08b40a6ce25029b08d40a6ce27029b383c0a6c22f029b37ec0a6cde1029b053c0a6cd4d029b357c0a6c14d046f35bc11bcd7f1b2508d670a82359c2608d66328db6845f3854117ce13045f37a4117cc6d1bd50536110814d844a0536114814d845a053670a814d9c2605366f0814d9bc605366e7814d9ba205366e1814d9b5a05360a7814d9a9a05366af814d9ade05366bf814d9b1e05366c3814d9b1205360a6822f8ede302a0a7cdd1029f373c0a7ce15029f384c0a7cd45029f351c0a7c14f045f1dc4605400f8402003e0078e108403380c100c2011c09003e007822f845608be008822f9bfe08be700822f9bd208be6f5822f845e08d66c882359b6208d605982359bc208ce6e7823398d23742059c0b31b8d08be6f5822f9bd208be6c3822f98be3622008c22b002300446cb422b845608be1168d80845708ac117c2291ae108ae112822b84563582007c221001d08961108225844a353a110c221045f07f469d4221844208be0fd822f843208be692822f9a4e08be68d822f9a3a08be686822f99f2) (ReplayFast.packedGroup 6 0x14b63d0897c8a3f27f460d451980b6047a289ca2716ed0b1e1638c108a232bfc288caf903c5143e02e850f8d12143e0608c088a1b0394286c0f3037d142e1038a4e846f306411bc495046f110c11bc05b046d14266088509971a3092283cc110a0f08ac6124505843630320fdc1fb1a4111b62368ec08a0711b4761450188da3b1227fcf191e3913f678c8f1e89f73c6478d44f99e823d1227bcf411e8d13d67a08f4288d711ac7aa44f388d63d5a278c46b1ea511a6234901689df40ec81e446788ce419a276d07320e91196232907c89d711b476344e988da3b22273cf191e41139678c8f2289c73c6479244e19e823d2226fcf411e9513767a08f4c89b711ac7ac44d788d63d6a26ac4692031134e234901a89a340ec81f44cfa0764102266c46720d1132e83990768993119483f44c788da3b2a262c46b1eb9118e23190be80230044723445f88be429a22ec45d215d003e0078e6085a73034169c90905a507ce0f9822285872cc416144c381c2130e46584c38e32070a260c079098301d409242d980b60b6603582d985b23022257c091095f024c257c08b095f306c257cc09095f26244fe44ad965e12b659584ad858609d2255c067095701a44de44a9812612a629a8274894f033c253c711094f047c252c059181111c660e847197ee11c20f0c7d103c31f2c0f0cc0903c3022c0f044a38fa230220a8cc2502a30544251c15317d912862df8c22893f1f7c24fc7c903c5127653c8c1c86131f54184c7d106130c241a244998d12126634b84999812122e064811e82173034085c81f0217042c40e44898b72308a243c8831039038646980e181c2232a242c2e5090b078c242c7c51041120e048848381261dea0d5c1ab03c5120606b81be88ff307423fcabd08fb1dec23ec77f08fb059c190447b96562f3a23bc19b08ef049423bc03b076111d6172882688e71d7c1914471951e2af2237c89511a906ee0dd81e2880f038419140ef81c603be07783228803224c46a436f8eae0dbe3af81c2850f1f4c143c7c3070109763338c08846b0dbc11ac955181d08be2dc8c2284332fdc5e44201880208062038c26834b0694100c7a5181507f63d081fd8f4a0e9a081ca250207288c1b140c5981603160628103830203fe0a181be81fb0b944794095979e02565e28095971e1812012c0251b7d003e007801181fa004607f8011829e004606a8011845a00461148011829a004604a801183fa00460fd80119a42004668d80118022040e71081039c26040e14181038206367207fc0ff04030884100c01104033884100c2351b7d03fe00880ff9c4603fe14880ff9c4203fe1178df6804b03fc012c02504030a0c6e040ff81fe08060fd82019a4208060fe8201812a08060a6820184520806116820181aa08060128da283f707ec100c21904030964100cce304033384100c25d040333cc100cc3519e90046100801180220a1e14282879ba20a1e6e78287850e11be6f4846f98d237aa236cebd08db04c475f446b982211ae612846b9ea211ae4a98f4e88d3404c234c2072029119e8318467800e4192232d07908cb002483d4463a172118e85d8461972e304222fd0a108bf2df4851445da152117685583db87b63092217c093085d07be0fb81ef83de309a22dcf8708b7262c7c444599f3611667ce8459935611664cf8c2888af016410d445381d2114e0768c26888f1f2c40e443f87ea0d8221dc8f1181d10e660884398eca10de44e8322886b1a246044431982210c649a84308867170420e443191260c8a211cc23084716642de41e98196108a0f2c1e903cb0794613442f8a6a09e20fcc8d103f3234c0fcc0cf03f332bc18541eb83d607e60fc81ca88570a74215c1cd04f9109e00181c2884b392c212c7f11c990ff61fe827c8847019c08f441f8cc6302220ecc25083b0f6c20a441983fa025206ccc0b01b3022c06c441597de3092209cf870827265c7c444119312302213fc413082109de13b827f98fa09fa06cc0d907850a8e5f88c2482630a8c098c13118250f661a983d986ba0f661ec8c128827306c209ccad140910465008c1a881f2fac61240c598160316062840f82720602206c587081b15f45e54405983a10166038403944e2ae21ffcc1b07ff10a41ffcc4108590ff661f827887f724ec608435b8fa20d6a069c0d307f703cc09043f7983a0fde50b83f7953a2af21fac1f307eb079c0e540d387ae034e08f80d398ae034a1f9c93d182105ee049817a81830394060c0c102510fbe60183ef965a2f121f6cc1d07db2af41f6c15115710f561ea83ed8ab616320f8c1ed03e307c461343eb927625f21f4c70507d32274466417d981605f60be83e998b605fa1f3cc0907cf19b41f3cca90cc90f6e1ed83e79706303a1f2c42518350f8e24981be868302441a0c08b06810f8606080d381a606fa1efcb1b17990f762138c1a87b7167c6114185830a302a1ecc7a118150f5e09083d7986e04921e8c5bb184508960e78224879f29bc1e7ca6703850f3660583cd8f020f36655877e879309d41e4c27f079301041e4c0a703950f0e0bd8c0a877b14ac13a41bd983606f658f81bd837a28121ddc0cd077702fc0df41898f92062644d88d682e306240b8c17107770de461243a5981e0e9644983a592a223ca1d1c36f074730941d1cc1107472e345f743a1984a))) (q (q (ReplayFast.packedGroup 6 0x13be7eb84ef9fa613be26f84ef89ba13be80384efa00a13be277850389ca140e82b833089fb13f460645019276304227fc85b04e9027e020809f8396027e04f857289fb0fd411144fb8b3a128226dcc0d09b7019c10d40b9983202e633d80b98a9a02e605c825c898f308c263c4c108ff12342c4446d982611b631e83a688d7125c611446986e6113e2278c1888cb306c232ca250a3d117e17b845f8a2e09f222ecf8d1f3d10667c68fa485130a2426d42959dd6131a139ceeb04e5097e12f8ed2852739a474142619cd23a22116ce3f1ca108a6114822c829b0534130c29303f711b40fdc46b03f711a40fdc26103f711940fdc1fb08bd07e60fc8c0a83f707ec22e428b87da11fa0fdc41903f70a540fdc14f051503560fd80d4850707ec141402583f60092271c1fb09c505360fd814c852707ec149446d83f611b2235c1fb08d511a60fd846884c307ec130446583f6119222fc1fb08bd11760fd845c883307ec20c429583f60a52145c1fb0515053e0fd814e89f32aac3b644f795561c7227acaab0dad13ce5c38b0489b32eac5a040fb89b203ea278c55b0ab10f4e2d585a8844317941e94025804a0882271c0251bb10a0e14184e281ab03546ea44e381aa376a0a7c0d5029d118e23190c4842b423c10a4335a11e138a198c335210d0c56198831489df0cc482640019fba0002270cfdd09c113b67ed84e089d73ec47e244d19f623f1a005c00b1f2d084e1098f968563134415844d789a2135a274cee31df5119e7718efc81673a4c059433f9d26119a007c00f1cf50a460078e78850b0a14148422184420cfa06ac0d51b75139e86490ce84b333cc12c433799e60cda199c33321090c5618a904e89cb0c5482442b5856a411a06ac0d51b45009606a802488c742d42314215a1320852271d09704290cd682d83348663402c19840019fe20002270cfef00010aee7f682ba89bf3fac15d42b99fd20ae226ecfe705710ade7f182b680173ddc00542139eea002a108cf710425083e7b68210841b3da4107414d829a083226dcf65041905360a68f6685633cfc15844d79e7a0ac2157cf3b055d135679c82ae855b3cdc15644d39e6a0ab2155cf3105550a4e269829285133cb4149414d829a0a22269c14d1e5d134678b84e2899f3c4c27244cd9e221392265cf0f09cd132678684e6898f3c2c27e44c59e1213f2236c46d09fd09ce78284fe829b0534139446d9e0e05360a68ee888d73bb40a6c14d1da111a60a68ed481673aa405944679d5602ca138cea504e109b6750826c84cf3a74133426188ce098212fce9904c105360a6825e88cf3a6c0a6c14d1d011196742814d829a399a22fce6b029b0534727445d9ca605360a68e3c8833053472042a59c3e0a9214bce1d052d0a5620c8294845b386414a414d829a08b220cc14d1c350a466fc8290867f37dc148428d9bea0a3219ecdf305190a2e19e828a845337bc145414d8452053219ecdf1045308a46e9414f8452375a012c14f00490a0e1418024845336e4114c2291b4107ee0fd8418857b434c15e433ba1aa0af212ccce104b10cde6718258842b117410ac21508bd0cd619a84c886670ccc2324335866a132a199c33309d90cd619b833a86670ccc19a4337a0c21332199d05f08cd0cc619884ce862b0c5426842b5856a13ba198c33d06610c5619b8332856b0ad418a433d867a40ba19bc33720590ad615a902a867b11ac19e433788d20cfa15ac2b5066d11ae80884d288d3403c26a42b5a01a11a2158c4dd09890abe26f84d6855b138426d42ab89ee13ca149c4f908d50a2627882899e5613d2139cf0309f502ce05984c684e30ad4274426d856213aa133c2af0a010986156850284bf11b412fce97055508b670b8292829b37b414440d5829a0352114c22904e505360a6822c8453097c138414d829a08a212fc26d04bf356c12fc26704bf347c130425984be096612c8cf68b9b127460c44338866308a23fc47f18150b6603382d8865b3014196450f8d26143a0f9c1f318190c263e58308894f1c2425344ad965a12b224cc6930931172e1f58c12870f0e1c60945c981221b3211cca270471171e067871a85931eac16445b98b72308a258c0050961170e4988c108b8325f460945bf92f6304a2dec92b18210fe61fc8c188b7716e461145b797d230922dacbe7184916c63c08c0a806300c4604402d805a3022111c2231819086e10d8c0c8b4f24bc60845a591ea303a2d1c8f3181d16863be8c0a8b3f2af460e459b958630722cbcabf1839095e1ed82568b2b280c60d4593800a2a322c8c2050f7d163e00186fa8b1b270460c41ff938e3062003c00715b902b60ff80ac87530ea460943af875e304a1d6c3ad1825162e4128c0c8b1316f4611457f8b82308a1d3c3a718250eae1d58c128af7207c606456f904e30322b1c81d181915864108c0c8abf1dfc605455d8ef6302a2aac66d181115463348c0882ff05fc6054479904630320c0c1811815060e0c18c0a885310a460d4207840e11e2216c42d1835153e55c8c1c806700cc604402b805630222a6c9c51831152e4df8c188a8f270c60c4545937a3062118c23d0461150e15085438a4609d2159c2b30a87229c60741159822045608a8543823224ba29ecc1d0a7b07f455c453b869614ee0ed82748a73307429ccbc90a732f5c561452d9826) (ReplayFast.packedGroup 6 0x13c606584f18ad613c62b984f1809a13c602784f18da213c660784f18da613c624484f18afe13c626384f1892a13c635784f187b613c604e84f184ae13c660c84f192ea13c661284f18b5a13c627885578daa155e20a85578aae1b5e0da86d788be1b5e17286d786ca189a36acc0d0dab06cc36ac3790dab0b9436a46d398461b4e20686d28dab1f1431346d3984a1b4e5c68c108da30ec4368c2350da3308c368c5090da33094368c40d0da315fc368c2df0da31074368c2db0da307742f046cf8c7e308a366cc0d0d9b241435d44ef971a13ba364c4bf18351b1e11a86c796420452360c2350d832c6c08a46bf8c0e169a35dc34d0d7719c461146b98d12151235bc3b918311ad625b86b5897a1432358c217025105ee25f817a8d5f126c234cc1d08d311a42a746a1913a2342347cc1d0d1f285c347ca9d0b3519e624a822e8c37302c30dc7110c37157430dc0910c371b1430dc2750c37186c1e441d38642074e44b88cc81f7074c07dc67906bd02b659380ad984a02b660880ad971a02b630e80ad81f602b6056868f86461a3e207868f91360e0207dcc2501f72e3407dc61d01f72dec34740f981f603e2151c2a30a0d19b60b2866d97aa19b65ed82ee8b2f30742cbc59f0b2f33542cb4627981a189e336858a871b15741c6c0df0abd059e60581678d86059e1e681678aba059e0b3862685470a8c1c6c6a1071b308c1c6c38d06551aae46686ab998223421c6cc13071b06a41c6c38d0d570e4c355c2f90d571aac60e46ad8aba1ab62af86ad81be1ab60b383ce8d57185c355cb7d0d571224355c49b0d570dcc2a746a998161aa636186a98e221572353c56b0d4f15b4353c5230d4f145c2ef42a398461a9a0a9c2eb02a717b40a9cb5b02a7054c15146a798321a9a195cc13065718fc19546a798261a9e31f86a7892a1a9e24486a796fa185a352c4430d4b14ac2b546a3a1161a8e2f09088822b142408a45e18bc2080a350c67118451a7e7ce869f991a3e6a34ecf870d3b0f2c7c4469b8f86235234ccdd10d331d846e744379cfe10de1188e7c822b06ac08ac115086f0e8c21bc1af03c503d66ce80f581ea367a056cc11015b3074056cc25015b2dec056c68f015b10dc175406580ca02b234acfcb0d2b323c7e4469385d6167a347cc250d1f3074347c7570d1f0dbc347c2eb0d1f0544347c40f0d1f2d6c2cd468b84563092343cc130d0f0a64343c63f074d1a1660d86858d921882340cf870d0326447c4467f95f619fe4c780068cfb307433ec2eb0cfb0f3c2cd465380ce194a33cccc91199065e0cb840e8bab17546084197832e0c4a23ac475181919de0a183ba8ceb2bdc33acafd03c508ee726823b8476392a339c2eb081d19c660986718c7e19c615083a68cdf0b94607466d996615ba23ac8fb08e919ae2848bca8cd33e8c7dc45fb8b0a17ea328c3370ca3194412c4667981a199e23c86679986158a332c3c30ccb31a40c34663830a198e62681808cc33034330c56f0cc3158c330cafd05c9190677786408cbf05ec60d465d892a306232dc6890cb7017432dcc190ca7125408f464f896a193e25d81be8c932e4c60841ab822a06aa222c7d3088b1f0c0f140ad888a02b2029c06500a5128e60684a380ba128e02d84a38946158a323c0910ab9191628681288c8714340924641898a0aaa31bcb8d1795188660d86219436188229dc08b0a7518d63ec8c088c6708240e144578cf630a20eac1d508ad18c64c6850a8893019c224c31b023d018e224806380c602b2317cb8d179918b6821862d954641121d7c2eb06250eae60983ab875e0eae63f83aa8c570c442de4235846a3092311c7fd0c450b7616e84ae8c53136c60c44099f9610262048fc8892312442fd46278e02189e38981c28403306c100c2010c4f187c313cc8b07b9189632683e681c7059c07146238ff2078a310c9890a3d187e60d861f8852187e1f2861f8766080230ecb8d1795186e2998c1a840303b4100c0e90403080428646198e22302230bc5091795185604886158d8a18561de8c1a8c270324309c4a3119518460928611988a04a2029c053184d0c2e382830a8c1f2c6c307cb2705c918367c3860d87723e22305c3b70c17023c0154609984a18266078609982218265c68609862618261758609914a1826077843a861b0c34304c7091815181e41f8607907a078a301c44b06fd17ee1d982068bef30742fbc2eb0b2d17b660e85ed85d6165a2f5cc190bd7110c1c8443f987210fe0ec843e8bd3346c2f4c0691a39179e84585e784064222176cfcb05db3f24176c2ed0bcf273461445e59c9a17960fa8e4a8bc707342f1c1d30bc7073c2f1c8cb0bc71c3460442eb952e0baa2f0c20506f1177e04e81ca85db3f2c176c9d91f91044e1c0841c821b044c086c10d0b4d038e07182ec84bb302412ec25d0bbf32b42aa41b18362152a27fc09109fd1776101840e8bb716641e845d9a11617661bc90888baf0de42b945d18122174604985d1811617422eac1e30bab226c2eac82d0b4d174e0e682748ba3107c2e8c989183516ae59c8bce8b53073416d455ba116156e5a79088813f303404fc29d013f09f404fc09f04450f1e1e38326877f0efc19341ef8702103a0f2c1e503df07bc0e5455985320ec2281cc1109df08c42d344ed9f5a13b67d484ed89da13be7e084ef9f7a)) (q (ReplayFast.packedGroup 6 0x262435c43a5846a0e961d286d18b4a1b4619186d182c20dba367c9530d9f24ec1d446cd98161b361b785b08d8f304c363c9050b9519de605867782fe19de33b86648d77303435dc05f04351abe04782248d2f20c434bc82b18511a560468695897e0f0a01dc03b00a50c0605783008d0317b4612466f812219be36582748b2b1a14604416382c61652159c1c1056707440e54291930a142a142cb95179108ce1598c10801f0044007c291001f3994007ce63001f003c119ce4b046731d4726402580d6009601282339bd608ce6f4823384660a12330cfdf0cc31a547f0465da04e197632e86619832198623590288cbb409c32ec49d20511836841860d85f24202008c0110bd338e42f4c3651c7501ae68e806b80d617a660c85e98bd21836606860d8d2e346a035cd1d00d701ac68d400f9cba003a142c4e305090e8e30683a38d0230620c8c193032306441d1464b892a0f42322cc0d0c8b12b4322c60f0c8b0d942b04437886e3042313c93b130514ee1438c24893710742bf4039854200e21e0cf8707830f047c4440d892a16ea19bc337081b192c12c41d787ba075e6458428807300e40ebc1d7081b103424dcb2f09370d3424dc3a709370ec424dc34d09372cb424dcb27093711dc24dc53b0937303424dcc090937242c24dc6830937220c24d45af983a16be3d385ac801b0034613452f82360972206c1d7081b00e4206c34d081b308c206c671081b14bc206cc1d081b1e9c206c509081b10342d7c5290b5b11a42b5452994f616ea16fcdd105bf1d946e741d78c7e308a0c5c0f1031703dc191405185d601460cb81e280730d3401cc18b007311dc01cc047007314a401cc5ad0073308c01cc18b007315cc01cc34d00730ec401cc57d007315fc01ccc250073014401cc2350073032c01ccbbb00732ccc01ccb390073107401ccc1b0073178401cc03903af075c16fc2df05b501461a680518316014623b8051808e01462948051869a01460c58051839a014613e805180a216be60d85af8b5a16be1d885af846a16be06585af984616be2be85af85b616be2b985af990216be60885af977616be59885af8b4e16be30385af82e216be2bf841c8b5b18f402344f189e23042023c34d008f308c023c63f008f011c2d6cb330b5b2ce42d6cc1b0b5903e661180f9898203e624683d08073307401cc3b1007315cc01cc04d007308d401cc0f9007315fc01cc4c7007307f401cc09d0073095c01cc66300730f4c01cc0390b5f0e141c145ad876216b611a85ad984616b628485ad984a16b660885ad979616b620685ad886616b645b85ad85e613c618885a6808f0d34023c18b008f308c023c63f008f0ec4023c235008f011c278c0cb09e30734278c4ad09e314bc278c27509e315cc278c09309e30b0c278cc1b09e31b44278cb1f09e33044278c4f10b5b2e3461244f1984613c65e584f1881a13c62bf84f1916e13c61ed84f1883a13c60d585a288ef0734256442b8c46168a07ccc2301f3122407cc6af0ad501460e684a8808f1aec023c96f008f062c023c0cb008f0d34023c04700a32cb4028cb3d00a32ce4028cc1b00a310ac028c3b100a30d9c028cc1900a3308c028c56b00a315cc028c6af00a3112c028c46900a311dc028c12500a3047c028c48900a30f44028c59f00a33074028c05101f3103407cc4c101f3027407cc2f501f3059407ccc0f01f3095c07cc3cf01f316bc07cc00301f31cbc07c442b8c7e308a023c6bb008f25bc023c18b008f032c023c34d008f0734023c4ad008f14bc023c42b008f09d4023c087008f0204023c4f1008f0ec4023c0470b5b308c2d6c56b0b5b15cc2d6c6af0b5b013c2d6c4770b5b047c2d6c051184d13c631f8c2285973034165c58b0597158c165c2e505970174165c645181d062e1a6818b9846062e0c582cb8c7e0b2e1d882cb981a0b2e35d82cb90ea0b2e59682cb96420b2e59e82cb96720b2e60d82cb89e20b2e29b82cb8b5a0b2e2b582cb88860b2e60c82cb8c4e0b2e57c82ca8b5b30342d6c8750b5b1f2c2c54537966614de59085378d8e19ba278c9051819062e611818b981a062e35d818b8196062e1a6818b89e2062e31d818b8afa062e29b818b8a76062e604818b8cb6062e2d6818b83161976441865d83c219762b185579602155e32e848889372c6c24dc4ad09370d942ab418b8d76062e278818b8a6e062e611818b8b5a062e065818b981a062e29d818b9812062e32d818b8612062e330818b8316126e2b1849b92ea126a360c0030d832a3c1e7449b8a6e126e611849b8afa126e31d849b89361222330c6bb0cc313c4330c5370cc30d34330cc230cc318ec330c3b10cc316b4330c53b0cc33024330c2350cc315f4330c0cb0cc32eec330c56b0cc315cc330c4890cc315fc330c6af0cc31b44330c4950cc31074330c9750cc3303c330cc190cc31b54612449b8936198624a86618a9e198660c866185c215aa2d6c905181913c661184f1981a13c635d84f1819613c61a684f18d9a13c636784f1876213c627885ad910616b659785ad964e16b658d85ad895a16b629d85ad86ca16b660485ad8cb6155e33085578ade155e3608c0e89e313c42abc18f0aaf2f2c2abcc110aaf2e3461244f18a5e13c629d84f1981213c61a684f18d7613c636684f18d9e13c61d884f1846a13c661184f1981a) (ReplayFast.packedGroup 6 0xf2e1e58c08862b39fc18ac8351cf9069680381a5862a069627281a486630cc47ce43a38af60e8e65f8560808f2cb4023cb3d008f3034023c047074710a4611433193523e6a0ecc23503b325841d44047808e076631f8c2283a7067c01c4047983a011e02381d397ee30920e2c69d038b0e8c60441a5a0ae0cc2023c047184506463d083a8808f2ce4023cc1b008f3074023c443008f3064023c1d3008f0714023caad008f1bc4023c3db008f011c0c8c23503230c4c0c8cc2503232e3460840479672011e60d80478886011e60c8047838a011e24e8047981a011e60e80478b76011e5be804783a6011e53b8047834a011e0c88047981e011e15380478752011e1d880478f42011e2ff80479816011e02381d98baa30420e2cb39038b306c0e2cc1d038b074c0e2c1a5038b06440e2cc0f038b112c0e2cc0d038b0a9c0e2c1c503b30ea40ecc6ef03b325bc0ecc96703b3302c0ecc03903b330440ecc89303b317540eccbb703b32df40eccb7b03b310c40ecc59b03b315fc0ecc0e303b30f6c21d41c5983a07160e981c5834a071660681c5854e07160c881c5981e071621f81c5838a076660581d983b21a1e5be868798221a1e2ea868786a21a1a356cc250d5b2e341d745d5981a17564b785d5861e126e3ee849b8fb2126e252821a8917016424541d9981a076660881d9846a076659e81d9965a076615381d98ae6076659981d9964207662bf81d9984a07665c681d9883a07660b885d4838b08d40e2c1d3038b2cf40e2cb2d038b30340e2c2a7038b15cc0e2c191038b303c0e2cc1d038b2ccc0e2cb21038b07f40e2cc11038b1bd40e2c1c503b32edc0ecc5d503b315fc0ecc1710839071644981c5981a071635681c59812071602c81c58a0a07160ec81c5838a126e612849b8406126e5c6849a8deb2df437ac5ff0deb187461246ad8fb21ab638888cc887f303421fc2a7087f307421fc1d3087f069421fc039087f302c21fc34b03f9074e60681d38322074e59c81d39836074e22181d39832074e22581d383a610fe605843f8a9e10fe378843f967a10fe596843f854e10fe2b9843f981e10fe0cf843f807210fe24e843f8b7610fe5be843f887e1ab611a86ad96661ab66088649984a19265be8649971a192631b8649883a19262bc85e0887f192421fc8f9087f304421fc307087f24d421fc8511305074e59c81d39836074e22181d39832074e22581d38a9e074e24e81d38b76074e5be81d3984a074e59c81d39836074e22181d39832074e60e81d38896074e2a781d394de074e1f681d38b2e074e0c881d3981e074e60681d3854e074e23881d385d6074e0e9843f833e10fe01c843f864210fe44b843f919a10fe3ee843f8fb210fe3698c0883a730340e9c6ad03a7059c0e9c85903a730240e9c1d503a5064659c81919836064660e81918886064660c8191889606460c8843f887e1bd661286f58dea1bde2a786f787da1bde23886f794de1bde1bb8c108deb2cb437acc0d0deb0a9c37acc230deb18fc37ac1910deb302c37ac43f0deb309437acc1d0deb2cf437ac5730deb2ccc37acb210deb069437ac1fd0deb304437acb8d0deb1b3c37ac6f30deb10cc37ac1710ba91bce2ff86f396fa2f2a378c49d07a110fe60e843f97ee30920c8cc1d0323064421fcbf71849064659e8191965a06466068191854e064661181918c7e06462b981919672064660d8191983a06462218191983206462258191966606465908191832210fe5db843f96fa10fe2bf843f8b7610fe1ed843f893a10fe612843f8a9e10fe0d2843f982210fe367843f887e10520c8c1910a1110fe0b885d48323064421fc355179506460cf8191967a06465968191981a064615381919846064631f81918ae6064659c81919836064622181919832064622581919666064659081918762064611a8191984a06462ea819185e606460c8843f886610fe20a843f883a10fe0d6843f87a210fe24e843f8a9610fe0ff843f80d210fe654843f8a0a10fe604843f887e1bc604686f187961bc605586f187ba1bc62fe8bca8ddf3074377c7a10a9d14f629e86ef8c7a2f2a216cecd085b3b3c216c89f182110a615384298c7e15aa1ffc3ff085310a4216c42d0ddf0244377c41f0ddf264460441bb832e06ee0dd840e8cbb286c32e46ed97ee3092375caff0dd72de400346e9981e1ba644985a48c930eb4324cc6b075104565e48115978a0456324811596f20452373c08b0dcf3024373c7d10ba11b9660886e591260b12371c5870dc715f45e246e1944e307232ec5251835183649d8c248bd3023c604430185f215aa020c0410601058e0b1859a89db016c069433f944e30720fdcb8d06250536306814d8cba13b2035c5e900d701ac0a640b38bd202ce03581fa801f003c05942a5801e0cfa06ac06b01a90a0e0358282829f01ac0a74025804a0a92271c06b09c50c5632e8314845b17a411643318c1a0cc2199c60d0665139632e84e4856b197415a46df8bd2390a36ec5e91c8900460088e5e822b08d408ac2e5022b0454607434791f60d1e44983468db722b436dc91d17951b6634486d98d1a141236bcc1b0daf1b143104497892e173218ec31d18391b5659686d5965e09d22c3c58718451b4e60686d380b2141202ec05d0da701a460646d185d61b460e186d1973a0c4a35ccc190d73)))) (q (q (q (ReplayFast.packedGroup 6 0x9e03c8027804e12062408683984a0fea2c2c03705b5120665e84818c7e092a013cc23004f01e4013c7a1004f009c240ccbd09030684240c96309033094240cc23090317cc240c1310903302c240c0cb09033044240c6fb09032e34240c22b09032cec240cb3909031a0c240cc090903035c240c25d09030174240c6490903161428240d78316035e08d80d785d606ea03cc63f1825009e0d080279846009e3d38027997a009e3d080279816009e06580278786009e048802780f2009e4b18027984a009e2638027818a009e249802781ae009e08f802780ba009e0138481883e12064cb8c08818b0314240c269182101e6611807980f2120631f824a80f3309403cc93b1821008602e80218dbe008603c80218042047a03cc05d00f31b7c03cc11f00f301e424044c18cc6008a250c4c109431234250468780ce1a1e3438c188d0704c4341469582621a5633786958d8a1a560ed8c088d0f0174343c0590d0f104420f468386821a0e0ed82748cf3016433cc411095519ae29a8c1a804704a4011c07700450c6e060831a8cc70164331c05d0ac5186e354861a8023004473b41a9802239d2012c0250db906860d081a9981606a63d181a98352304a32dc7170d0d19463688c248a6f14dc02340fb839a03ea05cc0b91811192e3bd8c0a86d301641b445fb8e02302a1d1c0cb07450aa634a8c0a80c70aa4031448f891e17ea251c06709451926341865a82f70d740bd46158cf2308a2e7c6c30c2905863e986ea81af035c0b045a58cc6302a27fc36509fd14f63288c0888f7173c30241d991362332028c5a500a3304c028c05103b3306c0ecc1d908f711ec29ec5270a7b18f429ecc1d0a7b304c29ec2a10a7b2dec29ec7170a7b0eb429ec2350a7b142429ecc110a7b2f3c29ecb310a7b192429ec50b0a7b27c429e464994de192661186499832192632586498ae61926324854488f7306c23dc1d908f72dec23dc47b0a1107660ec8c1c8b4b01442d2cc1d0b4b0a8c0eccbf71849014602881d983b2169660e85a587b216965bd85a58cd616965fb8c2487132cac5e241d983b20e2660d838980a20e2660e83898e2e0e261b283898712169660985a5920e169648285a5981a16960e785a5981216961b485a58e0216964c985a582d616960b985a5823e16965bd85a594e6142a1c4cc7307131c5c1c4c36507130d4c1c4c35107130e242d2cc110b4b2dec2d2c8cd0b4b1b6c2d2cbf71849076602881d998e6076638b81d986ca07665bd88ca80a331cc028c36500a3306c028c05103b316940ecc1d9183909a65c6832284b70bec2c441d9982207660a281d98282076644e81d98eae076661181d983b2096e1bb825b8e2a096e1a8825b9812096e609825b839e096e4828c0c83b3096c0ecc7a103b31e940eccc1303b318fc0ecc1d904d30c8c284405198e6014612d805186ca014660d805184d2014660e80518f4201463d2805187b20146609805198220146028872598461c9631f87258a121c960ec8725984a1c965fb87258c6e1c963798725915a1c962a2872586461c9660c87258ebe1c8e50d867c80a31e94028c7a100a30144391cc230e47304c391c63f0751014660880518f4201466098051846a014639180518e4a0146465805191aa01465bc80519136014628480518a0e01466128051963e0142392c76f0e4b1c94393c8b30c2d1c9611a872586461422391cbf718491c8610e872185f60f4202bcfb900af3eec02bc0571f690da602e836980ce0da61b48c188e3f162438fc2fb06c109a61348c1c8e3b2cac38ecbf517911c6e5be84a08d8f304c363cbf90d8d09a6134871b97ee3092134c71b04d3306c134c2690e3b288c2cf42698e3a09a660682698e3609a62cf8269983609a6512826984b609a6134871f98461c7e2b5871f8c7e1c7e612871f8d8e304238ec71b0e3b306c38ec1cf0e3b302438ec7010e3b1c5438ec16b0e3b05cc38ec3510e3b304438ecc130e3b1d7c38ecc050e3b1c7438fcc190e3f286c38fc3cf15891c76609871d984a1c762e5871d920e1c763298c228e370bac612470b8e16304a38ac7110e2b1b143c346eb96621bae4c386ea8e17220c383c905057d1c0638886fd8d8a157231ac1cf1811169638185a591aa169644e8c1088b7071422dc45b18351636513858d9896163625684ae8b0b073460644b19136078a0eac1d518191176098845d854e0afa03bc11f00ef01dc0944161892605862c2820681bb058406ec0dd0b490e8e06783a381920e8e31a88ca849b0e8c6064033987200ca02bcfb300af1a7c22e402d8b1a00b6669854a80573024015c24d005700ac016c02d00af015c258c013184d101e06f8406815704e407f40a9815202ae05584b085770aec37ec1a50dfb401415cc4dd05730ae437ec6611f9d036660580d986ae036237dcc110df72e342d344979846125e24b85ba85c714ac17142ff98360bfe4c482fe8047008c0df46f98c96308a0cac1a3032b06b420a418d832a06360c681e28a8b308c2a2c495091105862d1816182c2169205bc545016f02dc0ff46f798161bde3d0855c8deb143437ac31b02411b7e02e812080eb16ec03ac0750afd1a7621880388d0f3074343c7030d0f1e842f645d596fa15fa225c69918210cce82a83338666423214bc2970dbd10fe6028c1c88633074218cbf71849) (ReplayFast.packedGroup 6 0x1b46150846c8d1b0244346c6cb06891a0e2208c268c33149c2b945df8cba0dca2e8c89d11ad173e60685cf853a136a01dc611007700ec08f45a980b2047a160c19f0581106e20d81ea8b2b1c442cac0591811161e04885878126161e04785879816161e30c86f68a0314042df4585980a2f22016c02d183113064898c10889f0164227c067089d1246365855c889f165460c42e185c2113a1e9c0930779075e0338122816329ec60e40a79836029e05380b18162075a1c2c3d3070910ae15083bc884f3094213c313084f33742da442196fa232a20dc0090c45100e2018c1c87ff13c41ffcb49083905de0488176822b307408ac54f022b19742d640f1822a03c660680f1804203c646480f1918e03c646080f196f603c60e680f181e20ffa20bcc05057d0ffe60e83ff980a0ffe60883ff86960ffe2e58c2481e303c41ffcc0d07ff30741ffcc0508b903c660680f1882e03c660c80f187fe03c624e80f1843603c602c80f187ce03c660e80f1980a03c63c380f181e2106e2f68c24882f303420bc06704350ffe60683ff8a0a0ffe02c83ff8b9e30221b5c42b181d04562c38115822a16ea1a0c13106830a6415f417782ee157208ac8c1022b008408acc1d022b04541a0c63f068330941a0c5cb182104565ff8c248043008408ac11506831e8460e42079f6a081e34f8fb2822b0454103cc23040f18fc609402786823042010cc0b00430d5c010cc0b00430454010c0270043306c010c1a10043308c010c8c90043231c010c8b70043161c010c63f0043304c010cc2500433074010c7a70043032c010c5a50043131c010c23f00430f0c010c36b00430154010c4930043081c010c49100431624010c4170043106c010c42100433064010c02107fd0dae605836b8b4a0dae11f836b8a02031211fc4b5047f12ec1b541438262050e43e81439106050e60681438126174a09ccb8b179104562d481158342045608a8139982604e615083a6822b231c08ac1a1022b009c08acc1b022b08fc08ac139022b16a408ac587022b230408ac8b7022b2de408ac143022b307408acc0b022b024c08ac7a7022b32f408ac0cb022b169408ac3c3022b12d408ac4bb022b008c08ac05d02290ba62a28c18822b302c08ac093022b0f0c08ac4bf022b169408ac427022b0ba408ac2a10229109e03a8427839a109e2c2864e822b303408ac2e9022b15bc08ac1150761050e0d081438262050e1d381439816050e60d81438982050e29581438126050e0a1842784ea109e13c8427981a109e0e3842783ba109e441842689830684260c13109830e9c260cc1b0983258c260c57f09830f6c260c4c1182116a611f85a986ae302a260cc2509830e84260c6fb09830bcc1884481982212060bc8481972613c2239cc1108e73094239c3a108e71bec239cb57062104e60c78139847e04e66058139804e04e60d08139918e04e645b8139918204e62c38139977a04e65db8139807204e61ab8139982604e617c8139983604e609c847388e6120624084c1849613063068c108903258c240c8470b4d11ce6058473812611ce1748473826211ce1de847384f211ce0e3847383ba109e2bf84278ae6109e17b85de85d3304c174c24b05d318346084143853a050e0e683bc8273302c09cc1a102732da409ccb6f02732c6c09ccc1d0273024c09cc7a70273032c09cc3c3027312d409cc4bb02730b2c09cc29d08ed01be605806f827201be0a1806f8c9e01be0df806f80de0f0a11fcc23047f08fc174cc1d05d30684174c7a10ce108fe1a5823f982608fe3d08c1c806f304401bcb9508e5009e0138037806e08fe1a58c12806f00dc60e40bb971a309201bc027006f1e8401bc3571815009e2c380279182009e45b8027918e009e464802796f6009e5bc8027804e00de0d08037806e02ee60980bb85420e9a01bc0370177307405dc5870177230405dc8b70177231c05dc8c901772dec05dcb790177009c05dc1a101771e8405dccbd01771e5c05dc7a9017708fc05dcc0f0177302c05dc0cb0177308c05dcc090177307405dc5bb017701d405dc4930177125405dcc190177286c05dc49d0177166c05dc0bb05d31924174c68d05d33034174c1cd05d30a7410d40bb981202ee60c80bb931202ee05c80bb981602ee12e80bb8ba202ee20f80bb8a9a02ee05d82e9830a0ba61e182e982b20ba609782e998520ba603d82e9927e0ba60df82e98dca109a11fcc1d047f1e8411fcc0b047f1e9c11fc0cb047f308c11fccbd047f00dc11fcc09047f161c11fc8c1047f22dc11fc8c7047f232411fcb7b047f2de411fc027047f068411fc23f05d31204174cc1905d3286c174c4c105d3124c174c49d05d3166c174c57f05d33094174c2eb05d3000c174c1bf05d30ba42d4c5d10b5306142d4c07b07850ba632482e98d1a0ba660682e982520ba617485a88983161c2dc44819846120624a85b886d706fc1b5cc1106d704e41a0cb8d068324ec1914037983a00de2c38037918200de45b8037918e00de464803796f600de5bc8037804e00de0d0803786d600de01b83418ce2308a06cc93b0d5901e60988078806f076c01bc1a1006f308c01bc7a1006f0d0401bc0d9006f061401bc07b006f0b6c01bc037090316ec240c07507c501b603d806d8cc601b6260806d80da047a03cc87503a9009e60e80279846)) (q (ReplayFast.packedGroup 6 0xec2209cc0d0827158c209c56f0827046433a43d397162f2a1b8c37118250c363d3830c86e31e9c1b84293882e304a12fc25f182509ce6088273996e09ca144c51d051314cc27e4273982609ce60e82738f4e09ce24e8c2484bf2fe4192414f8526053e106814f84be053e3ac814f84e6053e7d4814f8512053a186cbff0c4d02c6058830d833e0c361e9830d88260c36058830d86aa0c321e9c0b107a70a841e94601984a18065fb86ac87a702c41e9c19f07a7104c1e9c0b107a70d541e9c46d07a7104c1e9c5fd07a718041e9cc1d07a70f4c3bbc0b10eef18f43bbcc050eef14a42d7477582620afa0a7cfc3029f10640a7cfbf029f015c0a7cfd9029f00040a740b1982602c661280b197f202c620980b187a602c665b80b18e1e02c637f80b1983a02c63d380b185d602c62f680b1857e02c62cf80b181621dd6098877585c21dd661187758c721dd62dc87758bf215aa0d7c43b035f06bc374477198221dc6609877192761dc637d877184961dc641e8771826209ea3b7c20f0d25116673f84598c0e39f21e0cc1907833ecc1e0c4590781105e3d384168c83099c320c20d0c831d6c320476d9ba21db60558dce87833ef41e0476984ce1d6a2a3c1ad0a8d1d9e5fc8767971a2f2a3b1c20d0eb117de60685f7844617de61c821c8827104c2fb475d85563c9a2fbcc1d0bef2fdc61244139846104e3ae84139826104e1a884138eba104e20985f7834219c2209c75d0827304c209c6ff08271c3c209ccb708270f4c209c5f70827104c612476185ca03723aec3d30ebb30743aec7a70ebb1bfc3aec70f0ebb32dc3aec5f70ebb1d743b0cc2508270a84209475d87a61d7660e875d8f4e1d7637f875d8e1e1d7665b875d8bee1d7615f875d82621d762098c248ea7022c13a4413983a104e175841388261d4e2cf875397921d4e17083008bef30742fbc5f70ea73014339cc230ce718fc60945f7983a17de61185f78c7e17de60985f7984a17de3d385f787d63042209cc1d08272e2c209c4130bed13a60ef84e9840613a63398c24816f02dc614442d972a2f1a0e2c90f11a5015e0e28056852f1d4c14b406b885a01ae3a9806a84531d4c1144419838a1062109c1c50425097e216825e801f003c274c42d09d1119e2168467801e119a3adc42d1dad1d660e28f908e8f1d1c801401180223a3a3aac0111d211d0e2168eda8e7f10b476f4693838a3e4a26ec1c51f29133e3a3900489971d1c8034025804a3962243cb7d090f15f446943159f7a0c567d183159fb20c5222dc13108b7220c10d444b839e086a223c59f088f0fb4223c16503851096595858487a730741e9ca2307a71c3c1e9c6ff07a730041e9cc2507a70bac1e9c1a507a71cfc2cd4207888e30320d2cc1d034b2fec349414d8e8e05367d6814d9f5205367e1814d9fae053626f814d800205360d2814d829a081e8028207840e137219bc2a7066f18fc2b94295890e3032059cc1d01674144059c62d029d002e007800b804a002e008800b838a002e3a9800b885a002e747800b84e2002e76f800b9dee002e271800b867a002e14b800b9cb6002e738800b9d16002e136800b9db6002e779800b899e002e26a800b8422002e7ca800b9caa002e736800b9d0e002e133800b9dae002e777800b8996002e269800b841e002e7c9800b8666002e274800b89ae002e00580b389d602ce60480b381aa02ce11480b3845a02ce14980b384be02ce14a80b3855602ce10680b39f2202ce7d480b39f7a02ce7ec80b3800202ce0a780b39f7202ce7d180b3883202ce22c80b3851202ce19b80b287833e8c18acfb9029f1d1c0a742bb812609e2152c357054b07341e942598f4209666038982829f3f5415d40ff965a03fe6008bc881fb03f4607402f829e00be06a802f84b200be6e8802f9b9e00be225802f805e03fe07f8c0a835325a43a1400f8022003e152800f9822003e00781a9862a3a52008c025002300440d4ce5903530f040d4cc0f035306a4212c5e51cc50f0601283c180220f0672c83c183520f062128e64838b116c0e2cc19038b07141e0c3c118350a9674782a487d70fac6094025804a1d4e70a87538342384a3a7c7cb060d104e53481c28783104c1e0c3c11811182e3058c088d3f023c2154269982209a64a782688c8b2c84272cb93179111be3e1846e86673eb4199cfc106673f0c199cfb306671a7c7d342b589ca0ad615a8333a0ae0cca307cc0d0c1f183c322c6450e9f04c42bd474d83722f223a5cc1d0e9729dc18e42d3981a0b4e58082d390f20b4e3e582d28bcf2de42f3c7df0cfd12464c4851e879726441e540978922302a041c0970107020c2f3c4e70bcf118c2f3c5e706691d1e800874785c23ffa3a1c23507511d061d3874187621d0643a8741846a260a39ec3530e7b18dc608473b87b60f4239cc6a918111cde50d8c188e6b26840f1473396fa1cce2be8bc48e630b8421441fb984a07ee4a781fa8e5f0b84397c2a10e5f14ac2b5466b8d8a19aa396ca2718311cae1ed857e8617302c185c0cf061506d65e281b5836a2f2a2e8c7d10ba31c142e847298042260a26ecfa309bb1374394cfbf1fa51276609849d97f2172a1a1c49d06851c9e6028bc48e4b21f44c1471597fe3092380c8f9061d1bae61186eb892a0f4236fc49118151b762be8c228db7288c2a746d19826) (ReplayFast.packedGroup 6 0xd8409ccc71043d037e05880df803a037e60680df819e037e06f8139833e04e60ce8139833204e66098139983a04e609c83b391f20ece61183b3981e0ece3bb83b380ce0ece24a83b382460ece07983b381ca0ece1d9840b9656102e60d840b8b0e102e32780ec876704e41d9c8bd178903b660d80ed81da0ece61183b3981a0ece24a83b380ce0ece3bd83b3851e0ece63883b3843e0ece17d83b38b120ece29983b384020ece30f83b38766102e2c0840b887a102e1ee840b88160fd2299c5330efb14741fa477b98361dee076877b981a1dee033877b86c21dee23b877b83da1dee28e877b84021dee30f877b87661dee21e877b87ba102e2058c268eef02c43bbc5690eef037c3bbc1390eef30643bbc8bd0eef2f2c3bbc0b10eef30743bbc1a10eef30343bbc5970eef100c3bbc1650eef0f3c3bbc7050eef30243bbc0590eef073c10d4477981a11de1b08477843611de0e883f4858b0d5c23b426997b6165a09cc0df0273067c09cc1a10273304409cc5cb1849037e61180df81be04e645e8139984a04e631b8c1081bf309406fc0df027318dc60840df8c7e037e60e80df984a037e06f8139981e04e609c8269982609a613482c592763042134c0cf04d30074134cc0d04d3194c134cc1904d30ed4134cc1304d302c4134cb2b04d3306c134c58704d3289c134c8b304d3052c134c24b04d304c4134c269058b3024162c705058b0bac162c67d058b166c162c005058b0d0c162c643058b12ec162c2c5030504e609c8777819e1dde00e8777981a1dde329877798321dde0588777944e1dde0a587778eee1dee098877b84d21dee604877b8e0a19f23bbc24b0eef052c3bbc01d0eef04e43bbc0cf0eef194c3bbcc190eef2f243bbc67d0eef2f6c3bbc7050eef166c3bbcc090eef0d0c2d440df81be1dde609877786a20a8a06fc63f01bf037c60e471f944e1c7e2d2871f830a1c3e60d870f965612ba005cfb300173064005cdb700173994005cc0d001703d4005c5e5001509a6606826980b209a60e7821a81bf02c406fcc2501bf250c06fc24b01bf2dbc06fcb6501bf2f1406fcc2501bf052c06fc8b301bf18cc06fc0df04d118ce612863385d618ca058cc0d01630a7405846ad8c221ab60728448816302c4356c639184502c60588c22845b0b8422340b1845a02c60cf80b181621ab661286ad8d5a1c3e31b8c108e1b304c386c9430e1b23e42e046ad984a1ab660686ad803a1ab60cf86ad81621ab660986ad83421ab606786ad96fa1ab645e86ad8b821ab64a186ad981e1ab6356870d98321c36033870d892a1c3638f81d68d5b0074356c19f0d5b304c356cc250d5b250c356cc0f0d5b052c356cb7d0d5b3034356c1a10d5b033c356c6ad0e1b0d0c386c5890e1b1bcc386c7050e1b302437fc0590dff17dc37fc2fb02451bce60e86f385d6165a356c1a10d5b3094356c14b0d5b1ab4379cc090de71c142f646ad981a1ab602c86ad839e086a23fc59d08fd08b660e822d845a1ab631c8c228d33226c0dd43b58ef20ed2116c22d0d3302c426cc63f184508b611684d9984a136645e84d98c6e3042116cc23045b3094116c0cf045b0074116cc0d045b194c116cc19045b18fc116cc13045b1364116c149045b0d0c116ca67045b16a4116cc09045b1c14116c135045b2df4116c8b3045b162411644d989b21a66606869980b21a660e7821a89b3309426ccc0909b31c1426cc71909b30bac26cc4d90b3515c6067857196fa15c645985718b1215c60138571892615c605585718126060a26ccc2509b318fc26ccc1309b313642b8c93b1821136606784d9803a136660684d98ca6136660c84d99452136650d84d985c2136660484d98e0a136661284d98e32136617584d98c7e136612584d9982213665c684d98c6e136611584d9881e136617c84d9984a13662b884d996ae13665a984d9824e136645984d996f2136660884d98df6136611584d98622136644784d9967e136626c88908c4f0f6c313cbd30c4f1bcc2c44609984a18265fb8609981e182637286098c4e1822319cc250c67103c319c5b70c672e2c313cb81038512464c4849182c60f4e2a683c582b2070a1dac703076b1c5c18fc2eb0b2d0aa62488c1a851b3034146cc19051b04f4146c067051b0ed418142738b5209ce02c82738926008a116cc25045b0f6c116cc11045b009c116c60d0453037c356413d983204f603385ea826b0f4c0e140b1982602c66028c1c80670a5c019c33d00670a34019cdeb00671a6406a402b845208b200ecc23003b00ac00ec01d00671c34019c709006702c4019c033026b306c09ac0cf026b302409ac19f055100ae00e802b833e00ae386802b8e1200ae058802b806600ae612802b819e00ae60d802b981200ae046802b878600ae01585a480670d4400e402b816200ae60d802b897600ae015803384e600ce00e8033846a00ce38780338dfe00ce6088033971a00ce31b8033916600ce1918033858a00ce31980aa80573074015cbf71849007600e802b84e600ae609802b87e600ae65b802b8b8200ae3d38c1c803b304c00ecc051839006e1e2831e80273024009c08d0027006c009c01d002704f4009c013005704d4015c1bf00570f14015c0330055105e1498c1c87bf2e4c1ef4273882e09ca209c41311a5105e1a884178c7e105e1508417833e))) (q (q (ReplayFast.packedGroup 6 0x24428f465f830a197e03683c2858f2f14163c2c7179d196e37783c2858f0b1c30244a38946047a185c30b0d4118c659586318c6212b2320ccaf11a118c61af865e8c5f17f45e24627912e070a129cc1b04a70f0c129c09104a7022c129c4110a3d01c604d807180e2094a312c08b0c4b3024312c0910c41151e24f826685a32e34168429597ea18ba0bccc0d02f32c0414a40fd983203f60bc80fd95f203f62a380fc8c130be42b945e7943a1ae215ec25f1849020e04182bc89cf139c15e4575971a15d649d8312849f15d4127cc7d0ad909161278245848a15aa2e6c523064d0cee17c833b96560cee22f809e801b088c006c21b001b012c00642bd857a0cee044833a8b8f2e545e343159f4e0c522c3c46b09c511ee28d847a899f183426744a18942308a2c2c7a10785160660985818f4217022b8c3f506911586170836c8aa30c7460d42059832081657a82048a5f289c39740a79836029e053852f8a3a09e2289c4950b75071e0e3851383ba138227bc7a10b7d13ce36d8c1a814b0294181428d85e20a3660c828d892a0a361b3828d8a2a0a32274c31d1831138e170854e88d711ac2e644e1840618ca26fc2f90b0909c63aa8270804b0094738427184e21cfa136c26d0e8506066058181815606021d2c3a51821137638f8c0a822b100c08a42d9998e0b62134cbd104d10ed61da8c1c80332fe432d40138032004a247c48f1825135e460872889031c1c609430b8e060c2a0bac175090111461708450877f0be459f429f96fa0a7a06dc4bb01b5067629183be80c70674031411b8236302a267c77b1825132e59385e6835302240d444c796fa16ea0bdc17b181509565be8254828730340a1c1cd02870d5c0a1448f926a092a242c089090b2e345e44449812608fe2d2823f847e0f0a20fc22b184907be17581ee821b3044086cb8d021b1bec086c219021b04340c7414d9cda053220ccb8b17910cf626f84ca8423084426e410d821a14ba18cc74b1835036e06d848e857321f418642b780aa0ade03382b78d5a0ade05f86f4856b29bc318400189c2000600082b58cc23f5a14bcc1b052f3f842c041ab913a30420a6c1ab0299087e62d821e80c30d0c2a7405580aa01860308297819a1122133c625181102263398c2480af106402bc05701133efc044cfd501133f3c044c2b901130adc044c4cf01131d1c15a40638112018a11dcc13047723e418c42178d86107a107c18b07cd08363d0820d8d861e1a102c5131831004600e8010829f30440a7cf27029f11640a7c2ab029d06ae3ac81ab9d0e19020c7cb1f031f2cc40f1416d8e4630720a5cc13029721d41254011984a00463398010816321d416040119846004631f8011982200466128011971a004661180119826004649d8011983a004631c8011a18200462038011a162004619d8011816200465e58011979200465be801182960046175801189ce0046114801188c600461ed8011802205b601485888237060408dcc4b030500a660e8029868600a624a80298e6e166a008cf5f00233c9c008cc1100232e34008cc13002324ec008c4070023063c008cb7d00231e04008ccc500230fac008c77900232324008cee70023003c008c87500233a54008cc1d0023052c008c2eb0023065c008c45900230044014c27100531cfc014cef70053135c014c213005322cc014c6fb0053103c014c1b30053078c014c11b00530814014c23b00530094014c83d00530c8c014c0c3005306ac014c8c3005308a4014cdeb0053220c014d09300530ecc014c881005304c4014c2f9005318b4014d0510053033c014cc1b00533f84014cb3f0053161c014c2bb00532d14014cb4300531dc4014c4f5005313dc014c4f300531724014c5c7005300a40b6cc0f02db3bfc0b6c60902db1ba40b6c0dd02db13340b6cdcf02db060c0b6c16d041b1354106c4e3041b3f2c106c211041b0cf4106c4dd041b0a5c106ce55041b39cc106ce8b041b09b4106c743041b3bcc106c4c9041b134c106c20f041b1a4c106cfad041b1344106c217041b206c106c817041b2c0c106ce63041b39b4106ce87041b099c106c75b041b3bbc106c4c5041b0aac106c20d090b1d64242c14d090b0cd4242d089090b13a4242c551090b26bc242c9b30b35085e26382178c92085e3278217890a085e07386b080530f6c014c8c300533044014c93b00530ecc014cb8d0053101c014cc1d0053052c014c2eb00532df4014c0cf0053131c014c62700531924014c57100530d0c014c4950053124c014c4b50053166c014cc1900531434014c1290053085c014c0290ac315843c1c9af0aa11e066098781920a092a1dfc1df077d19ce5fc867285b32bf416cc67505b30b9416c475383b61d4a08cc7c30233234c08cc11f0233046416c477f972a2f2a1f2c3cb07c91df65c68bce8eef1ddc60e477b84961dee65d85be8eef29dc20141438262050e14481428d0b0cf414b444b8262112a289ca270a27144c342c1a30c3f07fc30fcca90a951606204814c889706842df443d96561c9a0b4c169038510be1fd8c24875f306c1d7cb390d0908a66128229880e0eba06fcc1101bf309406fc229004d02c605880df81be10be6008c1c81bf037c611440b981a102e02c844a876706841d9c19f0b81037e31c80de84b70d74217421f84b6048a09ccc0d0273) (ReplayFast.packedGroup 6 0x5a6321816985b2303a05bc495016f194c05bc6eb016f019c05bc1e9016f122c05bc0cf016f16ec05bc121016f302405bcb7d016f01f405bc8cb016f0b5c05bc12f016f116c05bc299016f092c05bc60d182101f6482807d91f201f609c807d85f6303a036cc1900db01b403eca27183901b60b4806d80fa01b6611806d80da02de06480b7981202de06580b7819e02de16580b7822202de24680b7877602de05b830b96fa0c2e395830b96c20c2e1d08c10816f306405bc1b9016f02dc185c29d06170014185cb7b0617300c185c59b061706c4185c1590617070c185c12f06172354185c89d182104be1b2812f8fa2086a05bcc03016f166c05bc1b1016f04bc05bcc1d016f306405bc405016f1ea405bcb7d016f06e405bc905016f23e405bc96b016f303c05bcb77016f0a7405bcc25016f11dc05bcb4d016f14e405bc0b708f50b2e0b482cb96fa16ea080cc2502031804080c38102032274080c7c911a902de60c80b7896a02de60d80b78c4202de20280b78b3602de4c480b78d6602de08080b682d301f40b4cc1902d301b40b4c16905972bd4165c0c905973024165c4cb0597032c165c0cf0597300c165cbcf05973044165cb9303b105a60368169819205a66048169836205a60b482cb800a0b2e03e82cb98320b2e06582cb819e0b2e60182cb979e0b2e5e282cb896e0b2e60e82cb880a0b2e2cd82cb856a0b2e0ac82cb83860b2e60882cb87d20b2e18582cb97260b2e4b582cb840a127a148cc2505232e346084169984605a6036816980fa05a660c8169819205a66048169837205a6601816982d22f3a13fcb8b07b905a65e28169877605a61048169819205a66048169819605a60678169853a05a61658169981e05a647c816991a205a616b8169912e05a62548169983605a613f8169852205a2165c48d059716741e8407d983201f619f807d984601f603e806c82bf057c165c1ad05950f7615a82cb83860a1e24f828783c60a1e45088cc8363187c60c407d859601f6595807d983601f6049807d983201f6067807d819601f605f807d819201f6604807d850e01f6339807d82fa01f660e807d980601f62cd807d80fa06c608581b183620f7660783dd97860f7646883dd9126304203ecb2b00fb306c03ec09300fb2c6c03ec2f900fb306403ec0c900fb302403ec4cb00fb033403ec0cb00fb033c03ec3bb00fb02ac03ec00500fb01f41eecc1107bb0f74250c60d09430f2c250c4a10a3f07fc28fcaf50a3f127c28fc1e30a3f226c46a44a1982212860ac84a18a3e12865bd84a1976e128228fc2b50a3f0c2c0e142cb96560b2e60d82cb81260b2e60c82cb819e0b2e06582cb817e0b2e06682cb81920b2e60482cb850e0b2e33982cb82fa0b2e17c82cb91f20b2e60782cb82160b2e1dd82cb81560b2e00282cb80fa0b2e1ee82cb87960b2a250cc1109430c8c250c4390943226c208c73503850b2e60882cb983a0b2e60c82cb83720b2e60182cb880a0b2e2cd82cb92be0b2e1658411976e1046456832285972c6c165cc190597132c165c2b505970b2c208c1ff08232bd40ecc49f03b307640f142cb82b20b2e0e182cb87d20b2e1b282cb853a12b2143cb2b050f306c143cc03050f1b84143c4bf050f193c143cc1d050f06c42cd41b9981a06e648281b98fa206e63448178836308240d8cc030363042c0d8cc0f036323e40d8c1b103732df403a41b1979606c646881b1856a06c60b2862682171234085c59d07a101b660c806d894201b6606806d836201b6036810a836330640d8cb010363024c0d8c08b0363306c0d8c5e71811042e33983c280db3064036c4a100db0b2c036c6e100db1044036cc1900db1284036c2cb00db300c036cc0d00db220c036cb0100db1b84036cb7700db042c036cc1b00db1ae4036cc0900db01b40d8c673030901b6441806d920a01b603681b1850e3092085c10b03632de40d8cc03036330340d8c883036330640d8cb0103631b840d8cb77036324140d8c5a5036312fc0d8c74d0361042e601810b981a042e441810b9832042e580810b8dc2042e5bb810b920a042e5e2810b979e042e60e810b8ce6042e25b810b897a042e25f810b8372042e26e810b8046042e60d810b80ba042e0b0810b805a042e085851f8346078a165cc0d0597220c165cc1905972414165cb2b05972c6c165cb270597306c165c09305971694165c1b1059719cc1e141b1983206c660681b1960206c637081b1896a06c625d81b1859606c601181b18f8606c602e81b183c606c60d8857a89431ab4250c4a10a3f024c28fc62518391286250851f8ce60f0a208c0910823024c208c08b0823147c208c4111835128661184a18d4212865be84a189421ac65bd86b18dc21ac660186b1898e1ac624986b1983a1ac633986b18b361ac626e86b180f61ac60df86b180061ac61758c248d431ab4350cc030d432f3c350cc110d411ab614e86ad85f21ab625686ad96561ab659386ad98361ab604986ad85761ab62d286ad865e1ab633983c2865f0744197c4bb065f03e4197c0ab065f3044197c32f0d5b08c4356c5bd0d432e3461242d1894e0b4616888cc8d27226c60842d185a23042339cc030ce73074339ca270ddd169660185a58b4a19ce37086ee8cc3306c330cc190cc30d0c330c5a90cc33024330c2ff0cc32624330c3c30cc3)) (q (ReplayFast.packedGroup 6 0xd44118c14b04633044118c93b1849042e43e810b9806042e118810b9832042e0858253873e094e135825384c6094e608825380ce094e10d8253920a0a52085c23102173064085c10b04a7094c143c653050f019c143c0db050f0484143c3a3050f01f41e842539822094e129828796fa08ba118c10b04632cb4118c87d0463300c118c231050f0044143c39f050f17d4143c357050f09ac143c263050f3044143c28705b3122c16ccc0905b31f6416cc4cb05b30a5416cc90505b30bf416ccc1d05b30a1416cc2d105b32f3416cc8cd05b30fa416ccb9305b3226c16cc3cf05b308140f142d198220b4660182d196fa0b4645682d18b120b2e30682a9984a0aa65c683fe852b092c3064287920e105a129cb2d04a721f4129cc0304a7133c129c35504a70a546124231980608c6596823181b608c61ae8231979a08c66088231971a309208cc30702330d34247410b9806042e0d0810b90fa042e635810b8b7e042e608860c81cb01b4072c0e5183103e603680f99832039660180e5983a03963d3877681b72df42dd406d821601b6606806d80da036e1a180db81b6039606780e58196039606480e59812039607c848881b7308c06dc06d01b70d0c06dc0e501b7036c08cc4c702d1042e072810b8232308a073c51d01cf0aec073cc1101cf08c4073c60d01cf226c37d40e580da03961a180e581ca039a07cc90501f31f4421040e7984a039e60180e78b76039e5be80e7979e039e5c68c1081cb3064072c06d01cb0d0c072c33f01cb0394073c0cb01cf033c073c5bb01cf2df4073c0e701f3303c07cc8f901f3234407cc8931821039e03680e79832039e1a180e7867e039e07280e7819e039e06580e78192039e60480e78996039e58d80e79846039e2dd80e796fa039e1e880e787b6039e08580e78776039e61280e781ce03e61d08c1081cf0014073cc0901cf2d24073c28701cf0f3c60e40e59832039603680e58686039660180e59846039607280e79602039e57d80e795ea039e60680e78b52039e07380f9898e03e62dd80f9981203e631780f981f2094e607825384a60aa617f82a987860aa63128c1c84a70a7418540f9868603e660680f987a203e660180f98b7603e631780f98b5203e660480f981f2094e092825385f6094e2cc8253853a094e61282538446094e1b282538566094e004825383c6094e349825385a2094e22482538786094e04882a881cb3064072c2d901cb094c072c1b901cb3024072cc0301cb220c072c0e505972ddc165c905059701b4165c3430597047c165c6630a75094e601825385b2094e44182539832094e072825396ee094e03682538686094e61182538b52094e2dd82539812094e12982cb8fa20b2e60782cb85963092072c90501cb01b4072c34301cb2c9c072c0e701cb0cbc072c0e5181d0cbe24c860e81cb2c9c072c0e701cb06e4072cc0901cb2cac072cc1b01cb024c072c88301cb2414072c06d01cb0d0c072cc0301cb047c072c12501cb03e4072c66301cb0394197c365065f193c197c42b065f3074197c2c90e150b6660c82d980da0b661a182d998060b6660682d98b520b6660482d989960b6607382d985b2094e14e82538686094e60c82538b52094e60482538b76094e5be82538c5e094e185825385fe094a185c09306170f0c185c4a7061703ec18542d980da0b661a182d9981e0b662dd82d980da0b661a182d998460b6660682d998320b662d482d998120b6626582d981ce0b62185c4a917890b6660682d9853a0b661a182d9824a0b661e882d987b60b6617d82d9984a0b6611182d986ca0b6616582d987423042165c34305970494165cb7d0597300c165c62f059703cc165cc19059716a4165cc090597132c165c38105971a4c165c2d10597112433040e780da039e1a180e785f2039e59580e79836039e2dd80e78126039e5be80e78596039e60780e791f2039e07382d982620b6625682d98c620b6615d82d986be0b66197818481cf01b4073c34301cf16ec073cb7d01cf0f44073c0f901cf0494073cc1101cf303c073c8f901cf0f6c073cb2b01cf306c073cc0301cf1834073c89301cf123c073c43b01cf0a64073c0e705b3193c31842cb80da0b2e1a182cb87a20b2e1ed82cb96560b2e60d82cb81260b2e07c82cb824a0b2e07282cb984a0b2e32782cb8cca0b2e60882cb804e0b2e44d82cb87020e8205bc05b047101b6611806d80da02de08c80b7981a02de48280b7816e0b2e06782cb81960b2e06482cb98120b2e3e882cb88420b2e24a85b8816f308c05bc06d016f02dc165c4950597131c0b4c49502d305a4165cc090597016c08f4169823205a660681698fa205a64418169920a05a624a8169980605a62dc81698c9205a66128169979e05a637181699712104a08cc4950233194c08cc6eb0233019c08cc1e90233122c08cc0cf023316ec08cc1210233302408ccb7d023301f408cc2d70233232c08cc7d10b9d02de61180b7892a02de60180b7816e04666068119920a046606d8119819e046606581198192046660481198fa2046621085b881b7308c06dc49501b7300c06dcb2b01b7306c06dc0b701b7303406dc88301b7241406dcc1d01b7024c06dcb1b01b7128c06dc67501b7122406dcb7d01b7046406dc03901b7036c0b4c70b02d312d42c240db892a036e06d8169823e) (ReplayFast.packedGroup 6 0x836611820d80de0836606820d910608361068231984a08c612f823186a208c631f806c83df30940f7c89b03df22740f7420d981a0836441820d983a08361868c24838b0d740e2c275038b14c41e4417d819e05f600e817d995e05f62d48c0882f301bc0bcc8d702f3234c0bcc0cf02f300740bcc35702f3194c072407d919601f646b807d819601f60e6807d84660b6a03ac90500eb303403ac90700eb019c03ac58900eb01f4090406f984601be03a806f8f9601be03781798fb205e660481798ad2102a03ac06f00eb2cb403acc0300eb304403ac07502f318ec3454075982201d603a817990fa05e66018179864a3092085c02111a901d660e807590fa01d6601807582f201d6608807580ea042e27b810b9276309203ac90700eb241403acc0d00eb05e403acc1100eb309403ac07502173074085c10b02fb2cb40bec87d02fb300c0bec93b02fb16fc0bec1a102fb194c0bec1c502fb30640bec22b02fb30240bec17b075d05e631f806e81ff241407fcc0d01ff241c07fc06701ff01f40eb4075983a01d60378075802201d6596807590fa01d66018075819201d66048075982201d603a80ff8f4203fe36180ff90be03fe3c380ff924203fe48880ff81fe05e631d84f682ab23e42004075982201d60378075965a01d6601807580ea055631d81558456309203acc1100eb01d40aac93b184901d6601807590fa01d61258075984a01d6608807580de01d65968075980601d603a81558be608aa03acc1100eb2e3403acc1d00eb300c03ac90500eb032403acc0900eb316c03ac10b00eb21f403ac07502ab05540bcc17902fb2cb40bec46b02fb12540bec48d02fb30640bec20502fb19dc0bec4cb0c5505e66018179965a05e63be817996f20b420b4c58902b30f6c3004075983a01d65968075981a01d6085807582fa01d61328075812601d61378075889e086a037cc0300df21f4037c06f00eb068403ac19f00eb16fc03ac60d182101be601806f965a01be0378075984a01d63be8c1080df01bc03ac90500eb303403acc1d00eb23e403acc0f00eb241c03ac10b00eb2df403ac8ad00eb036c03ac47f00eb11ac03ac49500eb309403acc1900eb19cc03ac1c500eb302403ac3af00eb024c03ac23f00eb0eec03ac4b500eb19dc013406f90fa01be601806f858201be037807582b201d61d18075841a01d660680758f9601d603a8169823e05a602e816982f205a660c8169965a05a20accc1d02b308340accc0d02b31f2c0acc07502b301bc0acc10b02b32cb40accc0302b300740acc37102b31e9c0acc74102b30564118cbc504630df4118c567058d083603a820d80de0836085820d84620836245820d87460836604820d8ca6083660c820d983a08361d7820d81260836129820d87860836332820d894e0832129c4bf07dd08c60858231980608c660e823186e208c63d382318e4a08c61f98231854e0ec20accb2d02b3300c0acc62f0b7501d60378075821601d643e807580ea056660681598f960566235815982b208c624a8231874608c660c8231837208c63398231960208c660482318116197a0acc07502b30b4c0acc495183101d6037807580ea056624a8159868605661d18159983a056660c81598ce6056660c8159821605660e28159981205661d7815982f60fba03acc1100eb307403ac2b9184901be43e806f980601be160806f96fa01be244806f982201be5be806f821601be43e806f80de01d660680758f9601d6235807580ea056624a81598aae056660c81598372056633981599812056604581598192197a03acc1d00eb0ae4612406f982201be0ac806f982201be60e806f980601be596806f96fa01be2bf806f87b601be306806f846201be43e806f930601be24a806f983201be3d3806f89ae01be12c806f80ea01be235806f96f201be085806f838a01be604806f875e01be102806f812601be188806f91aa01be2e1806f819e01be037818484632dec118c89d0c01071604581c5819207160c281c58786071603d827282b32df40acc57f02b318340acc8b102b32de40accc030551042e611810b838a042e608810b84c6042e135810b86ae042e2fa810b873e042e008810b82160566596815990fa05666018159983a05662358159892a056660c8159944e05661188159920a056647c8159981a05662058159843605661118159981e0566604815980d205660fa8159840a05660ac82538fb2094e2658253979a094e4668253972612c20acc49502b330440acc28502b311ac0accb7902b32dec0acc8bb02b322b40acc31102b3217c0acc25302b3078c0acc59102b319340acc65702b3070c0acc54d02b305642cd42538c8a3042118c3251849071661181c584c607160e282318f9608c63ec8231881630220e2cc11038b098c0e2c351038b0d740e2c26b038b0d5c0e2c10b038b2cb40e2c87d038b300c0e2c231038b2f340e2c701038b2e4c0e2cc0f038b0714129c90504a73034129cc1d04a71254129c34304a73064129c22304a7102c129c1f504a73024129c20504a7132c129c31104a7078c129c85f04a7226c129c59104a7195446641c5838a092a118cc110463300c118cb79046308c4129c8ad04a717541654231980608c61a8823190fa08c66088231864a3092085cc230217042c118cc0d04632414118cc030463))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40624f8101836a040657a8101828a04062a58101834604060af83a081f30d745e240e5983a039603e80e5920a039617e80e59832039651380e580de039660880e5989603964af80e592d6039647c80e5981e039660680e5980603965be80e596f2039645e80e59176039645680e581f2039617c80e5965603965db80e584f603960728c1a81f32dec07ccb7901f3303407cc2fd01f3306407cca2701f3304407cc35d01f3312c07cc40b01f3086c07ccc0901f301a407cc20501f303e4080cc1b02030a24080c27b0203181c080c6fb184903e660480f9982203e614280f9983203e64c480f984ba03e627280f98a9a03e60f180f98c9a03e61e2859a81cb169c072c50301cb181c072c23d01cb0c5c072caf501cb11dc072c3cb095501f6608807d980601f603e80e5834203960cf80e587d6309203ecc2300fb01f4072c06f01cb300c072c25301cb0d04072c0e501f30d5c07cc1cd01f3040407cc23101f30bf407c410198060406072810180fa04061298101868204061628101820205e65e281798c7605e621785c081cb300c072c07d01cb094c072c34101cb0404072c17901cb03940bec01102fb232c0bec36502fb12b40bec17d055318ec5e2417d820205f6072817d80de05f6601817d80fa05f6129817d868205f60bc817d802205f6465817d86ca05f6256817d983a05f6385817d85fa05f660c817d8b1a05f613a817d8be22f12072c17901cb094c072c06f01cb300c072c07d01cb0d04072c10101cb01b4072c23101cb178c072c2fd01c905e6601817980fa05e6080817986ba05e61a881798b8205e66088179855205e60088179983a05e66018179820205e6129817980fa05e61ae817986a205e62e08179982205e61548179803a05e606781798ca605e660c8179944e05e65e58179921e05e60bc817d82fa0ad6235854e85532344154c90f179508c644182318e1608c6118898284a701f4129cc0304a73034129c88304a71c2c129c98304a70d44129c3f304a718fc129c2a1076101f6608807d984601f6154807d84a601f660e807d8f4e01f6080807d80de01f6601807d856a01f6604807d80fa0ae615c82bd82620af614382bd98320af616082bd86ae0af60e682bd858a0af62c682bd857a2f12160cc1905830044160c18905832344160c8cb05832274160c365058306d4160c58d05830d7415ec5f104e90ae614a825280fb004403ec18900fb1f4403ec5d100fb232c03ec07d0573032c15ccca10573194c0da42b585520ad612982b5839e0ad602c82b5856a0ae62b4821a856b220c14a407d919601f61ab807c8553308c154c25305533034154c883052b18fc15e41b587be06d660c81b5944e06d626581b584be06d613581b583c606d60da829595ea06c2143c653050f0b5c17e426b8e320ad212fc77f079d06d65e581b5836a097e5ca841084a73094129cc1d04a701bc129c7a704a70404129c06d04a70d74129cc1104a7300c31b410182023042106c67b04b907a644a81e98f9223520e4c1c903d3077c0e541019806040608081e987661832080cc2302032dec080cb7902032df4080cc1d0203300c080c20d0203094c080cc25020324ec080cb8d020307bc080c10103d312540f4c1e904bf194c12fc48b04bf162412fc0cf04bf302412fc41d04bf235412fc7c9070104066018101983a04065bc810196f604066128101927604065c6810183de0406106810198460406129810180de0406080825f88d6097e245825f9812097e12f826b868209ae2e0826b86a209ae036826b802209ae31d826b84ca09ae256822a84bf11ac12fcc2504bf008412fcaad04bf0c4c12fc19704bf103c12fc3db04bf2d1c12fc71b04bf127c12fc01111a9040660c8101880a040660e8101983204065138101980604065bc810196f604066128101927604065c6810183de0406106810184a604065be810180420406080825f8022097e46a825f84be09ae245826b981209ae3e4826b870209ae20e858884bf300c12fcc1d04bf2de412fcb7b04bf309412fc93b04bf2e3412fc1ef04bf289c12fc10104bf004412fc20d04bf099412fc7a104bf308c12fc49304bf123412fc26b04bf0a5412fc25f050f04c4143c21b050f0444143c027050f0a1c154c0ab05530d7426e429586a20a5614c82958c760a56256848484d7220c135c63f0495040601081019806040660e810196f204065bd8101984a040649d8101971a04060f78101841a0406129810184d6040624581018e360406604810187b6040620e810181be0402135cc2304d70834135c25304d73094135c06f04d701b4135c35104d7097c135c88304d704c4135c35d04d73074135c7a104d7300c135cb7904d72dec135c93b04d72e34135c1ef04d7124c135c48d04d709ac14ac287052b099414ac1110a090a1e60e828798060a1e5c68287804e0a1e212828781560a1e60d828782360a1e32782878b360a1e00182ea84e7308c139c4950b1109ae60e826b980609ae5c6826b880e09ae175859a84a7300c129cc1d04a71e9c129cc2504a70fac129c35104a7308c129c20d04a70074129cb7904a72dec129c93b04a72e34129c1ef04a70994129c34104a712b4129c25304d718ec242426586ca09960e688d484a701bc129c35104a72df4129c61501c908fe1b2823f839a0552118c3f30ab1) (ReplayFast.packedGroup 6 0x15621e8055983601560328055896a0156299805480af03b402bc01100af01f402bc8f900af241402bcc0d00af303c02bcc1d00af01a402bc1cf00af302402bc95f00af430402bc36500af42c402bcc2300af300c02bc0f900af2df402bcb7b00af22b402bcc2500af11fc02bcb8d00af109402bcc1b00af3f8402bc02700af1bec02bc0c300af08ac02bcb1b00af139c02bc46300af015c035c46b00d72ab40804057a0a2015e03e805792de015e7af805791f2015e780805780de015e74a8057920a015e7328057981a015e60780578bca015e012805784e2015e77380579dee015e2668057920e015e6db805781ea015e1418057983a015e3d080579bd6015e34280579caa015e73680579d1a015e13680579de6015e2648057855e015e108805780d2015e0e88057839e015e60480578996015e21b80579d0e015e3b480579dde015e2628057855a015e3b780578666015e7d980579e4e015e15580578ec6015e7d480579f7a015e7ec8057867a015e5c680578c5a015e2ad805788ce015e15880578426015e7d6805789a2015e0008057944e015e3d480578f2e015e4af80578342015e601805781ca015e2cd805783c6015e17580578a7a015e41c80578006015e16f80578872015e1e080578c9e015e03580578236015e10a805780ae0eea07cc4cb01f3300c07cc3df01f30fa407cc25f01f103b603e80ed92be03b660180ed81da06b661281ad971a06b631b81ad96fa06b65af843281db300c076c22b184901a603480ed80fa03b648280ed981a03b660180ed81da06b617e81ad826206b614c81ad835a16fa076c06f01db03b40dac07d036b23e40dacc0f036b24140dacc0d036b30740dacc19036b0a740cc41ad8c1a30420ccc1f30333088c0ccc58d0389057e0f9815f838a088a076c07d01db23e4076cc0f01db308c076c90501db3034076c90701db3074076c15f01db0bf4076c49501db019c076c29b01db0a3c076c13901db01d4076cb7d01db10f4076cc1b01db024c076c53301db03b40ccc4b5033312ec0ccc2b7033314340cccc5b024501d64828075981a01d6483807580ce01d609c8075984601d624a807591f201d66078075843e01d2076cc2301db1254076cc0d01db0154076cc5b01db0664076c0ed03ad0156033805580aa06b6100812082f3165c0bccbdb1795057e034815f82be05e66018179982205e631b8c2482bf30640afc07d02bf24140afcc0d02bf057c0bcc40502f311ac0bcc0db02f30a740bccc1d02f301bc0bcc58d02f3159413a415f96fa057e601815f86a2057e608815f82be05e623581798b1205e61ed81798c1a05e61d08179984a05e62df817996ba08aa0afc405183101a60d0806980de01a603e8069920e01a6034815f80da057e008815f92be057e482815f981a057e60e815f9806057e0af817988d605e65568179891605e6604817982f206b62f781ad984a06b60b781ad8b1206b660c81ad87b606b653381ad899606b62db81ad862606b65a381ad969206b65dc827e82f301f40bcc90502f330340bccc1d02f3057c0bcc46b02f32ab40bcc06902f3257c0bccc0302f305e40d6cbc5035b0a742564179820230420afc1a102bf01bc0afc07d02bf241c0afc06902bf01b40afc8f902bf303c0afcc2302bf24140afcc0d02bf30740afc15f02f305e40d6c495035b0bf40d6c067035b0adc0d6c16f035b0a6c0d6c121035b32840d6c0e9035b10f40d6cc1b035b024c0d6c4b501d905e60348179834205e6037817980fa05e6483817980da05e661181798c7205e20d1cb8d03dd05e6034817982be05e60d0817980de05e603e8179920e05e60368179802205e660e817991f205e66078179920a05e66068179980605e621e8179983605e60d18179981205e6608817987be05e20d1c1a1034701640d1c0c903470b240d1c0c1034701dc327417d851209d20afc07d02bf24140afcc0d02bf2df40afc16f02bf0a740afcc1d02bf30640afc07d02bf24140afc06f02bf23e40afcc0f02bf07cc0afc22302bf16340afc3c902bf148c13a406980fa01a64828069981a01a614e806882032df4080c5890203057c080c3db020105e660c8179899603e20b7c1a102df308c0b7c49500e9015e204805680d301f4034c06f00d32414034cc0d00d3241c034cc1d00d33044034c35d00d3312c034c95f00d30684034cc0300d30bf4034cc1900d301a40b7c46b02df2ab40b7c48b02df30240b7c4cb02df05bc0bcc637184905be608816f915a05be0af816f85f205be5db816f84f605be2d3816f8c0e065a0afc22b184904065db831281f30764072cc1901cb289c072caf501cb06c4072c1a301cb06b41d0406980de01a66258069980601a660e806980fa01a6482806991f201a6607806981ca01a61ae806981f201a617c806984f601a617e8069982201a66068069881601a61118069843601a6604806983ea01a60348101913a040644d81b480d33074034cc1900d309ac034c07d00d32414034cc0d00d301a4080cb270203289c080cc1102030d74080c95f0203300c080c10102bf22e40afc70502bf06d40afc83d02bf170c0afc5a702bf16440afc16f02bf19640afc3d30b35040660e810198320406135810180fa04064828101981a0406034810186ba04066018101982204061ef8101944e040646681018f92)) (q (ReplayFast.packedGroup 6 0xfc0adcc1d02b705840adc15b02df226c0b7c83d0df5056e612815b971a056e602815b831e056e1bc815b8416056e0cb815b8742056e0e4815b8396056e0ad816f951e05be604816f83ba130a0a6c069029b0d740a6cc11029b1d9c6124143983a050e03481438202050e0f081439822050e602814386ba050e31b8c248273125428c41358b061732080c2f90203149c39340ff88d603fe24a84e881ef183460840df9812037e38280df91ae037e07b85548163033c058c0cb0c2501a603480b1826202c660e80b1980a02c615080b1849602c63068c1080d33074034cc0500d301a4058c875016302c406fc0df01ff260c07fc2bf01ff0fcc07fc3510761037e60e80df80d2037e60880df81fe037e30680df9166037e5bd80df980a037e2ea80df87b6037a07fc02101ff307407fc7cb01ff2dec07fc8d501ff183407fc0bb0ba903e65c980f9972a1d82034c06901f311ac06d40ed80d61542034c06901db2df4076cc1d01db3014076c05501db1514076cc1901db0c74076cc1b00d714ac2d6406980d601a603480ed916603b660e80ed96f603b660280ed8baa03b61ed80de80d718346084069804201a660e806996f601a65be80698baa01a62898069983201a6076806980d201ae46a806b80d603e660880bb87b602ee44e860080d71834608406987b601a660e806996f201a6602806980aa01a63e18069982201a63068069817601a6034806b87b201ae20f806b984a01ae03583a081db022c076c4350dcd00e660e8039807203b609880ed85420a4a01cc0f90073307401ccc05007300e4076c3b301db1834608403981da00e207cc0f901ff11ac06d40f9983a03e607c80ff826203fe150829281f303e407fcc1d01ff301407fc05501ff16bc07fc2f901ff149c39340f9983a03e607c80ff826203fe150829281f3307407cc7a701f3301407cc05501f3036c07cc5af01f3125407cc52b01f30c6460c40a59832029602f80a5876e17aa04cc56b013315b404cc099014903b602a80ed983a03b660280ed8f4e03b607680f98a4e03e600e80f9984603e61be80f98a5216ba01ccc1d00731e9c01ccc050073015401cc72700732f2c01cc2f900730c0401cc5ad00730b8401cca710073111c01cc0f9007300e407fc5c101ff183460840f9803a03e646881aa81db149c076c35d01db0c24076c77503c1039e3b180e786620c5206cc521078d01f6012807d84e201f677b807d899a01f6745807d84da01f6779807d899201f6157807d842201f6007807d856201f6109807d9e4e01f6191807d89a601f63b9807d8ede01f66f5807d9f5a01f6342807d89a201f672a814c80df3034037c36500df1f64037c4a50a0901b60c6854c80d70de4304406986ca01a6458806983c201a613b80698a46140a032c89b0d35015603e805580aa01964578065819601960378065920a01966068065839a019647c8065981e0196611806580d201962be806580ca01ae612806b804e01ae608806b927601ae2f9806b8c7601ae1ab806b983a01ae601806b80ea01ae60c806b80d601b60cc806d88961992032c07d00cb241c032c06f00cb0154032c35700cb01b4032c1a100cb2414032c8f900cb308c032c06900cb15f4032cc1100cb3074032cc0300cb019406cc49709e501a6608806980fa01a602a8069918201a660180698c6e3092032c19f00cb0684032cc0f00cb050c032c5bf0c19015603e805598460156483805580de015602a806586ba01960328069983201a624a806980ea01a665080698dd601a6036806998b603fa032cc1100cb3074032c07d00cb2414032cc0d00cb01a4032c1cf00cb3024032c05500cb0364032c26b00cb132c032c36500cb300c032c3e900cb0194073c01101cf2334073cc2501cf24ec0d1406580de019660e806586ba019603e8065920e0196601806580ae019603680658342019206cc06f01b3307406cc06b01b301f406cc90501b3303406cc1cf01b3302406cc4cb01b30d7406ccc7101b322b406ccbb901b30364073c5f101cf3094073c27901cf3044072c1d101cb24ec28140d980fa036648380d980de036606d80d980da03660d0806480ab01f402acc0300ab015406ccc1901b301d406ccb7d01b3304406cc6371849015e1e88057984a015e1ed80d880ab304402acc1d00ab01f402ac90500ab303402ac06900ab073c02acc0900ab289c02ac05500af0d9402bcc0300af015c072c3e901cb09ac072cc2501cb04d4072c2eb01cb299c166406b944e01ae049870e80af01bc02bc07d00af241402bcc0d00af23e402bcc0f00af01a402bc1d100af073c02bcc0900af132c02bcb7d00af307402bc05500af31c402bcc0300af309402bc93b00af2e3402bc42500af306c02bc05700d70194035c58900d7108c035c41d00d70acc035cb5d00d70e04035c0e700d70d442df406588d6101202bcc2500af2e3402bcc031791015603e8055983a015602a80578126015e60d80579656015e5118057887a015e257805796fa015e0b78c1880ab01f402ac90500ab303402ac06900ab31c402acc1d00ab015402bcc1900af307402bc07d00af241402bcc0d00af01a402bcc7100af015402bc057182101560d0805591f201566078055984601564828055981a01564838055892a0156033805582de015615b8055827201565be805583da) (ReplayFast.packedGroup 6 0x21e1d180878766021e3788087810e196a058c4bf0c6d021e16a857e80f709ac03dc8d300f7038403dc0bb00f70bac03dc6f10b35014e606805380c6014e60480538bee014e0ea805380b2014e0f680539196014e00e8053876a014e06080538252014e03b80538c9e014e22980538026060a01fcc11007f005c01fcc0d007f015401fc40b007f302401fc573007f00ec01fc023007f307401fcc05007f309401fcb8d007f014c01fc07b007f09d401fc03f010f0734043c549010f232c043c0e1010f103c043c71905d501ee60e807b980a01ee1ae863680a7303c029c36500a7057c31b403b9822183201cc0170815008e0118039802e00e602a803981b600e624a8039983200e62ea803987b600e660e803996f600e65bc8039881600e66048039875e00e61788039982200e63068039817611ca011c01700473034011c0550047036c011c49500473064011c5d500470f6c011cb7b00472de4011cc1d00473014011c40b00473024011c023007300e401dcc0f0077014c01dc03b00f701a403dc2f900f7149c03dc4df00f714ac03dcc1b00f703fc03dca1b00f7008403dc07b010f00a4043c989010f0444043c165010f06f4043c21d010f188c177407b983601ee607807b983a01ee602807b876601ee24a807b983201ee36b807b830a01ee014807b8dca01ee608807b82aa01ee449807b82ba10ea034c57300d3027401f403b802e00ee2ea803b804600ee01c803b80a600ee5bd803b983a00ee602803a80a7303c029c3db00a72de4029cc0d00a70d94029c8b100a7088c029c5a300a7106c029c36b00a7148c029cc1100a709ec029cb9300a720fc2d34039804600e600b8039981a00e602a8039881600e660480398baa00e65bd8039983a00e660280398b3200e601c80538076014e01f80538a46014e28b804b856613f201fc275007f09e401fc2f7056500ee612803b87b600ee1ab803b982200ee5c6803b817600ee11488d48073015401cc5d50073309401cc3db00732de401ccc1d00730d9401cc7c90073057c01ccc1100732e3401cc3a10073137c2eb40238c1a304200bcc1d002f301400bc0f7002f005c011c13100470a841254017983a005e602801781ee005e00b80238296008e1d9802380d2008e0118039989600e61d88039816200e601c803b80aa00ee080803b811600ee049803b810200ee2b5803b8ae600ee604803b809e00ee026803b875e00ee60c803b892a00ea00bc069002f03dc00bc017007f008c01fcc4b007f024401fcc1d007f301401fc3b3007f02c401fc039007f015401fc101007f022c01fc093007f020401fc087007f15ac01fc573007f078401fcc09007f0b8401fc04f007f00fc6084049983601260488049858601264ca8464807f306c01fc30f007f224c01fc5d1007f235c01fc649007f1c6401fc03f0093071c024c27d00930124025c4530097012c029c89300a71254029c11f00a7014c03dc0eb00f706bc03dc6e900f710ec03dc7e300f70f6c03dc18f00f71ccc2e2404b8e32012e449804b9832012e0b0804b9312012e07c804b81fa1afa011c01700473074011cc05004703dc011c3b3004701a4011c0b1004700e4011c04b00471f2c011c8750047260c011c7a100470464011c3c300470614011cc11004701ec011c14b00471f2c011c3b3004702c4011c74f0047224c011c69d004705d4011cbc500471b8c011c4bf004712f4011cc1b0047008c0a1c05d0287113c0a1c47502870584174411982323042025c01700973074025cc05009703dc025c06900970154025c1010097012c0a1c139028730440a1c27502870c3c0a1c89302871d4c0a1c8d7028730240a1c70502871c640a1c1c70ae504e61ab81398e023042025cc1d009701a4025c10100973014025c1e100970d74025cc11009718dc6124017983a005e602801781ee005e00b804b8262012e150824a802f005c025cc1d00973014025c0690097012c09cc509027316ac09cc0931835012e00b804b8122012e607804b983a012e602804b81ee012e1d9804b80d2012e058804b8072012e02a804b8202012e045804b9896012e049804b8102012e043804b8ad6012e2b9804b9812012e0f0804b85c2012e027804b8c92012e06f804b807e012e229804b809a012e024804b809604e62a9813984fa04e66088139874204e61ed8139849204e61238139859e234a01fcc1b007f184401fc125007f306401fc46b007f00a401fc26b0921005e60e8017980a005e07b8017802e00fe098803f8542092a00bcc1d002f301400bc0f7002f0ecc00bc069002f02c400bc017007f21d401fc983007f1e8401fc03f02730f0c09cc509027316ac09cc6c9179500fe60e803f980a00fe07b803f802e00fe1a8814a802f050c00bcc0f002f053400bcc11002f015400bcc1d002f01a400bc101002f15cc00bc279002f012400bc56b002f013c00bcc05002f03dc00bc3b3002f02c400bc039002f00fc00bcc19002f184400bc44d002f04e400bc453002f302400bc01702b706140adc18702b716040adc35b02b71ad40adc1d30a0d00fe02a803f983a00fe034803f820200fe13c803f85ee00fe13a803f980a00fe07b803f876600fe058803f8ae600fe612803f8c6e00fe5c6803f979e00fe01f815b9836056e0bd815b8b02056e1da815b83a6232a01fcc25007f))) (q (q (ReplayFast.packedGroup 6 0xb63e8802d84f600b6604802d982200b606c802d927613ba00bcc1b002f005c016cc1d005b0034016cc25005b2df4016c63f005b0044016cc05005b00e4016c589005b3044016cb7b005b3014016403996f600e6014803981fe00e61758039804200e646a8039913a304200bcc1d002f003400bc639002f309400bcc1b002f008c00bc0170073102c01ccc090073303401ccb7d007318fc01cc36500731f2401cc12f0073136c01ccc190073286c01cc989007300e401dc46b0077162401dc3db0077304401dcc250077301401dc3eb00772ab42ba4039983200e602e803980da19e2011cb8900472c7c10c4017983a005e0068017984a005e31f8017980a005e00b802390ea008e1928c10802f307400bc00d002f309400bc639002f301400bc01700470be4011c22b1821005e60d8017801a005e5bd801796fa005e60e80178c7e005e0088017980a005e00b80239896008e0f08023804600e62c48039807200ee2e0803b804200ee46a803b8176304201ccc25007324ec608402d927600b605d802d82160faa011cb7b00470034011cc2500470044011cc1d00473014011c0ff00470084011c02d11a9005e60d8017802e008e006802396fa008e5bd8023983a008e61280238c7e008e0088023980a008e01180398b8200e6010803991aa00e601680398b1200e605d8c10805b3074016cc05005b00a4016c2eb005b22746084023984a008e49d8c10802f307400bcb79002f2df400bc00d002f309400bc63f002f18e400bcc05002f0d9400bc8b1002f1f0c00bc7d1002f09ec00bcc09002f304400bc295002f24ec00bcb8d002f0fac00bc22b002f203c00bc80d002f1bec00bc503002f063c00bc1bb002f067400bc195002f2ab4016400d983a003601d800d8202003600b800d981a003614e800c803f303400fc107003f03a400fc1f10439003600b800d801a007e011801f983a007e01c801f9812007e049801f84de007e1d78628801b0154006c017001b3034006c56b001b0b84006c573001b00ec006c023001b3074006cc05001b022c006c093001b3024006c049001b014c006c081001b0ecc006c087001b1cec006c00d003f01ec00fc093003f306c00fc08b003f302400fc091003f303400fc4af003f09ac00fcb1f003f007c04fc09f01630734058c1d101630704058c0e109c1027e604809f84d6027e612809f8446027e36c809f85ce027e06f809f86f218ca00fcc25003f0d9400fc7c9003f127c00fc223003f0de400fc7fd003f105400fc66d0b6d0036049800d81160036604800d8ad60036024800d8ae60036027800d803e00360068c10810f3074043cc05010f005c043cc0d010f0154043c023010f00ec043c053010f024c043cc1b010f022c043cc09010f15ac043cc4b010f15cc043c04f010f007c043c495010f124c043c029010f1144043cc19010f1154043c26b010f2624043c221010f0944043cc25010f0bac043c897010f1c14043c265010f2344043c45f010f04d404f4081926a3042029cc1d00a7008c029c09300a7022c029cc0900a70154029c01700a715ac029c04900a715cc029c04f00a7007c029c03b00a73014029cc0f00a7021c029c0b100a73044006cc25001b0ecc006c093001b306c006c08b001b3024006c081001b312c006c637001b2e34006cbcf001b0314006c053001b03ac006c415001b1524006c379001b003407bc18901ef007409240eb87b60f42062cc25018b0d94062c7c9018b0cec062c379018b15e4062c41d0b8902c660e80b1980a02c604380b1804602c604980b1983602c604580b1981202c662580b180aa02c62b580b185c202c601d80b188d602c624a80b1892602c624680b1805202c637780b1983202c613580b1984a02c617580b1982202c600180b1837e02c61d980b18c6e02c644e80b1896e02c60fc80b181960312043cc25010f24ec608407b983201ee17e807b8bc60a1a006cc0d001b03a4006c453001b003403dc53f0565014e06780538196232a01dc0230077307401dc0db0077125401dcc19007700ec029c2f9007f024c16e403b80aa00ee00b803b981a00ee06d803b892a00ee60c803b983a00ee235803b804600ee048803b980a00ee045803b812600ee14e803b981200ee60d803b86e600ee2b9803b931200ee257803b82c600ee5db803b963e00ee604803b81b600ee24a803b983200ee5be803b96f600ee5bc803b980a00ee612803b8cfa00ee382803b807600fe219803f82e200fe2a38378807718346084023802e008e6068023853a008e60e8023804600ee080803b982200ee02a803b802e00ee606803b804600ee01d803f807e014e029807b80de01ee2b5807b85c201ee60e807b980a01ee1d9807b912601ee183807b91ae01ee0ea807b803a01ee604807b850e01ee382807b8e3201ee60c807b984a01ee0ac808680a73034029c40b00a73024029cc1100a7224c029c05300f709d403dc36500f7073418740538272014e1ab8640807f304401fc055007f005c01fc03f00a701bc029c02300a70e8c029cc0f00a715cc029c56b00a7013c029c2e100a73074029cc0500a700ec029c3b300a73094029cb8d00a716ac029cc1b00a70a34029c05300f709ac03dc07b0163021c058c3db016302ec058c22911ad021e60e8087980a021e5c680878b56021e60d80878162) (ReplayFast.packedGroup 6 0xb65bc802d9b6e00b607a802d850600b6602802da12600b61a8802d989600b67af802d982200b6793802d804e00b6109802d806600b65c6802d927600b626a802d9caa00b626f802d8df600b6108802d9cda00b6061802d89d600b6746802d84da00b6779802d899200b6269802d8ede00b67d6802d866600b6000802d805a00ee4b5803b823a00ee017803b9b9e00ee06a803b807200ee0b9803b9bd600ee015803b84c200ee3b4803b9dde00ee262803b8eba00ee3b1803b9f5200ee7de803b9fb200ee00b803b866a00ee0a7803b816600ee1988668802f1a8c00bc5d9002f074400b4039982200e65c68039981200e65bd80398b2e00e61fb803985d600e65508039800600e60c580398eae00e61f38039823600e606380398c9e00e66148039841a306a017cc23005f02ac017c765005f124c0b4402d86a200b67af802d9e4e00b6005802d91f200b6780802d918200b6773802d9d2a00b6482802d9cca00b6606802d981e00b62f2802d804a00b6483802d9b6e00b607a802d850600b6608802d806600b672a802d9cda00b6746802d84da00b6779802d899200b6269802d8ede00b65be802d984600b602a802d80ea00b67d9802d84e200b677b802d801e00b6266802d856200b6109802d89aa00b6108802d89d600b6456802d984a00b6013802d927600b637d802d818600b65c6802d89ce00b6858802da18200b6231802d983200b614e802d881600b6828802d983a00b6316802d88fe00b645e802d917600b65bd802d96f200b6602802da12600b6016802f8b7e00be27b802f819a00be0ab802f877600be3cb802f8f5200be6f5802f805e00e60028039805600e613080398ed200e67778039898a00e63ae80398ec600e601c803b836e00ee011803b807601261df8049852e01265a28049866a012627a804989f201262ec80498b920126133876a807727ec01dc20f02d900e66128039980a08aa016cb7d005b002c016cc23005b0154016c905005b3034016c075005b3064016c907005b0a74016c40b005b3a54016c8f9005b303c016cc25005b2304016cee7005b22b4016c8bd005b22ec016cb7b005b2de4016cdb7005b03d4016c283005b3c04016d0b1005b3074016cc05005b424c016c351005b3d7c016cc11005b009c016cb8d005b24ec016c5bf005b13dc016c6fb005b1e5c016c7a9005b030c016c22b005b06dc016d051005b008c016c02d00730efc01ccb45007313d401cc5c90073035c1f3402d93f600b6343802d87ce00b608f802d831600b6175802880473024011cc190047306c011c9890047286c011c023005b065c016c195005b2ab4016c1ff005b02e4016c1930255008e7ef80239836008e6088023a182008e6048023984a008e3168023981a008e2f280239cca008e086802388b2008e0f1802380ba008e33d80239072008e23b802385da008e03e8082802f20f413d400b8016308a008c44d0d05003624d8c0c80170034005c00b002304c4008c2951821002e0058011802e3042005cc1d00173014005c00d00173094005c00b002318fc008c70d002308ec008c63900230044011cb7900472dec011c0210047008c016c40b005b3024016c1e9005b3034016c7a9005b1e5c016cc25005b250c016cc05005b3044016c893005b2e34016c23f005b009c016c6fb005b088c016c0c3005b06ec016c11d005b2a74016c22b005b30a4016c1b7005b1fec016c1e3005b2dfc01c4023983a008e6028023801a008e61280238c7e008e00580238e1a008e01080238476008e008802390ea008e011802d983600b6016803b82aa3042011c00d004718e4011cc2500472de4011c00b00470044011cc1d00473014011c63f00471c34011c021004711bc011cb7b0047008c01dc2e50077078c01dcb7f0073309401cc9430073304401cc893007307ec01cc0270073038c47b4017801a005e61280178c72005e60e8017980a18da005c00d0017002c00bcc25002f18e400bc7671821002e0058017801a005e61280178c72005e60e8017980a005e6088017852a005e42b822a80170034005c017001714ac005c0930017303c005c01100173a54005c03900173034005c40b00170a94005cee7001700ec005c8d500170154005c00d0017139c005c63900174304005d0b10017118c005cb7d001711fc005cb7b00172de4005cc1d00173094005c62d001718fc005cf5f00174144005cc050017424c005cc1100173c9c005c295001724ec005cb8d001702ec005c3eb00172274005c89b001714b4005c58900171e9c005c79700171ea4005c27300170bac005c5d9001737ac005c4930017103c005c19700170cd4005c76d0017049c005c459001500ee006803b881600ee604803b96f200ee5be803b984a00ee31f803b983a00ee602803b86ca00ee458803b8f9200ee097803b89b600ee13d803b80ba00ee60c803b982200ee49d803b971a00ee1f5803b8df600ee281803b8c0e00ee0dd803b864e00ee0ca803b956200ee556803b9322153201cc0170073309401cc02d0073304401cc00d007318e401ccb7b00732de401ccc1d0073309401cc63f0073004401ccc05007324ec01ccb8d00730fac01cc0210073235401cc0650073227401cc2eb0073103c01cc1970073078c01cc1b3045500b6295802d812600b65bc802d96fa00b61b2802d9162)) (q (ReplayFast.packedGroup 6 0x2414006cc0d001b0a74006c023001b306c006cc25001b3044006c93b001b2e34006c00b001b308c006c495001b3064006c055001b003c006c639001b0004006c905001b23e4006cc0f001b3074006cc05001b0bc4006c017001b0034009c013003f033c00fc0cb003f032400fc111003f233400fcc09003f087400fc505003f227400fc26b003f00f400fc2eb003f02ec00fc57f003f15e42ee40138016004e4838013920a004e611801380aa004e47c8013981e004e00780138c72004e01180139836004e00b8013801a004e17880138a4a004e2b58013809e004e24a80139832004e60e80138bbe004e25f8013984a004e60880139276004e5c68013891a004e249801388d6004e0008013980a004e009801f84d6007e2cd801f803e00961758025812200960468025880e083a00fcc11003f060c00fc3c3003f02ac00fc5ff003f0c8c00fc0bb0afd004e606801380c6004e24680139812004e02c8013811a004e09480138306004e009801e802f096c00bc17b002f0bdc00b4023984a008e60880239276008e5c680238016008e6118023892a008e60c8023891a008e249802380aa008e00780238c72008e0008023920a008e606802391f2008e6078023983a008e60280238052008e5e78023951e008e5518023952e008e17c8023853a008e205802386ba008e2b980239812008e13580238386008e0018023913a008e21c8023837e008e0138023896e008e05480238302005e0888476801f3094007c001001f3074007cc05001f18dc6084001801600064828001981a0006000800f96fa003e60e800f915a003e45e800f9176003e5bd800f96f2003e14e800f80ea003e205800f9832003e612800f980a003e608800f971a003e49d800f89e2003e37d800f832e003e426800f841e0baa000c00b0003241c000c05500033074000c90500033034000cb7d0003308c000c07500033064000c0390003008c000c19f00033d7c000c1a1000323e4000cc0f0003139c000d0b100034304000c46300030a74000c40b00033024000cfb300034144000cc25000318b4000c8c100033b9c000c47f000322b4000c8bd000322ec000cb7b00032de4000cdb7000303d4000c28300031794000cf0100033994000cc050003424c000cc110003009c000c03300032e34000c93b000300bc000ce550003137c000c6fb000316fc000cdcf000339b4000c0c300030474000c0d500030004007c02d001f306c007ca1b001f0c74007c597001f0fdc007c471001f0f3c007caa1001f062c007c3e7001f0974007c6bd08ad000601280019d2a000613880019dee00060078001899a0006158800184260006793800189aa0006108800189d60006746800184da000677980018992000626980018ede000619980018002005e7d680179822005e625801782d6005e00b802b9bd600ae19a802b805600ee130803b8ed200ee777803b898a00ee155803b81ce053a01cc29d00732df401ccc2300732f0c01cc63900730d7401cc527007300fc01cc0690afd00b6005802d920a00b6606802d91f200b6607802d984a00b65c6802d853a00b6456802d96f200b6049802d82fa00b607282ba804700b4011cb7d0047002c011c90500473034011c07500473064011c29d0047102c011cc25004722b4011c8bd004722ec011cb7b00472de4011cc1d00473014011cc1100472e34011c93b0047137c011c023007325ac01cc59700730bac01cc18b00730f9c01cc091007309e401cc0e504e9008e0058023920e008e01c8023817e008e02a8023983a008e6028023920a008e606802396fa008e611802391f2008e6078023984a008e6088023971a008e26f8023805a008e5bd802388fe008e4568023804e008e49d8023805e008e02480239ebe008e37d80238456008e0db80238186008e14e80238816008e03a80239d2a008e82880239182008e7738023917a008e45d802396f2008e6db802381ea008e14180239e02008e8588023a126008e2df802389ee008e3cb80238f52008e011803b812600ee327817e8073015401ccc1d0073301401cc00b0073241401ccc0d00732df401ccc23007323e401ccc0f0073309401ccc1100732e3401cc4df00732dec01cc47f007322b401cc027007324ec01cc02f0073012401cc6fb0073030c01cc0750073306401cc29d0073102c01cc8bd007322ec01cc03b007325ac01cc11d00710126611804992de012631f8049885201262c385ba8077015401dc00b0077241401dcc0d0077308c01dc8f90077303c01dcc25007722b401dcc11007724ec01dc6fb0077307401dcc05007700b401dc90700772df401dc47f0077009c01dc22b007706dc01dc0c300772e3401dc29d0077102c01dc07500773a5401dd0510077230401dcee7007722f401dc8bb00772de401dcdb7007703d401dc28300773c0401dd0b10077424c01dcf5f007716fc01dc4f700771e5c01dc7a900771124011402d80aa00b6005802d920a00b6606802d984600b647c802d981e00b6273802da16200b6860802d88c600b6460802d9dce00b6732802d8bca00b6012802d9d2a00b6138802d9dee00b6007802d9e0200b6266802d856200b65be802d80ea00b67d9802d983200b6483802d853a00b6205802da0a200b660e802d984a00b6316802d88fe00b6456802d917a00b645d802d96f6) (ReplayFast.packedGroup 6 0x186a009cc0d00270164009cc090027019c009cc190027302c009c59500273094009c13100273074009c7a100270da4009c8cd0027306c009c89b0027021c009c5350027024c009c5730027150400940938702024e5ae867e804f000c013c8f9004f2414013cc0d004f303c013c001004f241c013cc0b004f308c013c04f004f3074013c5b3004f2574013c96d004f04c4013c7a1004f15e4013cca1004f2df4013c21b004f0d84013c365004f079c013c2fb004f048c013c0cf004f2334013cc11004f009c049c0870127080c049cb650ae5021e20e8087923a16c2041cb9d0645013e611804f8c72013e2dd804f920a013e606804f805e013e60c804f8002013e605804f8686013e60e804f8f42013e0278083853a0452001c00301070224041cc23010718e4041cc2501073044041c8c10c39013e5ff8c24800723e4001cc2300073074001c0010007302c001c7a1000700f4001c02d0007303c001c0810007013c001c08300073094001c90500072304001c8bf00073034001c02f00073064001c3fb000716fc001cc1d0007302c001cc2300071bdc001c09300072f14001c5270007024c001cbc5000704c4001cc1d00071e84001c03d00070254001c6950007306c001c4b90007000c043c087013f33542d640938122024e098809385f2024e42985d2811b0004046c6ef1815020e6028c1c809f3074027cc05009f308c027cc1d009f0004027cc0b009f1e84027c03d009f020c027c95d009f2304027c02f009f3094027cc19009f013c0bc40839846020e01e8083984a020e041808d881a3062041cc1101073074041c02d01070004041cc0b01071e84041c5bf010704c4041c03d0107125c041c40301070c74041c5ad01070dec60d40819846020624684fa80fb100c03ec7310a9d012e3668c10804b3044012c18b004b03bc012402d984600b6016804b809601f624a807d80fa3062025c02d00970e64025c39d00970e7c025c90500973034025c907009723e4025cc0f00970f44025c04b0103019c040c07d183100b6482802d91f200b6607802d92de00b64b0802d92e200b6040802d810600b2043c4b3010f3074043c597010f1014043c6c1037d00961b78024805b3074016c5bb005b3034016cc25005b021c016c001005b0a9c016c08d005b0004016cc0b005b16ec016c5f9005b17f4016cc23005b15e4016cc0d005b3094016c3d1005b0f6c016c03d005b2df4016c40b005b004c016cc09005b1c44016c049005b1bdc016c091005b13fc016c291005b029c016c8cd005b3044016c313005b3064016c89d00590236606808d854e0236354808d88163022043cb7d010f18dc60840838c7e308a040cc23010318fc040cc2301032414040c96f010325c4040c49501033064040cc1d01030d0c040cc0d01031014040c4e30103153c040c42901030a9c040c5df01030be4040cbc90a1101f6000807d981601f64b7807d92e201f61cf807d873201f603e80818686020618e80818ce602060358c1a80fb0e7c03ec0db00fb1cf4612404b80960d82001cc1d00070db4001c59f000729bc001c2eb0007000c03ec1bf00fb12dc03ec4b300fb302c03ec28b00fb306c03dc0650cdd01d60008075981601d633980758e621bba036c05900db073c11340658d8a18d2031c1db00c7023c1de405580aa302a02bc1370d9901561b7855e80a7025c029c64704ed013e1a7850080970bec09040498dfa302a01ec03d0093301460e403f8b0e0c0201ec57d007b2df401ecc25007b1874608403b8292111a01ccc1100730dbc01cc1c300732e542de4033800200ce6058033811200ce60e80338f4200ce37b8033871a00ce2cb80338e2600ce1758c24805f1034611402d981600b660d802d951e00b654b802d85d600b61e7802d864200b62b0802d8aba00b6285802d81220f92015cc2500572fec015cb4900571074015c6eb00573064015c4150057064c015c19500571bc4015cc190057289c0d84029822e0f42013cc0d004f14c4013c51b0025009644e858e803f0b8400fca270ad5005e5ff832480271664025400d8042235a005c6dd11a100060058001920a00066068001853a000600f8001802e000600580019846000602a8001920a000631c80018b7600062bc80018bf200062be800191f20006607800187a200064838001801a000662d8001984a00060008013983a004e01180139812004a011c6ff1819007e612801f8002007e3b38c10802f307400bcc05002f002c00bcc23002f003400bc1a1002f125400bcc19002f045c00bc46b002f309400bc001002f241400bcc0d002f0a7400bc40b002f141400bcc09002f0d9400bc1cd002f09ac00bcc11002f0fa42f6400d80160036611800d80aa0036482800d981a0036007800d8c7200360068017920e005e60e80178002005e61280178916005e60480178b76005e2be80178bf2005e2bc8013981a004e1e8801387b6004e60280139822004e5c680138742004e00980179836005e14e80179846005e1e8801787b6005e1d08017980a005e178801785e6005e146801796a6005e24f801784d6005e1f4805680272f3c009cb3100270a74009c5e10ae50036005800d98460036007800d8c720036482800d981a003660e800d980a0036235800d892a003660c800d801a004e3d08013853a0452006c00b001b)))) (q (q (q (ReplayFast.packedGroup 6 0x3f631d80fd81f203f6150806a81f303a407cc7a1183903de31c80f78a4e15ca07ac0e901eb1e8460e40ef983a03be175859e81d73074075cbfb06fd02a60548c1281d302ac60540e780be089a04dc36501371f2c04dc7d1013717a41a2407197ea044a025c0710097026c02540e58b7e03960168982814b007c052cbf70149038e60880e39126038e4a7832281bf227435540d9983a036650d836c81af04c406bc019075103561508618819b1224066c46b0d01032e15083b08193304c064c299018f0d4c1d640c585f22f12061c0a30b8902fe60980bf97fe172a005cb7d0015003600685b08173029c2a740b3807a1082058c89f1821029e24a80a6800311ac000c0010163302c058c495016319cc60c400d801a2352055cc2301570004055cc1301570d44055c19f0ce102a614c8386814f090460c40258e06009200bc017182502965c680a58a4a029617c8bc881173094045cc0f01173044045c94f0705009e0458026804b04ec01240178032005a04fc4310a6d02666118099892a1222046c235011b24ec1d6401d8e120072043c08f010f0e2460d401d803a302a03ccb1b00f32c9c0f1407583be150a037cc1300df0eac037c087074d01862ed8c22804f024402a400f8032003e00780278046260a007cc23001f0064007c00f004f0afc011cc051839003e153800f801e008e5be8023807a008e12180aa801f0004007c097001f306c007c969001f302c007c00f00473074011c6f700471b0c011cc09004708dc011c5bb00470d0c011c52b00e9003e60e800f9846003e011800f8c72003e3d0800f801e302a011c08900470064011cc230047000c011c63f057d00660138019984a006601180198002006600c8c0a804f3074013cc25004f2ffc013cc23004f008c013c061004f04c4013c02700df18e4037c06f00f300bc03cc115183101be001806f984601be43a806f826202a2019c0331839009e43a8027983a009e0308027804e01be000806f90a61bda019cc050119008e00180238686008e030802390ea008e606802390fa008e0988023814e008e011803380ce00ce6118033806601be4bb806f8c7e01be2dd806f813e01be5be806f85c201be221806f850e01be60d806f833e01be605806f8d960a2a019c0230067308c019cc1d006721d4019cc0d006704c4019c2fd006721f4019c0670067029c019c34300670184019c001006700cc037cc1b00df110c037c09900df0224037c63900df02fc037ccd500df029439c4033800200ce43a8033981a00ce6118033826200ce033803380c200ce36f8033819e00ce0eb8033806601be31c806f8e4201be607806f81663092019c87500670184019cb39004d008e030802390ea008e60c8023983a008e6118023804600ce03c8033807a00ce6048033892e00ce31c8033804e00ce4298032804721d4011cc1900473074011cc23004729bc011c34300470184011c131004701bc011c023016325dc058c63f016316ec058cb7d01630384058cc2501630bac2cb40238262008e60c8023983a008e611802390ea008e037802399aa008e05380238686008e03080238002008e05880239812008e05c8023981e008e612802397fe008e05f80238c72008e1e880238b76008e01180c3819e0df205fc875017f018405fc027017f214c14540b9984a02ce5ff870c8163302c058c7110163302c058c6c30c9502ae03788ca814f029c60e40a9807a02a60378420814f1d14053c749014f0d0c053c061014f21d4053cc0d014f04c4053ca77014f3064053c2fd014f0d94053c001014f302c053c6df014f306c053c0a5014f04f4053cc09014f0ee410b409f8132086a030cc1d00c31e84030c0011815009e0008027804e01863548c08804f308c013c003004f1c9c013cb7d004f009c030cc1900c300bc030c49500c31624030cc2500c33034030c00100c3302c030cc0500c31174030c0a500c318fc030cc1b00c31c34030c6df00c3303c030c0cf00c31c2401140278e4e009e5bd8027981a009e60280279846009e001802796fa009e5e480278002009e22e8027804e018660d8061813e018605380618b7601861b98060814f18fc053cc25014f09a42e0409f981a027e02c809f8006027e28a809f8a42027e22e809f8692027e2b8809f8b2e027e0f5809f8cda3092049c66b0125025654b80959562059a049c09101271b0c13a4087871e021e1c980878716021e1cb80878112021e23682a2809f18fc611400380063072025c3d504a9000e001804b920a012e000804b9816012e3d0804b980a012e608804b981a012e605804b853a012e205804b9812012e388804b879a012e3ab804b984a012e608804b9276012e31b804b971a012e5bd804b8096013e0a885ec80070004001cc0b00073074001c7a1000700b4001c003009f013c043c5bf010f1834608404f97fe3092013cc1d004f302c013ca1b004f1b2c145401387da1b32001cc230007013c001cca10007000c009c6eb00273064009c96d002704c4009c0010027302c009cc1d00271e84009c6f10229000e01380038006004e47c8013920a004e6068013981e004e00080139816004e6118013809e004e02c80139812004e60e80138b32004e4ae801392da004e09880138f42004e2bc80139942004e5be80139822004e009808786ca021e11180878bfe) (ReplayFast.packedGroup 6 0x2e31f800b8012002e005800f9836003e295800f85c6003e60e800f8d4a003e60c800f83fa003e241800f801e004637682a2801f03a4007c1fd001f00b4007c033001f003c008c0690de1002e055800b81d2002e31f800b8532002e005801180ca00462ae801183fa3072005c0e9001718fc005c2990017002c008c1fd1839002e055800b8012002e31f800b8532002e024800b812e002e2ae800b80a6002e604800b88be002e048800b80f6002e03a800b85f2002e036800b8082002e1e4800b849e002e051800b8016004603780118baa00463938c1c80170a64005cc09001701b4005c07500170f24005c1f70017028c005c04500170164005c69f00170024005c63f0017069c005c19b00170044005c015001700c4005c035001701cc005c0d10017030c005c00b009500460088029983200a6378802981b23092005cc0900171104005c05f0017039c005c1e500170f24005c0150017028c005c03100170fc41e8400981560026074800980fe002629a80098c7600261a980098046002614c8009983a002600580098192002611a8009815200260d080098142002660480098e22002601480098aba002624180098126002613c80098a1200261598009801200ae057802b847a00ae608802b866e00ae2d3802b980200ae44d802b805601e60f1807980f2029e5bc8bce814301fc050c53501433074050c10701430214050cc25014302ac050c63b01433074050c023014302a4050c1a101432fdc050c36d01430a2c050c46b01432174050c5090143036c5e7408580b20216086873080ff02ac03fc02300ff307403fc0a900ff068403fcc1b00ff040c03fc5fb00ff01fc042c28b010b2fdc612407f81d201fe604807f839e1a32005c63b0017002c03fc57f00ff008c03fc63b00ff0a6403fc00b00ff02a403fc1a100ff028403fc09d00ff309403fc0f700ff01fc042c46b0b7501fe60e807f97f601fe1b6807f822a01fe170807f814e01fe60c807f80ce0fe2005c00b182100a605586a8801703a4005c57d0017002c014cc0900531c44014cb7d00530214014c07f0053008c014c63b005302a4014c299005300a406ec36501bb03ec06ec8cd01bb303c06ec0b101bb0fd406ec59901bb0c1406ec10507a100a607480298afa00a6042802980fe00a606e8029814600a61fa8029981e00a61a380298052086a06ec0e901bb15f406ec22701bb088c06ec34701bb303c06ec5990051002e042800b80fe002e14c800b9822002e06e800b8016042e607810b87ea01b2005c10b0017224c00540dd81d2037660880dd839e037604280dd80fe037610580dd8046037631d80dd8192037611a80dd8532037638b80dd8b2a037610d80dd844e03760f580dd87ea037660780dd8216037644980dd81ba043e243810f874a043e5d08444821b029c11c410b91f6102a061c06d0187043c061410786a6041e29a86ae818f008c06340fd815603f623e80e881f30f3c17440c586960caa059c527018900ce170803280d703fc035c06b183500f6235803d96fa16ea011c03d004703e4011c023016702cc07ec46b01fb303407ec02d01fb0a8407ecc2301fb18ec07ec22f01fb0a7c17e40b381d202ce60680b3854202ce38880b3981202ce0e786ba804703a4011c03d00473034011c2a10047008c059c71101673024059c1cf0da5008e07c802381fa008e2358023804602ce5be85ba8047041c011c52700473064011c03d00473034011c0fd004702cc011c353004703a4011c0ab004700b4011c35f00470a84011c55d00470244011c023021709d4085c0191305041e07481078f42307203dc07b01d103f631d8c2281673074059c0f901673354059c52701670d4c059c03d016703e4059c46b016702ac059c0e90167308c059c967016725a4059cc0d016700b4059c2a101670a2c059c4ff016716ec059cb7d016702cc07ec35f01fb165410d40f981fa03e607c81079832041e15081078c7a041e60e8107822a1c5207ec0e901fb1e8460e40f981d203e607c80fd8f42307207cc03d01f3303407cc06701f30a8407cc0f901fb302407ec1cf043503e601e80f9981a03e603380f9854203e610d80f981d203e605580f9807a03e660680f980ce03e631e80f98a4e03e61a980f9854203e60e880f98e2203e635480f98bf603e62ae80f9983603e604880f9888603e613c80f98aee03e6057830281c30504012402781d2009e60880278e22009e60480278e2e009e190802786de009e01380e1973a038613a80e18b7a038611e81c8817302ac05cc55d017313fc465409b8156026e60e809b94460a2a01ecc23007b307401ec03d01372ffc612403d81d200f631d803d817200f62dd803d96fa00f6016803d807a026e1ad809b9812026e150809b820e026e07b809b87a2026e04e809b86c6026e170809b8a4e026e60e809b81f2026e085809b9836026e1b3809b81fa026e04d80e19832038653780e181c204360778c24821702ac085c0e90217149c085c35302170a2c085c09102171a34085c6cb02170724085c0af04f1041e0748107805a041e60e81079106041e12c81078c1a3042080cb9d0b7902e605c810188d60406080810786c6041e17080328203301c60e40b981f202e608080b9984602e623580b8820311ac080c0f902030a84080c3630203149c080c63d08d1)) (q (ReplayFast.packedGroup 6 0xfe263803f854200fa062c085018b3074062cbf7018b08ac60840b5982602d602182be810b3094042c023010b304c042cc1d010b2fdc042cc23010b021405acc1b016b02d4062cb7d018b15f4062c243018b00ec062c04f018b0104062cc09018b0d4c062c63b018b08dc062c2a1018b029c062c5df01dd02d61a980b5984602d631d80b58b7602d62ab80b588d602d61b180b5854202d60538560810b040c042c057010b0d4c042cc23010b18ec042c085016b0a8403d40ab984a02ae20a80ab99b216d2051c03100c900ce0678033807600ce019860a803703cc00dc50d00370f8400dc493003712e400d408380763022011c0230107010c60e40239822008e04180238046028e00180a38b963092041cc05183900b6018802d805a03e2005c00b1845008660880218062020a006cc11001b158c006c58b001b02d4006c0a3001b1a5c2d3400b9182002e464800b916e002e463800b801a002e464800b9182002e055800b8042002e00580c58012031642a80c5857e031642680c590ba031645b80c58192031601180c5977203162d380c5846a0312064c2bf01930d2c064cbc901930a8c064c0e50981028e08480a3825a30a2005c0ab00172304005c0210017308c005c00b014718fc051cc250147172c608400b8156002e010800b96fa002e00580a39826028e2dd80a39846028e23580a3983a028e2a280a381fe028e2a780a39832028e2978c1a8017308c005c0ab00172304005c02100172324005cb7d0017028c005c2bf00170d2c005c00b01930a84064c54501933064064c0c901bb306c06ec52b01bb018c06ecc0901bb16ec06ec1b901bb161c2b540a38156028e61180a38146037601080dd96fa037644180dd8262037606480dd9836037629580dd8ad603762c385ba8193308c064c0ff0b7502ae60e80ab97ee3092006c0ab0019024e04980e8812b02ac04a404981560122012c02501d101560558054807300e407440c381561b3205ec68d01d102ce2ca80e8815f02ac2ae40ad82ee03a2028c05101d102a605585fa806f00dc07440a783fa03a2051c0f101d1028633780e8813707f4074409781561b32043c0ab0ab90216055828a80ff120c074407b83fa03a203cc0ab06ed01d605580bc80e702ac19c406d865203a2035c32101d101a605585b080cb02ac2d0405f8f3e03a202bc6cb01d1014e36180e8809f1c5c074404b8f2a03a2022c79b01d1010e3d080e880831c0c074403b8e2203a201ac75101d100c63af80e8805b1d5c07440298156157a004c0ab0ab9000660e80018c7e0006074800180120006000802996fa00a600580298e2e00a63818029982200a614c8029805e00a660c8029805200b6513802d806200b60d28c2480530004014cb7d005300bc014cc19005300b4014c299005300a401ac03d01d900b65fb8c2480030004016c00f184900060058001803a0002009c6ed0c2d0006000801397ee3092000c0e9000300b4000c0090003002c000c0330003033c000c29900030004009cb7d0027013c009c013006b0a8c01acbc5006b07f401acc09006b0e5401ac2f9006b021401ac5a9006b11ac2a7402d801600b6019802d805a3072019c0e90067073c019c711181100b6074802d815600b6004802d865a00b6005802d853200b6000802d96fa00b65e2802d979600b617c802d802600b6604802d805a00ce11280338daa00ce31f803390ba00ce3988033885200ce0fe8033875a00ce0198035871a00ea016c0e9005b02ac016c009005b002c016c32d005b004c016cc09005b2df4016cbc5005b0be4016c299005b0244016c087005b1cc4016c63f005b07f414540138e2203a2000c0e90003002c000c00900031c44000cc0900030004009c0910027023c009cc1b0027004c016c09b005b03d4151401381d2004e05580138532004e31f801383fa004e145801381fe004e398801381b602ca000c0e90003002c000c0cf00031c44000cc0900031654000c71700031c0c000c00900030a64000c03500030004009c63f002707f4009c2270027010c009c013005b11ac03540138b8a004e06d80138d4e004e1168bca800303a4000c6d500032f24000c2a300031e84000c001002708e4223400b9822002e004800b805a002e14c800b8016004e60e80139802004e5bd8013984a004e5c680138456004e00980418c7e00c2009c0ab002703a4009cc2500273074009c5b100271b34009c01300831d5c0a9403181d200c60d08031983a00c66008031984a00c611580318d9e02b2016c00b005b0024016cc1d005b3004016c61d184900460558011827e015a005cc1d0017002c008c63f00230044016cc19005b00b4018c00f184900b624a80da8023002c008c63f00230044016c03d005b003c612401180160046008802d801e3092015c0e9005706840c84011802200ae60d802b943600ae014802b86da3092014c0e9005318fc014c5d500530f6c014cb7b00530a64014c1a100531e84014c3a9005308d400ac0e9002b304400acc25002b180400acb8d01c1004607480118016004660880118c7e004614c80118a5600463988011802200561ed8015984a00561b6801597ee00565c68015801e00560d080158b3600565bd80158d9e005654b8015804a1802008c63f0023002c008c5d500233094007cbf70e79002e074800b8532) (ReplayFast.packedGroup 6 0x6602980199812006611b801997ee005e09b8017828a005e18f8c1c800b3074002cc11000b00c4002c005002f011400bc053002f302400bc0a3002f306400bc047002f304400bc031002f011400bc053002f302400bc005002f006c00bcb95002f005c00cc82d003320cc00cc5110033006401ec0f1007b2df401ecc23007b18fc01ec081007b017401ec03d007f0384612403d81e200f6611803d908e00f6425803d80ca00f645e80e48033304c00cc019007b010c01ecc050901005e60880179846005e01e80178c7e005e00b8c24807b012c01ec137007b04fc01ec145007b02d401ec03d007f08d401c403d803600f6025803d982200f6062803d984600f605a803d850a00f617c803d807e00f614c803d807a017e015807c807f011c01fc01b007f012c01fcc11007f031401fcc23007f001401fc031007f011401fc053007f302401fcb7d007f020401fc03f00bb017402fc50f00bf0f8c069403f807e015a025cbf71849006e00d804b97ee309200dcc11003700c400dc0450037011c00dcc230037014c00dcc090037001400dc0290037306c00dc01b00970f5c025c48d0097124c025c1bf0097143c025c3e1009704a4025c059009700fc025cc13009718ec025c46b009704dc025c13f00970514025c05f009721dc025c0d7009708d4025cc2500970084025c65100972e74025c5ed00971a3c025c0e30097226c025c0b100970f6c025c5bd0097012c036c30500db20cc036c84500db1a5c036c51100db0194036c7f500db22ac126405f808e017e608805f8062017e022805f9846017e029805f9812017e002805f8052017e60d805f8036017e1eb805f891a017e249805f837e017e287805f87c2017e094805f80b2017e01f805f9826017e31d805f80be01b657f806d95f201b6188806d86a601b6608806d806201b6065806d984a01b611a810080bf011c02fcc1100bf00c402fc04500bf308c02fc05300bf302402fc00500bf00a402fcc1b00bf006c02fc3d700bf123402fc49300bf06fc02fc50f00bf0f8402fc12900bf016402fc03f00bf304c02fc7cb00bf199c02fc47900bf0d4c02fcc2300bf011c02fcc1100bf00c402fc04500bf014c02fcc0900bf001402fc02900bf306c02fc01b00bf0f5c02fc48d00bf124c02fc1bf00bf143c02fc3e100bf04a402fc05900bf00fc02fcc1300bf18ec02fc46b00bf04dc02fc14500bf032c02fcc2500bf08d402fcb9d00bf0bac02fc5ed00bf1a3c02fc02100bf0c4c02fc5bd00bf012c02fc05f00db02c4036c3db00db1a5c036c7f50609011e608804780a6011e60480478062011e0228047800a011e606804780b2011e06980478182011e023806d819e01b603b806d837e01b62498c22808f3044023c137008f04fc023c0c3008f010c023cc13008f01b4023cb95008f011c079c0e1184901b609f806d982201b609b806d818601b6002806d806201b6022806d981a01b6029806d981201b602c806d81a601b6014806d983601b6611806d803601b6246806d87c201b2029c03b00a5011600e8045808a01a205acc13016b006405ac003016b02d460e40f188620312077c0890545014e029806481db2fdc61240658062019205dc2a10ad5028e02d80a3863613b202bcc1300af0dd406540298052309201bc137006f04fc04b4029806e00a6014805786a6015e0118c12805300dc014cc1d005300a402bc1a100af010c3684029983a00a60148057806e015e02b80a39826028e00180a3817e304202bc13f00af051402bc0a900af302402bc13700af307402bc2eb00af149c02bc2a100af18f402bc0c700af0ff402bc23500af304402bc03100af2e7402bc09700af01cc02bc59300af009c02bc9e500af0db402bc46b00c100de01b805780ae028e61280a397ee307202bc0c500af015c051c2a10147308c051c14501473044051c63f01472e54051c03101472df4051c13701471514051cc190147028c05dc1a101771bcc61240a39822028e1d480a3846a028e05d832280af10fc02bc2a100af308c02bcc1d00af010c02bcc2500af2e2c02bc71d00af106402bc47100af0b8402bc63f060100de6088037982600de0018037983a00de0218037817e3092014c029006f00c4608402980ae00a660e8029805200de0218037806e304201fcc0d007f1f2c01fc019007f000c01f40558c76308a01bcc13006f00dc02ac13f00ab015c02ac03100ab019402ac0ed00ab309402acb9d00ab08d402ac13700ab0154051c1a101470084051c8b3014716f4051c84f01471b44216403780ae00de09f8037826e00de1a9803784c600de608803780aa00de59c8037814600de0d080378b8e00de1428037916600de0d4803681db04fc076c13701db0154076c1a1075503a62be8c2281cf289c07540c99126032606484008177175405dc0bb18390396000820681c32fdc5e4403f8ade00fe01f820681bb2fd406240c98016235a062cbcb0a11027e1e586b680ab015c02a40179826005e0018016810b0224042c43f075901be0d0806e807f307401fc807007f308c01fc03f010b0224042c63f016900fe403803f983a00fe612803f97ee00fe05a803f818a00fe04f803f807e0216150802a807f021401fcc25007f307401fcbf7007f00fc064c61d182100fe062803f965a00fe403803f983a00fe5fb803f816a))) (q (q (ReplayFast.packedGroup 6 0x154018c071006301dc018c1a1006300bc018c03300633064018cc1d00633354018c3cf006311c4612401180aa0046038801180ee00460d08011982200460178011802200c60188035801a00d660c8035879e3072018c013183900be0a0802f828a00be09d802f80f23042016c001005b010406f402180ca008603b802183420086005802196fa008600680218b76008660c802188d600866128021983a0086052836c801b2df4017400b9836002e006800b8016008601d8048801b01c4006c1a1001b02f4006c0390185002e60e800b8016003604f800d97ee3092005cc1b00173024005c1cf001701c4005c0a700170164005c0390017020c005c00b001b0504006c133001b0824006c3ed001b0224006c085001b02dc006c009001b3094006c1a5001b017c006c01d001b0f44006c619001b0bd4006c04d001b0274013400b9822002e60d800b816e0016057800580e601aa000c001000b2df4002c0e9000b0314002cc25000b2fdc60e40018016000660e8001802600062848001801a0006604800180020016002802191f600863e88021807600860648c10800b0264002cc0f000b3094002c02d000b0204002c055000b0014010c08b00f900160028021983a00860518021804200c61e78056805b0204016c1a101650036006802d983a00b6005802d818a00b65fb8c24801b022c006cc25001b0154006cc1d001b0204006c09b001b0034016c00b005b0264016c1db005b149c016c605005b2fdc016c019005b165c016ca97005b01ac016c0fd005b02b4016c091005b2174016c509179d0036040800d81a200360ed800d85b60036119800d88c2003660e800d8132003602a800d80de0036000800d81660036293800d811600360d0800d80fa0036051800d8b4e0036010800d86460036608800d80ea0036018800d806a0036016800d80c600363e5800d909a0036419800d905a003641a800d90920036043800d8a220036140800d917e0036035800d811e0036103800d98360036348800d86b20032031c08100c7022c031c0b300c70684031c063018f306c063c0611849026602a809981323062037c06f018f03a4063cb7d018f0314063cc1d018f2fdc612406f810201be60e806f80de031e61280c797ee027a037c05500df1514037cc1900df01c4037c49700df01bc063c5df018f0db461240bb81161a9205acc1d016b007c1b6405781b2015e60d8057983a015e029805786da015e51380b4804702ec01140038006015a061c00301dd01be001806e8183000c1d6400f801e008a05fc0d5004502f600183a6811b023401140b7817a008a05ac72f004502ce00186d080a3000c028409b8136008a058c6af0045029e0818022814708d4011409f80060a8a03dc07b0045025e150802281230d14011408b8542008a041c19b004502061a5802280fb000c1d6407780060e9a038c299004501b61a9802280cb0a9c0114061983a01861e780d880bf11ac02fc04b00bf036460c405d813e142a02ac4d90045014e02a802280971254611404780e23092022c0e7183900e601c8c22802f005c60e4033816600ca01cc003070d005e01c801797f6005a00ec0cf003b0074091403f983a00fe00c803e80870f6c021cb7d0afd00fe54b8078807b008c01ec56106c500966008bce8047304c001c0030047301460e4003983a000e02180038006008e6088023804600963638c248047008c012c043004b2dec012cc23004b2df4012c63f004b1514012cc19004b165c012c0251849008e06280228003308c000cc0d0003000c000c001182500e61e780e680533044014cc2500531804014cb8d0041009e12b8027870a022a001cc1d00073034001cc230007009c001c0010007000c014cc25005302fc608402780863072012cc11004b24ec012cb8d004b0bac012ca97004b101c04b40218282009200dc0b70e5900166118005803600160118005982600161a98005800a00860d08670800b0014010cc1900430084013c0171849001661180058036001601180059826001631d8005892a0016002802780c2009e01e802786a6009e01480279836009e29a8027826e009e09f80278072009e01f8027875a009e13c8027846a009e6088027984a009e01380c2807f006c01fc023007f0a84609403d984600f600d803d804600f6609803d86a600f60d086708043008401ecc01183900e60488039811e00e6041800880430224010c005004300a4010cc1b0043006c010c535004304fc010cc1d0043308c010c0210073304c01cc35300730a8401cc0a70073031c01ccc11007308d401cc037007301cc01ccc250073024401cc56b007309e401cc5610073009c01cc46b0bb50086011801b9822006e611801b983a006e00d8021800600860218021804200e624e8c2480433074010c01b0043010c010cc0500430314010cb7d004304dc010c145004318fc066401b9826006e00d8021834200860108039807200f61cd82a28073031401ccb7d007304dc01cc1450199008660e80ec8037307400dcc2500372fdc00dc1370037051400dcc1d00370bac00dcc130037006c010c63f00ad006e062801b96f2006e5ca801b826e006e09f801b828a006e11a801b8042006e34c80388033307400ccbf7002d00166088005984a00166118005800a00660d080198052006660d8019983a) (ReplayFast.packedGroup 5 0x304002c04d000b028c002c04b000b02ec002c6f9000b02cc002c07b000b306c002c3db000b0274002c083000b02ac002c0a9000b1504002cc09000b0724002c05b000b02dc002c00500130024006c209001b0074006c2f5004d001e02a800796fa1512000c001000f3074003cb7b000f3094003c00f002100065bd8001984a000606e8001983a00066128001801e00060018001983200060058001981a00060278001801a000644d800180aa000637c80018002001e1ed80079982001e03680078116001e03d8007811a001e055800796be001e5b180078702001e075800796c2001e0a38006801f0154007c04f001f000c007cc19001f01b4007c0bb001f022c007c527001f306c007c051001f01ec007c0a1015d0006027800180aa000604b800180da0006293800180f60002001c003001f0684007c00f00273074009cc2500272fdc009cb7b002700fc2cb400f8006003e0d0800f984a003e60e800f8022003e005800f981a003e016800f802e003e02a800f8032003e5fb800f80c2003e1e7800f86fe003e60d800f8c06003e32e80228007000c007cc25001f3074007cbf7001f003c009c0b30189000e5bd800380aa000e00180138086004e051801380523072000c0010171003600086aa80173044005cc2500172e34005c01300173074005cc250017002c006cbf7001b00340624013984a004e1ed80138016004e02a80138afe004e5be8013983a00465fb80c4801b002c006cc25001b0154006c065001b0034008cb7b0023036c008cc19002311ac008cc1d00230054008cbf700232f24008c0a300230be4008c02b0023007c1b6400b80da002e00580119822004602a80118042004660e801280170044005c00b0037015400dc071003701dc00dc1a1003701f400dc0a30037304400dcc1d0037309400dc025003700bc00dcc19003702ec00dc6eb0037012c00dc0eb00370f6c00dcb8d0037006c018c42700630254604402f80aa00be038802f984a00be008802f80ee00be0d0802f808a00f2012c00b004b14d4012c0b1004b3024012c03b004b0154012c071004b3094012cc1d004b0044012c077004b0684012c02f004b0024012c07f004b0db4012c0b5004b024c012c279004b0b84012cc19004b0914012c00d004b019c012c04b004b2fec012c391004b01742f6401180020046005801180aa0046038801180ee00460d0801180fa004605180119822004601780118062004600880258a6a009660e8025801200960348025806e009627f8025879e009660c80258176009600680258dd6009646680259136009648e8025804a00ce593804680230044018c00b0063)) (q (ReplayFast.packedGroup 2 0x60018001983200060038001801600066068001800a0006612800181ba00060008009805a0026175800980a600260368009800a002600180099832002661280098df20026045800987b600260468426800b3094002c003000b3064002c007000b3074002c011000b0154002c08b000b01b4002c0bf000b) (ReplayFast.packedGroup 0 0x6088001984a00065c68001983a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000102000000000000040020101000000000500200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000102000000000000040020101000000000500200002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000102000000000000040020101000000000500200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 58, 96, 104, 113, 126, 181, 188, 220, 248, 253] 0x2100000010000000102000000000000040020101000000000500200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 52 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
