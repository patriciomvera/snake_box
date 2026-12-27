import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 3211615) (lf 141839281733636) (lf 141839281733636)) (lf 89464347826477860678582280) (lf 918844288368394372) (lf 1080992019110232232)) (node (node (lf 1433735) (lf 12482723845) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 13758980293) (lf 62129856716849)) (node (node (lf 102815008792731) (lf 13422362641) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1777753) (lf 141304224686273)) (node (node (lf 106113677893785) (lf 131953878499386) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 127008023044291) (lf 876589)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 14027448519) (lf 9445818464106941382832)) (node (node (lf 2214830101) (lf 17046683665) (lf 2214830101) (lf 2214830101)) (lf 864792845495894168) (lf 1117015867454455960) (lf 3260675)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 123709622460577) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 128107668906183) (lf 69826438324327)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 17249050845)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 68725987057693) (lf 3244301)) (node (node (lf 56628003282983) (lf 15436824678) (lf 56628003282983) (lf 56628003282983)) (lf 35738356162593) (lf 1612349146650951718) (lf 3440955))) (node (node (node (lf 1417349) (lf 3506559) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 129206375243971) (lf 131407411994831)) (node (node (lf 88520954929301) (lf 16107233392) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973103861782) (lf 729109) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 14362787894) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 123710025195735) (lf 3490073)) (node (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (lf 141300197630113) (lf 7584161865) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 1630279) (lf 7449960491)) (node (node (lf 1695919) (lf 13422362629) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 14832738501) (lf 132507192074449)) (node (node (lf 120409073885339) (lf 1786001) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 123709622509769) (lf 141303956119745)) (node (node (lf 8264866511433774596240) (lf 109964048269376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705591) (lf 53332690051161) (lf 3457321))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (lf 58827026554915) (lf 8486466157489772093574) (lf 8389533773)) (node (node (lf 1946361877) (lf 16912449541) (lf 1946361877) (lf 1946361877)) (lf 91880723694654925561987088) (lf 14966972619) (lf 17249018089)) (node (node (lf 6241361941) (lf 102264782405656) (lf 6241361941) (lf 6241361941)) (lf 34638576050203) (lf 122610245001371) (lf 3416479)) (node (node (lf 3020234789) (lf 16644636744) (lf 3020234789) (lf 3020234789)) (lf 140200551866551) (lf 9445746397716005126304) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430763) (lf 128107668971721) (lf 69826438291535)) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (lf 4094107669) (lf 123709085573321) (lf 2089087)) (node (node (lf 6375612447) (lf 14362673192) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 139103322218715) (lf 3162383)) (node (node (lf 56628540137507) (lf 16913219708) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779502624) (lf 130857454854342) (lf 3350935))) (node (node (node (lf 1679533) (lf 1089543) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 129207314800843) (lf 140203773452495)) (node (node (lf 119309428007063) (lf 16912539772) (lf 119309428007063) (lf 119309428007063)) (lf 101717107859607) (lf 5973254165) (lf 141304359002353)) (node (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 123710025162959) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 139653681234026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595480224) (lf 136905372803303) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 113812943986883) (lf 15973834922)) (node (node (lf 270353) (lf 1785861) (lf 270353) (lf 270353)) (lf 12819226791) (lf 5436465223) (lf 141303419314385)) (node (node (lf 120409073868947) (lf 15704342545) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 119311441666201) (lf 9482770504547611443392)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 12986944728738600517664) (lf 3244331))) (node (node (node (lf 1122439) (lf 3539307) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 99135754491495030974873608) (lf 13429788193594112835628)) (node (node (lf 85772108734596) (lf 1187847) (lf 85772108734596) (lf 85772108734596)) (lf 106114751783085) (lf 16040845519) (lf 16712016057)) (node (node (lf 12684861595) (lf 14630977560) (lf 12684861595) (lf 12684861595)) (lf 1414163272302936090) (lf 999920078253801626) (lf 3547567)) (node (node (lf 774711505958748292) (lf 15034138720) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551833759) (lf 565285) (lf 3506487))) (node (node (node (lf 368669) (lf 3441021) (lf 368669) (lf 368669)) (lf 368683) (lf 8560262138234951729288) (lf 132507192090831)) (node (node (lf 7896026205551422750854) (lf 1785991) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328549068820) (lf 132505178579145) (lf 210015244501054)) (node (node (lf 6375596055) (lf 128654135607336) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 139103322218701) (lf 3293455)) (node (node (lf 88859811120685952352403462) (lf 131956428636256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421857) (lf 130857387475110) (lf 3473729))) (node (node (node (lf 647185) (lf 1089553) (lf 647185) (lf 647185)) (lf 3288719399) (lf 1053962173398212802) (lf 8855513644349823500462)) (node (node (lf 7969714099905612644488) (lf 10201735192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 122610110881943) (lf 141304358969569)) (node (node (lf 53328528777241) (lf 139650191573046) (lf 53328528777241) (lf 53328528777241)) (lf 1135012671898730652) (lf 122610245099727) (lf 3211553)) (node (node (lf 1384489) (lf 16913465468) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 136904835915945) (lf 3211601)))) (node (node (node (node (lf 73733) (lf 3457381) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 127007486189767) (lf 925803)) (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 6375989319) (lf 1153054011731804368)) (node (node (lf 2214830107) (lf 2031633) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 136904298930329) (lf 3195139)) (node (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 141302345490641) (lf 3211569))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 128106595147973) (lf 69826572574823)) (node (node (lf 1252030385236402182) (lf 11275395112) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 132504104607919) (lf 62128917192783) (lf 141303956054201)) (node (node (lf 14832378013) (lf 131951596797976) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 6510321741) (lf 3227913)) (node (node (lf 1368103) (lf 2031830) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 1612349146718330918) (lf 3277113))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 181424653697099) (lf 132507192058031)) (node (node (lf 48932092846103) (lf 15436144742) (lf 48932092846103) (lf 48932092846103)) (lf 34638441930775) (lf 8855378520966094717072) (lf 141304358756543)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 1826911) (lf 3277079)) (node (node (lf 100617059377319) (lf 128658296356966) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 7047274537) (lf 3342663))) (node (node (node (lf 1302673) (lf 11274616837) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 663629) (lf 1974385)) (node (node (lf 7969822190145161560200) (lf 12215001142) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543159) (lf 122060287959190) (lf 141304224751857)) (node (node (lf 87046201075363972919820304) (lf 14631256122) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244535) (lf 140202699612319) (lf 3457315)) (node (lf 89462576903014139050622984) (lf 5167980613) (lf 132506789159081) (lf 3424597))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 89464347826477860678565896) (lf 109964384813188) (lf 1117020816129196200)) (node (node (lf 1695879) (lf 12483338298) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 14832738507) (lf 7583965233)) (node (node (lf 120407194837147) (lf 1753105) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 6510288969) (lf 141304224555201)) (node (node (lf 123708011454621) (lf 16644522042) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 9371954918370892693662) (lf 3375401))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 127008023109831) (lf 1024113)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 14966989007) (lf 1153054011328954544)) (node (node (lf 4093911069) (lf 17046839422) (lf 4093911069) (lf 4093911069)) (lf 1116998273120665752) (lf 122610379350219) (lf 3293443)) (node (node (lf 2751766563) (lf 126457259802696) (lf 2751766563) (lf 2751766563)) (lf 140200686117023) (lf 9445746397716005191888) (lf 3473717))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 128107132035269) (lf 61030076833839)) (node (node (lf 118209782161559) (lf 12885426183) (lf 118209782161559) (lf 118209782161559)) (lf 7084346957107568115856) (lf 101553901350691461298487312) (lf 17249050813)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 8389369933) (lf 3260685)) (node (node (lf 56628540153895) (lf 15705260138) (lf 56628540153895) (lf 56628540153895)) (lf 96716463925156082222497824) (lf 131407277777095) (lf 3473723))) (node (node (node (lf 1679493) (lf 3539327) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 129207314784459) (lf 131407411994799)) (node (node (lf 101715631349911) (lf 2031623) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674501730326) (lf 761925) (lf 1153061708313116862)) (node (node (lf 14966579351) (lf 14631223350) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 123710025195727) (lf 3522841)) (node (node (lf 127005875298467) (lf 131957099724906) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 7584161833) (lf 3490121)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 56630151028807) (lf 1630363545428901930)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 990906280989769924) (lf 132507192074417)) (node (node (lf 102815008776339) (lf 15033171985) (lf 102815008776339) (lf 102815008776339)) (lf 11511056563710617518104) (lf 136904298930391) (lf 141303419248833)) (node (node (lf 8265006124671624773776) (lf 14362869824) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705583) (lf 53332690051105) (lf 3522857))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 8486466157489704943750) (lf 8389533741)) (node (node (lf 204821) (lf 16912523388) (lf 204821) (lf 204821)) (lf 91882494582086001678942224) (lf 16040714443) (lf 17249018073)) (node (node (lf 85837127663781805736280084) (lf 105563317338136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455803985946) (lf 122060556427466) (lf 3449251)) (node (node (lf 335909) (lf 138551887888456) (lf 335909) (lf 335909)) (lf 140200551866543) (lf 9445746397715736690848) (lf 3408183))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (lf 1417261) (lf 8560262142083443769540) (lf 69826438291503)) (node (node (lf 118209782210711) (lf 1753095) (lf 118209782210711) (lf 118209782210711)) (lf 4093943829) (lf 132505178595529) (lf 69826438225983)) (node (node (lf 4228112411) (lf 14631108648) (lf 4228112411) (lf 4228112411)) (lf 4094124077) (lf 123709890977949) (lf 3211535)) (node (node (lf 56628540203047) (lf 17047437438) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238511067168) (lf 130857454854310) (lf 3375425))) (node (node (node (lf 918828892453732484) (lf 1106053) (lf 918828892453732484) (lf 918828892453732484)) (lf 846773498580123812) (lf 129207314768067) (lf 140203773452463)) (node (node (lf 119309428007061) (lf 17046683655) (lf 119309428007061) (lf 119309428007061)) (lf 105015642742935) (lf 6241689621) (lf 141304359002337)) (node (node (lf 35736342749209) (lf 131953610063926) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 140202833862871) (lf 3277083)) (node (node (lf 8486322021408760414342) (lf 16644964464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933327044768) (lf 132506789404873) (lf 3244363)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 128105521160357) (lf 118210990497987) (lf 130857655943338)) (node (node (lf 401425) (lf 1785989) (lf 401425) (lf 401425)) (lf 16040452263) (lf 6376005711) (lf 141303419314353)) (node (node (lf 837756402579759250) (lf 15704662122) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 136903762043033) (lf 9482761497348356702400)) (node (node (lf 2885984291) (lf 128655746220096) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 12986944728738600452128) (lf 3260715))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 1237015) (lf 10200743943) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 8781650092566125297862) (lf 16711884985)) (node (node (lf 14832345243) (lf 123155503644696) (lf 14832345243) (lf 14832345243)) (lf 1414164371814563866) (lf 120960977551514) (lf 3383707)) (node (node (lf 92370051022980) (lf 15436791910) (lf 92370051022980) (lf 92370051022980)) (lf 7084410014100092207262) (lf 195720049623076) (lf 3522871))) (node (node (node (lf 630813) (lf 3506557) (lf 630813) (lf 630813)) (lf 3288703013) (lf 8560262142083443769480) (lf 132507192090799)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 169328817504276) (lf 132506252353741) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 4362575917) (lf 139103322218653) (lf 3326223)) (node (node (lf 96218610196643) (lf 16644833376) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 1908841) (lf 3522881))) (node (node (node (lf 385055) (lf 1187973) (lf 385055) (lf 385055)) (lf 4228259887) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 7969822190145161576596) (lf 11274616849) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 119311441649815) (lf 141304358969537)) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (lf 1135011022429847708) (lf 140202699612375) (lf 3277089)) (node (node (lf 26940786663461) (lf 17047683198) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 128108608430249) (lf 3342673)))) (node (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 127008023060679) (lf 8389533803)) (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 7449731143) (lf 1153054011731804336)) (node (node (lf 1946378261) (lf 2031761) (lf 1946378261) (lf 1946378261)) (lf 136902151184553) (lf 136903761928345) (lf 3219847)) (node (node (lf 11476967587) (lf 139650862661696) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 123710025113761) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 119311039013063) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 12214255623) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 53331750395977) (lf 1153058409375531192)) (node (node (lf 12684861589) (lf 16644243480) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 8389402717) (lf 3293449)) (node (node (lf 30239321546787) (lf 16913186940) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588483047582) (lf 13208364209916567142438) (lf 3309881))) (node (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (lf 368677) (lf 120410416455883) (lf 140203907735759)) (node (node (lf 84628054252200188107210772) (lf 15704342535) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307581975) (lf 8855446076609906966672) (lf 140754603065566)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 69825498701903) (lf 3408153)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171361) (lf 62129454243913) (lf 3375433))) (node (node (node (lf 1433745) (lf 11275378728) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 630853) (lf 7584211049)) (node (node (lf 1269787) (lf 12482723857) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 118761685827734) (lf 141304224751841)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244511) (lf 140202699579599) (lf 3522851)) (node (lf 89464347826477860678582308) (lf 598085) (lf 136904835670185) (lf 3473749))))) (node (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 112163408068740) (lf 1117024664621220008)) (node (node (lf 1433759) (lf 12885426181) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 1753233) (lf 102814874558611) (lf 102814874558611)) (lf 4362543145) (lf 6510288921) (lf 141303956250849)) (node (node (lf 123708011454617) (lf 138550948364346) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3408169))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 7896134315035445444742) (lf 925773)) (node (node (lf 84672462880915) (lf 2031621) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446957) (lf 16040730831) (lf 2072825)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 122610379350171) (lf 3326211)) (node (node (lf 2751766563) (lf 128656283091016) (lf 2751766563) (lf 2751766563)) (lf 105015911309487) (lf 8302034753247350751392) (lf 3506485))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 128107668906181) (lf 69826438324303)) (node (node (lf 100615985488019) (lf 12886007872) (lf 100615985488019) (lf 100615985488019)) (lf 8855234388183685070992) (lf 114912858317001) (lf 16980353213)) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 8389369885) (lf 3293453)) (node (node (lf 30239724199971) (lf 16107913328) (lf 30239724199971) (lf 30239724199971)) (lf 11806208975238779568176) (lf 128108608413863) (lf 3522875))) (node (node (node (lf 1417373) (lf 57349) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 120410416439491) (lf 140203773485263)) (node (node (lf 101715094462601) (lf 2031751) (lf 101715094462601) (lf 101715094462601)) (lf 1396149973036613654) (lf 761877) (lf 140203706269886)) (node (node (lf 14966841503) (lf 123157516910646) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 140202833862875) (lf 3162395)) (node (node (lf 127005875364007) (lf 16644915306) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545776) (lf 7047028777) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 1468216364308684806) (lf 131407411765419)) (node (node (lf 1187857) (lf 1753093) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 1695823) (lf 141303419363537)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 123709622509721) (lf 9482770506747171569856)) (node (node (lf 8265006124671624741008) (lf 14631305280) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705567) (lf 12986944728738600517712) (lf 3162411))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 1646665) (lf 1024077)) (node (node (lf 237589) (lf 17046683653) (lf 237589) (lf 237589)) (lf 91882494649641645491191824) (lf 14966972615) (lf 17249018041)) (node (node (lf 10805813403) (lf 109961363914776) (lf 10805813403) (lf 10805813403)) (lf 1414164371881812010) (lf 999920078253801626) (lf 3482023)) (node (node (lf 368677) (lf 139651399532616) (lf 368677) (lf 368677)) (lf 140200551866527) (lf 9445746396616225063072) (lf 3424567))) (node (node (node (lf 368657) (lf 3391869) (lf 368657) (lf 368657)) (lf 3288703019) (lf 7969930299079227113608) (lf 132507192090855)) (node (node (lf 6715326495144419672198) (lf 1753223) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 169328817668132) (lf 132506252353743) (lf 210015244632158)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 4094124061) (lf 139103053766861) (lf 3244303)) (node (node (lf 88858040197222780681601030) (lf 126458870415456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208974138999439392) (lf 1071984270166769830) (lf 3408193))) (node (node (node (lf 253969) (lf 139269) (lf 253969) (lf 253969)) (lf 1433647) (lf 981897982156300482) (lf 9372026984762366017742)) (node (node (lf 101715631349897) (lf 17046757502) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168998) (lf 1531274456746983444) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 16644489270) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787617948) (lf 123710025162911) (lf 3440925)) (node (node (lf 8486322024707362447494) (lf 138554572243056) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602263833815416992) (lf 132506789404841) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222793) (lf 127007083520195) (lf 15772237994)) (node (node (lf 663569) (lf 15033171973) (lf 663569) (lf 663569)) (lf 16040583343) (lf 7449747535) (lf 132506789224625)) (node (node (lf 981871590655615122) (lf 16107044881) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 136904298930377) (lf 3162371)) (node (node (lf 2886000675) (lf 131954281152576) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 12986944728738332016672) (lf 3309867))) (node (node (node (lf 1368199) (lf 3342701) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 99135754527527676485877768) (lf 62129856929895)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 1712209) (lf 141303956185305)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 122060489179290) (lf 3178761)) (node (node (lf 94569074278532) (lf 15705227370) (lf 94569074278532) (lf 94569074278532)) (lf 9371810785588751548590) (lf 1892455) (lf 3178809))) (node (node (node (lf 630829) (lf 3539325) (lf 630829) (lf 630829)) (lf 4094042157) (lf 8560262142083443753096) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674337337364) (lf 132506252353737) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 16644374568) (lf 10805829783) (lf 10805829783)) (lf 4362575901) (lf 1135028616763637916) (lf 3211543)) (node (node (lf 100616656707747) (lf 138553498501216) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 7584161895) (lf 3547567))) (node (node (node (lf 647199) (lf 10200743941) (lf 647199) (lf 647199)) (lf 7449485359) (lf 630859) (lf 9372026984762097385646)) (node (node (lf 7969822186296669536392) (lf 11275477032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 122609976533143) (lf 141304358904033)) (node (node (lf 53330676293657) (lf 109963645616186) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671898615964) (lf 122610245099679) (lf 3359011)) (node (node (lf 31338833158153) (lf 139654889193596) (lf 31338833158153) (lf 31338833158153)) (lf 111063963566275) (lf 136905372803273) (lf 3375445)))) (node (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 118211393151171) (lf 1024107)) (node (node (lf 1712273) (lf 15704342533) (lf 1712273) (lf 1712273)) (lf 62125695688745) (lf 7449862223) (lf 1085498367650955440)) (node (node (lf 4093878299) (lf 16912449553) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 1008925627905540248) (lf 3227907)) (node (node (lf 11476983971) (lf 14362935368) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 123709890961569) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 128107132035271) (lf 69826572574799)) (node (node (lf 118207768879251) (lf 12214919222) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 62128917192781) (lf 2072701)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 6510321693) (lf 3178765)) (node (node (lf 56627600613411) (lf 17047404670) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 1612345848116068390) (lf 3359035))) (node (node (node (lf 1679505) (lf 3441023) (lf 1679505) (lf 1679505)) (lf 499757) (lf 129206509478091) (lf 140203907735727)) (node (node (lf 84628054252196339615170568) (lf 15704580202) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437260579666835849238) (lf 8855446076609906933904) (lf 140754603065534)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (lf 95509714830349899919622172) (lf 69825498701855) (lf 3424537)) (node (node (lf 127005875314855) (lf 16644882534) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 62129454243881) (lf 3408201))) (node (node (node (lf 1695889) (lf 12214255621) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 761933) (lf 7584210993)) (node (node (lf 32437673631771) (lf 12885426193) (lf 32437673631771) (lf 32437673631771)) (lf 3825655833) (lf 999917878962077846) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956091) (lf 140202699579551) (lf 3211559)) (node (lf 89464347790445215167578120) (lf 630853) (lf 1117024664621465800) (lf 3490133))))) (node (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 112163609419908) (lf 1925227)) (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 14832771277) (lf 141303419363561)) (node (node (lf 120407060603027) (lf 1785873) (lf 120407060603027) (lf 120407060603027)) (lf 4362543129) (lf 5973286937) (lf 141303956250817)) (node (node (lf 7084274890716363292816) (lf 139650460008506) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956063) (lf 1843297) (lf 3424553))) (node (node (node (lf 1613957) (lf 3506535) (lf 1613957) (lf 1613957)) (lf 32438613270563) (lf 8486430125394151096454) (lf 925741)) (node (node (lf 1220629) (lf 2031749) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 13893198023) (lf 2064632)) (node (node (lf 4093878293) (lf 100065759117336) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 121510733373595) (lf 3350935)) (node (node (lf 303139) (lf 131954818023496) (lf 303139) (lf 303139)) (lf 105015911309471) (lf 9445746397716005191840) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 128106595131529) (lf 69826438324271)) (node (node (lf 118208171532435) (lf 13422362631) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320592) (lf 132505178595533) (lf 140754468700348)) (node (node (lf 4228128799) (lf 109962437656616) (lf 4228128799) (lf 4228128799)) (lf 4362575931) (lf 123709890977997) (lf 3326221)) (node (node (lf 56628003266595) (lf 2031834) (lf 56628003266595) (lf 56628003266595)) (lf 11806208975238779568160) (lf 131407143297191) (lf 3178813))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 129206509461699) (lf 140203773485231)) (node (node (lf 119307280507017) (lf 16912449543) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091735) (lf 565269) (lf 141304359002361)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 123710025195679) (lf 3195163)) (node (node (lf 6715398561535624495238) (lf 138554169589866) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595545760) (lf 62129453998121) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 1468229558850871302) (lf 15973834954)) (node (node (lf 139273) (lf 1753221) (lf 139273) (lf 139273)) (lf 16040452267) (lf 5436465227) (lf 141303419363505)) (node (node (lf 120409073901723) (lf 15436226662) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 136903762043081) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 106389051217826615441096736) (lf 3195179))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 99135754527527676485877828) (lf 1024045)) (node (node (lf 85771907383428) (lf 17046741118) (lf 85771907383428) (lf 85771907383428)) (lf 91882494649641645356941328) (lf 16040714439) (lf 16712016089)) (node (node (lf 10537361557) (lf 14362542104) (lf 10537361557) (lf 10537361557)) (lf 1414164371881811994) (lf 122060556427418) (lf 3514795)) (node (node (lf 95119098552483) (lf 1786070) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 860197) (lf 3473719))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (lf 3020251173) (lf 8560226109437932765320) (lf 140203907735787)) (node (node (lf 7895918115861830975622) (lf 1785863) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 169328817668116) (lf 123709085556937) (lf 210015244632126)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 8389107771) (lf 139103053766813) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 128657893703776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 127558852591782) (lf 3440961))) (node (node (node (lf 385041) (lf 1187845) (lf 385041) (lf 385041)) (lf 3288719403) (lf 1053955576194228418) (lf 9372026984762366017710)) (node (node (lf 6789122479188201341064) (lf 10200743953) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 122610110881991) (lf 141304358969585)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 1135012671898730668) (lf 140202833862863) (lf 3178785)) (node (node (lf 8486322024707295297670) (lf 139654083887216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 136904835915977) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 118211393167559) (lf 130857655943338)) (node (node (lf 1187977) (lf 15033475168) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 5302214727) (lf 141303419117745)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 123709622395033) (lf 3187075)) (node (node (lf 1306066984232058915) (lf 16644571200) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405471) (lf 12986944727638820388896) (lf 3178801))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 99135754527527676485861384) (lf 69826572574827)) (node (node (lf 1252017190694215686) (lf 11274616839) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 132503030849705) (lf 53331750412361) (lf 141303956185273)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 1810525) (lf 3211529)) (node (node (lf 94569275629700) (lf 16107880560) (lf 94569275629700) (lf 94569275629700)) (lf 9371810785588751548574) (lf 1612349146718330950) (lf 3211577))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 401453) (lf 1663051) (lf 132507192058063)) (node (node (lf 48930482233367) (lf 15435874311) (lf 48930482233367) (lf 48930482233367)) (lf 1499191) (lf 8265082710607389065360) (lf 141304358887615)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 8389140541) (lf 1135030266232406172) (lf 3227927)) (node (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 7047274569) (lf 3211591))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 6241787981) (lf 9372022478413690945710)) (node (node (lf 7969822190145161576584) (lf 12214255633) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 122060287959238) (lf 141304358904001)) (node (node (lf 87045020344130017658339344) (lf 14362820666) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 140202699612367) (lf 3424547)) (node (lf 57728185999397) (lf 1613893) (lf 136905372803241) (lf 3391829)))) (node (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 127007486173379) (lf 876621)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 14027448523) (lf 1153054011731607728)) (node (node (lf 6241361947) (lf 16912621692) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 1117012018962432152) (lf 3252619)) (node (node (lf 93469629776035) (lf 14631370824) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117047) (lf 123709890896033) (lf 3391797))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361715875) (lf 114912455614601) (lf 69826572574767)) (node (node (lf 100615985504407) (lf 12482723847) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 62128917192777) (lf 208915598639164)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 68725987057741) (lf 3195149)) (node (node (lf 30239724216359) (lf 15034171488) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260913) (lf 13208364209916567142438) (lf 3391803))) (node (node (node (lf 1286277) (lf 3473791) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 120410282221763) (lf 140203773485287)) (node (node (lf 84628054252200188107194376) (lf 16107044871) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973103861798) (lf 729157) (lf 140754602934462)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 1576312652513787934) (lf 3473689)) (node (node (lf 100617059360931) (lf 138553901154406) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728433) (lf 57731273269289) (lf 3424585))) (node (node (node (lf 1302663) (lf 12214902838) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14027432139) (lf 62129856913489)) (node (node (lf 155033153011739) (lf 12886089792) (lf 155033153011739) (lf 155033153011739)) (lf 35737953558569) (lf 122060220711062) (lf 141304224686305)) (node (node (lf 123708011454623) (lf 128655343566906) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3227943)) (node (lf 89464347826474012186542088) (lf 112713432342723) (lf 1117024664621465768) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e453e887d0ab222b416c86d08e5b201440c872d0ff60bdc5478503111a222456a85fb10fa0bec43c486d85ee1aec06a88750e53144c446471f85b6229438f82f705f221f4394888c90cf2994425472981aa21d4059886f10ce144c56942db914a0b6c394888c8f07193c521472981aa21d400e801b0a261ca435d82d10f461cb440c88048e53035443a85130166007400d8317063a21f444282d10f3a1ccc42b84f90e52156444a8a7d10ca22b216dc8a501660b6c43688950e121bec38286f1110a22a445088ad153a0ddc3c1486d8e3e1ca64368a60892b213c3c242db81aa21d400e801b062e0c7418f86b710fa221443c82d10f3a1e7c399872910ae1e143e682db115a0e0c54186cf0372070c31985cb11310b6e00e80190dde228415381f905b61b9c24a83c490db0d5c29d801d00362bda432c3830da1207e5268812900b174c57840d581aa229224ac3571151124e2498494803f007c00d8a8c8ea72014393c0770e4e1d4a3fec34f065d1cbe40f88590fb5035644680d501661cbc3fe850b0a1e22544448a8f0ff60bf4184872d10fa21e440c8a891132175c57847fd85ee2b5417e887c8f8f2b3c276478b803e006425f85db0c722bb421b472f911a03543c5850b112a2a3c3fe872f0f4a2972395c7a1065e1cac3e0478b911a0354059801d00360b443d2872f0ffa2b1c54788948f070e0c177887c8e3f221437e87071152188c45040d982220d0a06ac0d51149035e398878a81ab223406c8501016603544428abd0e3e21f406b82db0f8d1c7e1888ad481af036455e8a551505035644680d90a0202cc436886501aa21f456a831510f2141444a8ab7115a2a941bb814f070a02e43ab871f05ea1d340dc807701ae123453f873310ae1e0c44c8ab18c921b323c1c86f10ce07943c14aa595622a9444c4ab18a0213ec20d8ab28f0f21143c34aa58a022b5418a887909f215642ec8af10da22a1653288128f072a1404540d7803a006c00c87830f3a07e41df82d481ab223406b80d506ee0e0c45686df0ad62ae206ac0b31562036428080b30d4a13e406a88a881af036406b8aa507062aec4564af785aa2bd64ff86be954b007400d8af5115a2a944548357078e2b3416a4af58a0a225437d870511522a744504af3883613ea578c01f003a16ca4ffc9ff0f412bbe31c85b695db29a43674aeb8c7217542dc4ae987260bba573c1dd0b952b962bd8ae38cd21b6a570c41b0b912b7e17b82ee95bb1b34403ca65100d2b6e00e801b0032037c16a8ad995961d6a56bc1b905e92b56437886715a713e427d82f105de05942568ad18522022a567c7f90b2e1cac4054a299452215a566cacb0f99125624a86cc953f1e7439988570d991f1e00e801b153e296c3c2435d8f8e0d7254fc5011566007400c8a9f0d760c6c27d8879083607fc2ec8898953f007400c85d30bf62a7a565c84f0f3d2b2628484f8958f2244562c56109f12ac655b88ac94ab29544524aaf89aa17e43514a558a0206e428388891562295435d889906362aba561c7dd102b213c40a4ac1942a1e0a3b0c8110ec12af62828abc957f217439587ad05bd2af644a870911492aee3788ab98a0a22522e0c6410b811ea63d488590f9503562ac835701aa1b4255bc5010a0a29f444a4ab1837229545584ab586ae0f1a3b2c8470ec92ace2838888956322642fd8aaf838621e2556c16507752aae28584f895531b4424e86ce954f0e0c16f47678ad61b7a3a5c8490ecd1a0e1e586830b291c6e03b871b0e952a9637388a495470b041f54aa18ac611a42984a9f83fe21e254ec01d00360d5c16a879d0f3e1ccc39488570f9a1b3c54dc67d07892a66266869e952f0d2435f4a958f4607fc3c4c72d0f112a4e2b884690a692a461b1833c951f007c00d86a511522a3629d84ec909b213c4264a8b94ca1e72544c315150f07741784a858ada13e2541c01d00360b4416f8a81942a1e7253fc55909f129f62b584f894f715d427f4a79862a0bc253bc46b0a691e9e39887a694eb0c6c160822094e7195436d4a718f3a29be39988570d9d29b61b4806a94b7213c52d4a6b8e5e1ff23fbc84f0fed29a653287da94cf28cc3d14a6590b2215a531c57309fd1dfe421877e94c31a944544a5f865a1ef639987bc94bb007400d82d094b71e7c16847e38e5e1f8a38dc71b0ece03fa52cc41b0b9d295e20485b694ab106c2f785ce8f271dac41b879294a70d3c1664a5185f6070c16885bd149f1e74526c859103d292e1fd85b281ab215c42e87330e561e743e587ad059e0f1c06a82e0948b12bc5224a498486185a523c1d70be2173a522c2950115290e37786da948308cc19f4a3f8cb61ba436d4a3d8f5e209641f882494770ce429a4a39875a15f43724a0b94162752517c73d145d28de088852e946b0e5c19e4a338e5a2062518c1c305bd28be3138056945b1b0436d4a2b8c9e1b72514c7330fe9289e2a6806a944b144427d4a2389561852510c74b143f015c39fc71b0e7d287631a85b88e2b1c540004a1b88d6185250cc0ad142f000402b8715108e1cf250ac8590f51284e2348a118aee14aa507c3890d9d283620d84f694171a944e94a0988ca0fd2503c1c90396281600080770e3221243a54a038e9601da500c62313a127fe395885093fb0fc430749fb881216f24fcc0c309f527de4ee85d513d5) (ReplayFast.packedGroup 6 0x2eca5bec03716f92eae18f8baa96f70c3c5bd4ac78e062b1a05bc02b016d0ab604982ac8557024c15542af81260aba0bbc09102ed05e604881788553024c15440b9805602e20e7c02d039d073601681cc83a300b40e8440d805e1032207c02f081d00fe00c803e807b006401e44c3812a130a260c0950981010600c8040975f09845d74b2f8a262cba55bc027156d137604e84dc885700dc2154425806e1092214c0370851109e01b84268807009c20140498062012226bc09d09ad136e04e84da89b3027426c40af804602ba162c09b05890b0e04d82c2830f02640c3418d81320632022c0310089011e0188046831302640c44a45806e2912066c0330199033e01980ce83db00d40f641e7806a079a068c03301a102c601180b0858f026c16341b7804a06da0c5c099031507ae01a81ea83df00d40f741e9806a07a2202c027080910060138400880f009c20341b5804a06d20d9c025036506c601281b0972f02645cb4bb180462ec25b6c48116d90dc6013837097d7142c27b4be982ea0c1c1e34be7827e155c5f2c06906e92f8e02180f697c3108c2e8451f8b52168c0c2851e97bf11a43074bdd8962128c35044a58d3612943514bdb8c661a6a5ecc4690cc2183a5ebc469096520be41f882e97ab106c27f4bd3808603e25e8c10f06792f3e16687a1908a1e82415c84f10552f3609683e69797057c19e4bc989a616a25e3c23b06751d263a48076978b159436f4bc38ab212d42ca4bc18a820d6c35f4bbf850209fc16f4bbd87222eee2ae86d0907b04a4167474580ae200c3a245a18b421a8a406c83d107e20325dcc15907d51c6638c8000976f0aa439fc0570e7e1e625dac24106752ece2fd851b0d752ec6050812f015d2ebe0cd81b4975b067419d4bab8086146c07b4ba985c606840dc821a974f18cc3724ba5839216e25d1c5fb1743143c35d4b9f8c821b325cec24306752e6e20984fa973315cc3724b9782a604b40c44b9582d216525c9c17f021e059a5c8c2c10d352e3e3848b8d8bf61aea5c5c28b0c212e260ee82ec9047211441185b8970f0e241974b85941e1b3c5c1c37d12b90ede0f182f4876b0edc04283b48247214440585410d7e048c2c84b81929a27444eb897b054e0df41e24b7f884a1284257869c96fb0e9c52245538aa2154c035436d80ce01a41b64b7b873a02fc1774b7992fe0d244c94b7785fe0de416f4ac3958610ca568c03515a12dd632e83ab0db92dce143869a96e30a1c34f4b6f91ca022a3a4c8470e912db61f8846e96d70ea417a4b698dce1b6a5b3c2430c292d8e326869c8ff321143fc4b6188d6183a40bc845102d017648d86a500b91d76422875c954b2d8442f405d954a246c482805900ba142c2ab4b5f878e1ea41704aa5962a241448d84f901662a9447c891f013a026402c805d0a6e155c2d586f10e12248c47f8b1387062c1657b82f916c52a9648f890512362c5429b8b5f0b0e142c5528b2f0e1223c447f86a906ae02ac1838af710a221143d082d51626068458288f4965b176459647df908a1f7a5b2c64116492d8e42887ad05c10b6e31982da8f671f543d94b61904a16da5afc05900ba155a3e9c01101461f4a5aec65f0db52d6e1fd84ec96b306ac1684a738dd229ca5abc5d515de2c7c3684b55963e1b325a9c09d0136187434e864d12252d463828b38969f075c2e54b4d8c66183a5a5c37705d92d2641f883c968f12fc2174b4586fa1b3a3a6c74d00ed2d0e380869e90231bb444c480f9022203a5a0c01102221f4a59fc31107d52cf61a786be96232c444894b3b8c661a7a59cc623122d2cde35f81ab10aa1e9c1664b358cea183a599c8670d7d2cc64268808965f026404b80c3062e03da31ac6350b6d2cb60d585b296571a1c3074b298c661b32593c0ab05a12c960e185b89647140c25f858c962b1c5c58a4b2187062afc43247ad908a1eb258fc85d163b21144114b1b83560b345338a4a9633030c18780f6962f030c07b4b15920a017402c85570ac21552589c6a5123e0d5c0d582d49623193c34f4b0f8c6e1b323f3c16d0b291cf602b84590fce1cf2586c1e30ba12c2e0f185ce8fa711bc29a47318e621f4a584c46f0a652c1e32085b6960b026c04b831504452c0e32085b8960307cc1e24aff86f20b8257ec53d142d1c6642487189443288403b44758c1611d422c438182de0e041e540a981520b3a57dc347078d2be639e80568e2f1a9448d47158e2e1c5257bc3570d7d215e05582ce8fcf211c3f3437187e21204202436f86e201941b747338d7e212c3998857141d2bb60ee822094db0dac5364ad58cb207842e54ad3861a0bb2567c41b13512b1e0c185530b4d2af636d86df0746291255dc5e70bba26a420d89dc8e3f108c38f4ab995722684285899c9573143c28a89b0956f12242024ab38cb21a82552c099013a2414486850b0b552a762f289ac951f0c2401d80de95132a0c4d185e5129d2a0e2eb85d9128d29f627c843b09fd29860aa816107d1289e2a78a2694ab12ac24f86a08dc719743714899873e1b7a444c319030a03da436c5170b551e7e20c85c8892b12543cf481985820f923f0c6a305121a62396c1d505e11ca641f87e08e3f195c2e442db8372174206ac8a505b61c7c06a888c85b306e417840d5816621b406a88750e520bdc3968895100a204c399885715aa)) (q (ReplayFast.packedGroup 6 0xd2c513852f01f609441984c9b81561d343ab8c8f02e202e406d4c9785a211ee0558c4c832f06ac0cb85011372140c28289a91276326c36886cf0ab215742ad84f909ee030c204841b12da277460a85d9069a0d2c528891911c6229427b8c9708361eac4ee88150bb211ea64dc85d0f42138416844bb85c225b20cbc1ab192a1b4436785590ab6157448d88a709761e743de819704960d2c513832f01f614ba0cbc4bb0f4628cc3d28a6b188e26a43ce87bd142a18cc48c88e3114a325c0cb834d065a089413d86110e9a2794116871c832f323c13d827f032e324a64bc9b91232238c055893b177e144464644bb937218cc48c88e3114a31d461982d1015624ec64b87850f561f745df896d018613e427f8511081226a41fd85e5085e12ec50f8a03193309d413f81fa992f205427385b30ba617942ec89a915c2277264ac91b114e217440b87a105a2139c05589b90b6624ec2e985e30bca17644f589a9192a2772649c7210e3a1dac3a680ff19253256288841b17e2173c27b871f0cb215d40058c6e992709ec1994c918d8e14bc1a280fb065d323e3a48a0315f23164644c3fd09d90a86352899706fa0d1c5f486a512aa320c36786331912156c2ae8559191e0b343ce8acb0f7a1f34197832d078e0f1407d811904f6024414c82a7054227ac45288e3127626e460a869f0e9225b457c8535018611cc24f8a7d09ad323e3528c8b8356255260ac8e3123230543ce8a15177d305663a88e312322efc64587aa977f0b845df8c15016d3236620896c99171dd41978c650659322664186d1190f0df44cb4c8589261632641c997190321743d08c7514ba218c398885b0eea0df41a38c77065e0cb4166819301fe238c38e8768965f23e44788b2f120931fe07f8793046131f60dc8b0297d302ac5f48c7b959a0b3a63cc2390c2131de1a3816f078d31d61a68c73815a0b3a603c8630e62216c3ba837d068e0cbc19683c501fe09bc6034c7182b20fa2637c00d001200d2636c0ff066131ae01d843688f706ac325847a98d3289c30786110a4e11a4235825f046a08e4462800914c20292633c61913d5319613d871a98c712a45b64c61883617ac62fc64d0b9131763b6886298b71a944f94c598a7a14e450f4c5789ce16ca62acc4b1391314e31c8a0e98a3068c0d48a1695032a046024c4f881221aa626cc371275312e35289c6989314e461e4c478bca292a622c5b309ce0b42621c0ab124911ee2d98a0308f6287a41ac63100ae20d2620c0c309f130fe0bb8596987b12ec2c64c3b92aa309c4f54c39854e0f1261bc30f186b030c1774c33869630c60d482cc985f080c100819103a130b631c8add164530ae3988862985323a41c482fb03862afa613c2a7060a0f12612c38905c1308e25784249843128426b4c1f871a0e2c5104c1d8e3a1e441184c1b897e10d260cc09501221652484c909001a0024005878c90e70a9c4394c178c3227b260ac7570e99304e3528956982305dc3928772981f1a944dd4c0d8d4a2722605c76f02ed30261be8c0515172a2c3684c078e96280a602c347117912f625184ad08a505b645289d311c624644f5893b0b2216340b8816d097312f425c8a20980718743f44c018c3a25a25ffc15903112ff61478293033d2fee0f085d097f325b44c188e913e52fde30e89e497eb090c3084bf38952183a5f8c5eb0b912fbe01b803309f52a465c18a9097db0df41c4895c97071b444748b82975f057c0894aef8c3a27a2548c97310ca256a476c6230c3a278a474c3890da12396042858291c3020c03f858291bb025c02448d9832e1eba02dc00f0516091402d800891ab032417748d1858a233612f86109193019c08948c5806e00d42e841b1833606c2460c1ab14a522f618288b983560b3245ac37905fe0f12449c46b07e906c613081b090e70de417f81c305be1ea41e2486b8baa2bba00ac8a3002921264478848908f221c423484590fe2112421c8ab108520fe44b883e906f229c41b4803915e200a3f4c89f0fd11f5644587d48f9321dc3e447c591361f123dfc87b0f7d1e3e441878e8f1b224c3c6485987262a42045c873011500c60108030909f00945d7404980420122022c0210089011e0108046807f023c01f403d811e00f2020c08f008100fe014803e807b00a401e404180520102045c86b01150036006808a8017002c04540098012022a00ac8e1002921264668014908f231400a4845917a0052421c8e9002920fe46a8014906f239400a480391da00523f4c8dd00291f5646480148f9322d400a47c591b200523dfc8b900291e3e46080148f1b234400a40818102005203fc07f002900de01b8014806b00d400a403180620052041c083002900ce019801480af1f2402b40018f92000203bc80300ed1c8e40187228e77200c39d4743906e1d0a392c8370e491c8641b87208e3b210c38e475790861d5a39cc8430e711dee42487e88ef321243c74777908e1e323a8c8450ea11dd642787be8e8f21643a3474f8faa1d3a3b6c7d50f891d8e3ea8762832f20fc3bc81968ea31ddc0cb474f8ef6065a3a3c775032d04ae3b6812a80ef1d4403b47438e9e01da02bc74700ad1d063a080568e4b1d0c02b40018e4a0002391c72300011c8639080008e3b1c740004b1b8bca2c6a503c02d140d2dfe01b8b7e957b00dc55e4bb3863e) (ReplayFast.packedGroup 6 0x3d223dc30f08f521e63d2876101b91da661987250ed603fa0bcc05302f2275c4918959194e0bec182830912e227cc4cd893f193626f20bcc05302f21da4486894d13a621e45d08cab0da2328c42e4cab869e053465a832e90f3274c4a6890d10f22e844858895069e32f465586ce997b0d3c13d832d196b328c3e0487993a62534486890b112a234c43c8ba185f60c1418489651742263a43cc34f10f22aa4655c85d10b61e84426877518ea30cc59e832f0a8632d43b28af890f30d3c3a187490ed621e459e85430a8a2be464acc3304a2297e52f879c90f3214442587a10f7a32d41974769869e14ec59e885110961e843de8a65065e0cb436786d104f615642ae855b195e1da42808503195623cc45b8949128e1d0c3b584f7196a106c17b894f0d7618e42fa89528ed314ec59e884b14ca1b442ad855d0d9e0d3c3de832d04f60cbc429880f10a21e843fc884d003e1da447988b70e86280c3b580ff015a0b4c0c987188ed31b442ad855d0ab21b3c13d87a10ed20bec1828309192a23bc4598878992b2cbc64a88bb11ee32ee3a1876b01fe32e60d58cb7815a0b4a64acc951942240c43c4ca18a26310264ac8c31936232a3b4c6d10aba1564367827b0f420b341678cb5034602ac3b48c951942144c53f84f9018622ec38e4caf8ab615742ac8955191b14ec59e88510f4232bc28089b90a0a238c48c893b14061d2c65a82fb191932d663a80fe995f14ec59e88510f421fe41a7801f11c6246443cca030e9603fc05682d30e6b068c38c417980a60e341c4837d0e6a21e4486894d12ca263c0bc830917432e844994179931e0c444a6834f02f2140435d862313a217d458d89a082f3263c4a6834f195e24cc05582cf0f4e215459e85430a8a0d3c16787a50ec2263c188890b112a188c31789d1143e1dc40bc8a8f13422ae4658c5f50d7532be4868ba1993626c243cc37d07160e241c6834f0a762cf4428884b10a61e84532880f174223d44a0894519621ed42828cae8f6b22dc43c88f3190a1d2450187b5061602ac1698cb3834e1c62658c37d128a0e244a088f5059e02ac657c92519362522656c623127132ae42887a1069e32a60d584e105a52e86653830905ee14ec59e88510f42205c1a78ca90356311c169892d18ae24bc2e98ba0995321443d088170356311c1698851102e32ac4ce851b195132ae42888170a2632a635d85d318ad329e29d8ca5967a2144651c7a1118132864658903191d325647788b3191d1cd64aa89d307120a8417b83090e690a8629d8b3d10a21e841be838906ee0d3c16780ab12da24ec1508996991f2814642c55b1909316e1fd843298ab17ac5704a0b992a0bc213fc46314da1b1a029c05314150466182834706fa1e7456587bd14ca1f34197832d0d9e1b441e3814d04f6127408c871a80a73154029895713ea316c49e830904fe26641be8c9684ff06ac055830913e209fc16787a50ec21e7453287bd0f461e24282891d11ce323c197832d0da21b3c0a6827b137615642ad8a030e96327c54780db135602cc28784f8993f05340b880fe991f0c2448f88ab064a0ddc1c4896f06220bb417781b90166036c0b483e707d60a64133828503f60dcc2ec813f0262277c299852f03c6058c2548c6e972b1e8c5198c4684ff06ac1a5834d068a02ac18485051152247447382d10f461e743d2878914ca29ac4078b950da21b3c4dd855d0ab618cc647864b0c7e09d413f89df13da07e42f4803b15c226aa5cac8a9123a239c1bb838d07120e2c4b78c8f0622156c2498b9507cd32760ce824498b7255c62d89f105f625bc1828999123e326c4dd4c5b92ae27c462d899906fa3014649c79d1596299436889bb0ab2144c27c8a7f018625ba62dc9570356316c64982cc98b727c456589bb063a247c2898c5b193625bc53fc7ab10b60b8436880b314fd326e18e85130b8a1aea649c95713e20d3418e891f1152247447389bb0a261aec2e98c5b0b8a25bc64988130f3a3112649ca150f7a299416f86d10d9e2ef40dd855b192517165bd80c309f213ec17782f10ae217141cd800b03d1316e1bb8389186a25ba029cc5500a6316a64bc34717d131a64cd837912e12bce07f832e80a71a940298954832f030c3f7405380a60bdc35282fb060a0c244cb873512da24ec0d581970da2217448d88a71372030c61b8af307360e7431982f118d2325662681e309fe15c46374af3963a205c0618af3188e26a2579c5110fde13ec4ee84090bb216da3f7c51115e5065e48d88a70ab2065c4dc839b073a030c27f84f9148a14444d487ef10ba1b3c1788c4d18d327740f48641001606744f284690c2d31360f1842318dd1fbe40b8c468e6b24ec4b6847b86ee065a150cc371371065e61a89b880a71a941508955032e0ddc1c68389071625b402989b90a0a3132029c96d1236229c0d58c95193a1b343198053156218f432289dd13d62794307846314da1b1c2a78a2718d20afc058830f07c9014e0d58c95193a1b3464b87a30f3a1e94519878914d61d8440787bd1232238c501874b0e9a25b445289b908f6014c028834b01fe1c74340c2270661014e3a487ef0e6a280c62c8c8f1936311c2c68053007e13042f186810405325e4b68c97137132764b6891911c6246c45388a50ab2156c4dc8c970f3a1e943de8a6b0ec230dc49d8c9b0496))) (q (q (ReplayFast.packedGroup 6 0xec28283090d9a18f4661849515771e843ef8abb184f0fe463544958bce202c591849518b1306e2878a0c95770c240548c33143d282e1be8347184d1dc61be86d088f7156423d458b869632d223dcca113750a8660d852a82ef0c4437e896e82db014c0b686bd0e1a0ef44aa817706120bec4b689d30a762cf44258a650f7a0d3c23d86d10d9e0cbc1968aa90ab2157413d8c8c83eb098c308417793a60d3c150853b167a212c3de8a65065e0cb436786d104f632ba0b6c9d302da014c4aa89f102ee0bdc17d8305061225b44cb870103ea24ec4cb89eb13ba18e442e8b1d141507d64e3893b132e26e448d8cc7199d05de4e3816d10ba014c4aa89f10f5a05dc2ac89b9191e24ec0fa850303ee26a44b68c6507122aec16f41f580a605b44aa89f110ba320c3808177191e24ec4dc85591902246447188a5163a06fc4b6858b08f607d43b88ccf81860c3c48d88a7186a13fc5bd82f1073631320dfc55b0aba1eb41c482df037606fc502417792aa320c38089eb10ba2c740bb89dd185218e44b68c8f1276282e4dc8771861e27ac4aa89dd0bba030c16c85b882ef2554641870113d621743d68c8f127605dc28189b918ca26a20bbc93b12aa3204641885d0f4231d461989191236229c4528861101e1eb466789a9164612fc62c85950ee205dc0a0838d028a0b844b6830f137230d4061839b1415333e49d885d0f5a31944dc4c8f90ba1e840558b5898cb1fbc0cb8c6498db18644f24c65816630944b64c1b82be14ca60ac1770e861dca23bc59508ee164256dc1e50ba12b3e0ef82ec9577070c4ee483d8d0a095c1544681805e00a460d88c682db05b44e94589865e0cb40a68c6482db271c029816d0b12255434083090da20df41c5838d0d9a14f44f888a511c624644cb870113d62c3c31e89e514061d2c62c834b18661e743de8c6d0edf18cc1a84761869a20f2340c6d111d2334c4b6458992aa1624340472b88fa287a2c4c9190612156c2ae85590a6e27c445288e30a5e03ec2c486cf192e265c38089eb0c7e280c62c834b0e5630ca2c4c8e3114a14e429e83090b12156c6618c59069630cc3ce87bd15b51cd63bc82308d03162c48c855b0aba27c445288e312da0e2417d8a0f182a0d1c1a5899718b21c04501863f13d5162e2c585590a6e24ec4dc80c30a5e13e407d8bb10a2223746688681132e0d1c19787bd0f960c141e3468181860c3c07783d7186905b6029832502da2fe44aa87350612156c2ae850501562aec4f888a511c625b41c48681141d1cd648c855b0aba15644f888a511c625b44dc838905f6283c60a8347069a0d2c4cb870113d618e431f89dd0e9212e43b78177053614042818acf09ed0a6e2cb880b0f5a2efa0b6c05305361d844aa83090da20df41c5838d0d9a14140558abb13e2229447189970e0227ac31e8cc30e9605b41a58c330f3a1c643de82270662014407f416d91c6229418485050156034c0b6873510151d863b0895481530d3405447618612156c2ae850501562aec3b086cf13e222944718681992e265c38089eb0c7e1a043d082d103462812340c559061214140558abb114a229c48d88e30f8215742ad8a030d0218cc31b89e5191e0d3464fc3510659323e4f288e3061214140558abb14061d2c40587c1114a12e42cb8c9f06a20cca55dc0950122023c2cb80df0eba202a3b0c37d01560c242ad89f1114a238c4cb8cc30e0227ac3b087358f421cd416847618ab615741c588e30e9a1d5c055850506120b5c55d817118ea1e9405c876101b52aee2ac855b114a229c48d88e319861f0455d868184960d2c513852f0e3203ec3404abb914a189450f471b95960b440d18c8e8537255414d8cd30da10d4611286108537156402981f719a61b3c0fac91903e907de2808ccf137107d62ac829b0f421f7c4f8893b1372030c27c84ff0a2210244d48351069a02b463a82d3060a07dc0fa8997086a1c0425f89ea86a30a6c3d08c05053626e449d8559018613e428889a909fe102447188a513e21f7c2ad855d06a2265c40487010eea27ac31f8abb097e280c217874b07f203fc50f834b065d0a6e31985590f820a6c1a6832d065e27c449d89b9044a03ec061852f0a6a13fc2a683f3094e1844237429b9276202c3e787c10ab615741a88347060a0f14197829b11c61c6a1a8c9b90ab615742ac80c309f214444f888e3132e26a438089eb0c7e12fc3a4835088f7265c23d893a99a724ec4dc8cd186ee30d41878c86987f12e461f4ccf89f2030c49d43518ede30fa128c35104a20cb2661c38d0716280a642c47f09ad11e61a48175078d05e6642874919861dbc23c8c3e80a705e44e581791296333c0bc805305f60c2466989bf12c6271c4988cd1199b14ec6664cd3999e0c2417d82f702f20ddc4b18931186a26ba668c559194226ba667c179129605e44df8ca700a5302e60c8c850b221d240908c0a999b2cf443386d0999717642d94cc982961da224ac1a91866095c24a8202998f30d42ba857107362dba662c00b106d30f62898a7e8a7f14fc61e4cc3943e30445014cc1857e1a8a65fc64113b932f63668ab10c6627742f5869b0b96184414282bf03c6091265ac1a905a532ae3b88a0302ee12de25b85949823156c64284930a7e30442ca4adb87160e342ad858b0e86280c56d876b143e09446364ba18186) (ReplayFast.packedGroup 6 0x24f42e2896e83eb1c2419286d111d21b34587837712de18cc31c89e70622277c17681e511a20fac1f2818303ea0dca38dc309164d10ce35289ec84ff255413f8734818b03143b9427f93fe1c6c4f589f100a610cc636891b114e15644e3854904fd2e06014802d035607fa5acc09501261a1231fc63f0d9d18160c2830f07cd10ce4dc89a90356179c1fd843310ba205c52544339352179c46e8053064a1b345fc86330c722c644ee893b0c0a0c2401d80ab0a0e102416884330fc61e9258acb590132027458a85ac963306142868b1893ff1cd438d8053064a27fc2ac89f11372142456389c684ff09fc2954ac7958e1524598852f02fe044c0518ac496b3026404e85aa93ff1c6c4f589f100a627fc49d81850a2e26e44e38b318a9215842d34abb80ae1fca552c34d196d27fe18489ff191e1b324ffc3090c6618e44ee80ab0bc606ac16887a30f1226e420d85d1037219f40fd48ab8a1a3102302c6050b911e1e1be877318561b4238dc0530e361cd6643878715961f3439a47b5860a265a3c3cc05132d03163e787cd0f961e843ba8a6518660b3419780c506591dce1a38c388e7306541184735932e0d1c61d471b8e0627c229fc80b024614fc57c46f984ae0ab22c5c1bd0b7105b61f884810801014e029803f12b205b44f9858b060a266c383867f8c4627ba2c5c959194e275a0b6c03f13ea1a940b642a38e721d020b6c03f13e504a60b981290b2100fe029816d007e25341518707131e242c4698119180913863d082ce854700fc4e8803f02da014c15184958c4627520bbc7450f2a0d3c0bb429d8f3a1e9c53288550d9a2cf431e85430a8a0a72151c94d1216234c19286fd0df2263c4e8837d068e0c145c087cf0f9a1f2c3d0877514ca30cc166832f065a1b44062caa90d9e068c0a6827b140618dc39a403f82da014c06286bd069e00fc47988b70a762cf4428884b10a61e843de8a65101e0a8c197832d0da22aa4367814d04f61564501874b129603ec29785350906155c08b80fe85470e341c4838b06fa25044a2870712a60a8c2ac89491942249405585050f6a0b3a151c6cd164618cc31c8947129e12544a44227909a1eaa01fc0c502da014c01f834f0e3633342ac855d0ab614ec59e8851109621343d68a650d9e138415188ef1206089c28982fb14fd1386015802d1166232c1728ca111750a8e42587bd065a09ec19788510f4232ea14dc9ff167900fe1a7837706fa00fc5f6853b167a21443d081d112560c5c61a898a83a30c2442b403f87121c1c01f85590e3614ec11381d1116622ec65088ca844f23bc47b8ca1120507461c4855903520d3c59e88510f422a943158b3d069e0e34056855b07161d0c3b988510f420d2c429880f06fa138461f41a992d624e465089b680ab27fc167403f8e3600fc028c62311bd00fe2078853101e0a6c4258a650d9a1ef442887a10f0e0df41c58389071a0d3c455805100aa06a42c5853b1816140c55d8cc30e4e1d3460a874b0fe61ce43bf859301fe00fc26083310c720a8c33f822703a207f255dc63d0c9225ac49c89a7136e065c4ed48ab881e214c407829b109629941a788510f4214ec65c88aa954b06ac16948ab869e1e841a5837d07160e346548c11182a164214dc53b05351c6e1a78309081e11ee42884198f42215a207c53b167905de5298cc902ed0fe6324840b154a2ac21a5c01b003a0b4a14ec62b183d0a6e04a80910b2506fe59e8b310b1905de19881a3046105161838c96818b05b4609816d00a61a94473891d018a26641be8347060a325c49e8c090aba156c4dd8c9308f6144c63a896f180e283c53f87750b1103164e4870713da22a448e88e7018a21743d087df163a05142ac89bb02ee26ac25f85e7053624f423d896f05f606fa14dc503061202ac0548c6b05a20fe462841778e0e27b428784f70812106c43589de828b2184407885f1692216c3ba885d0f5a0ef4454891d11ce05dc49e831d06960a6c46e89ab0a0612fc2f38b2318921a142ca853d053a0a8c0b48a1f19560e340a289bb0a2603dc0618b5912dd0a6e18e87ad0a360a6c20789df185225bc5ab840913f226ea207c9bb032e1fbc613896e869724f4454891d11ce18cc31e863f0c6e18e44f389df081e106446e89ab0a0612fc5918c490b2a14f40b48c1502860cbc19989bb0696089428987450c2e03dc3ca846b017a08c40c78842883312544dd440f927a0a6e1bb8389083225ba0bbc85d0f422aea062c70713da0ef4454891d11ce03142ac855d0ab626ec0bb893d08f6144c4b784f707120bec5078c930c7e18e46198c751406277c25c8c59182a106c14d8503135505de4dd855b0aba1c1c4f6891d11ce14140bb86cf0c6618fc31c872713be1f6424a89ab097e179c20787dd15962aea207c03b081d12562f78ae082ef141405583091376156c2ae85590e0e27b4454891d11ce0e2c3658cc302ee26ac25f85e70e3505de28784f70356102420d82d113be1e8c412886a818b1c1c4f688a9123a239c36888e90d9a0ddc4b781770c6618e44ef80c51356125449e8419986a26ea062c91f115617bc2e485cb082a10640f181e5108631bc06282ee984f02cc5acc2fb05c1103e2078434957702ac1848b588e372aec2f384bf0a0a02ac184880b10761a141518c590b2e05c438d8a1f0fba309a24ac5e7097e)) (q (ReplayFast.packedGroup 6 0x323e285888e99071c2464188af0712001c0028003191e0c6c3df8177000e0014001831b0f7e320c35888c10f3a285417082df016606e40e18849113613e438f85cb0ada19640454c8f869e2b1e35d8ac7000e00140018ad88c0b008c01086049907008c01082f705fa21dc4538c778a321812031cc65115e220c43f8003000e001444b878d069e1af4207838900be018c4258a650f7a23a4197855901f6155c2974c65800e00140018c8318ca0e841d1808b0aee1e32632c003000a001c6328c770db91ece3d982e2991b001c0028003190f1a9441b4c8398ca001400180070db631de379883698cb001c002800318ca31dc41b4c81821e14d4306834298ef0e8c37986df0afa223a632cc650cce227c0038003000a19745fc4c6b86c60cea632c08b0cca227c00380050006196c5fc437b86f631da62dc38d17752af63768abc98a31bac36d4c3f8a2213e2619c1d907360bca140c87110d2005c3658281024630cc2c844e3848218420d2c87110d2005c2a1854509c616cc31781a5142d30ee1688c398b6213b2619c1471441309e0108025184d30be26a845498532e844244b5f8046008407c80f502d202cc5af4c278582088a59dc65d0cb6022a3d7c5c90b9e19640f3420183860b7c3d787890e52209410084370b720a6425a8b3a9827017c011802101f203d4060818a972b06ac5ca82d0982301840108025043e088c14282c69743008c0108ba098171584297859d1589301e3118842916b0a9c45a4bf98c3200525a5c5ef08492c661cc8b0f8de61b7a56cc62300292b1e0038005000617dc2fa87bf1636222a54fc023004205ec05f80ee94df05741d9472f82b2062a21ac72f086929762fa845491a31354229487987de10aa43ac4d50b591e1e19e826306851dfe1a48872845f09dc0ca822e8ea705640c34739921a002c004883e8e6b14bc29a813f090601aa37ccaeb0d9e06e45a5459d82b603321c5c1dd062a087a1b7c357060e2f3a024c59d00a601243bf834f0ea5080e005800d006501260628053064a167435e838b06de1c2c1c48377162a25b4024859d018a080c0294049809224ea302c18501f10e2e2ce834f018a014c1c5875306fa0e241bb8604871716741be838906ee0314029860504070d3c1be838b071219e419281d1114a238c48c896d132e1e743d382030e16299442a84d5167a2fdc29b85430a8a18bc2d18c1f0ab232f2302c9970e161812314c64d0b95080e184834f0f461e743d387890f7a215459e847d114a24644d4803b035618742f2862f03fe080c37c87970f321ddc50f811f0e720cc2302c96d0c0a24ea2cec37d07120314029859d0d4a25bc4cc8629068a10cc38283110d7617d446e89ab16360c2449e8b19137518a63528705071225bc1be899906220ddc31483e702d210cc055830906221aec2fa89ab0356141c5478ad905a1167606280530e6a16741a287530eff24ec3b4c50d13711d4e1848b1b137214244d4473f812a023c21b89008b3b27c41be83770dfe229c48d89970d8e16741f482bf0aa51cd61be80c500a6229c48d89f1132e1bfc39a834514da154426985a30b5a15641ee81850d3e24ec3198a9f03a11cd639a8549138d01260c2830f07d6099c1b9813f027616b407c84d500911cd637f86c68c570afc1f4462992de266449e870b0c090d2e15f869e853b158456340c5818a05dc14e424f8326093c118429d8c46254a0bbc0c500a605dc3c341a394de212a0bbc62302ee237c4508915053a0d2c28c89390612068a1a5c9151142237c2ac81a3060a0c244ca89390e6a13dc4db41a3869e0d2c428884b0f421ef45328a53065a0cbc3678aa90346053413d8a0486970d3c59e85430a8a325450f88c10f3a1ef4532832d065e1b3c554814d04f6280a162c7c110ba234214ec2c50a1626da0bbc34f053a140428c850b0a2a26dc39f81770da2217442d87a1109a1dd459e862b065a0cbc314861b0ea60d3c1a5811f0e8a1e5452981a30ed105de0bb8753861224ba0bbc34f0e7e19ec0bb88510f420744497473f812223bc58789008cf7006c00c80d514ba21e443a4177919605da14ec6230e7d05de1a78b3d0c56186c33d862907161d4c14e863d02ee3174366467b87160e241c68761023e1e8c3ce87890f7a299419886cd0c7218f433e867b17f208c43ca87910efe01da5fcc1a3032a07ea39fc917058a1b4442e8ca3060a0c2417d8995127225ac38489c5193626da162c91511420ddc1c4838b06fa25ac4ca83110e121aec2e982ed03721cfc1848939030a0fac1f3828504ce0b1239fc1ab11821e8c3d3878910aa07ec59e82570df215142a1873e961f02ac0e88ad9151d12ee3d684ba93ff186c4f248d1865a18243674787818a188c4f54769846201cc3b4477f8efe00a461747538a8a150c60f427f8eda2152062c27f018a304a0fac30710ad031613f805303ea1d4c35288e7123a27b44cc837d068e0c1406247538ab21a944f684330356178c4dd84f708121cd449e830901560b443d18729104a21ac4ef841b135600ec2838c5a8e6b1c240c2831d0b4e16ac35d8487087a128426c45c588720fbc20044e78ea6157a0fac27f03ea1a944f68999060a1e1a0fac27f00a61a940fa84338a1626ea0fac4330bc61c240fa885d102e1e840d5891f0b66139c4dd89c905a20bdc18482fb0d76) (ReplayFast.packedGroup 6 0x2be237cc51708990bae00380050006320c1758897000a000c00386f90dfb1c1456c46f98046221c1758897191e0d5c56342eb800a000c0038c83000a000c00388870046212402f8c650f91018637486de804b001c00280030dfa301a011c0611096299445386f905d6008c65782f7002e008c1cf802480bf017c00b46f9800a000c00382f700c2214445380171096299458e87c906120c1c43d8847153e0a0461387c5002a1be4457406185ee005c00380050006229c550882110b60184457889f0f920c24183887b108e2a7c14087c5002a1be631c86f8913f229c17b8017000e0014001884900bf144c5d04025802e0e4c441889f00a5008e17b801700be008c0108887060a21ec670802485d70bdc66e406185ee229c66c8887060a0c1c43d8877161e005c02f802300420ec401282eb01de32ac07a402580c200840128219043e17dc6684cdd802e33741774cd985ee229c00b839f05de3374613c017073e001400180070f920c24587887a95430bdc453801700be008c0108025184e2a844438305060e21ec43b8cd9043e338617580ef01ea055c655c51903152a8661380050006001c453801700be0e4c1cd839d1106044c04586a510862cf430e85370a761fa444b8aa10f19309e0028003000e229c61387bf060a0c240d5884710ee320c40a8cab188e222a613c017114e0bdc17682ef000e00140018cd903b2335c0028003000e0bdc00b8c27110e0c1c43b86a5017e210c045861d0fd21e3466fc4690ca2183a587c88f002e0bdc17681d905de001400180070186032c3e4808b060e15ec587884699bb030c4474cdb8a762bda66cc007000600142fb8cd7802a188c6414a9f802e0084012838b8be20e2a44fc017153e017c003800500060ddc1cf8393073622bc089808b0d9e21243c680c315260bc444f81dd0c821f1266ac52b0962183a669c6650aee1b920a4c14702921b42668c287058d333e37286870dbd324e18780c315d13236061850d158930c61d486e498270a440f44c0b82ea02ac06d4b01909a1f3243fc1e905e91f2e13e827107891cbe25f868485bb0d4c618425386a60b34031c2530789005e4478c0b10ee001c00280031602018c60588770f96005c060805f00460084078872f09f1005e0038005000620dc031888710fe0b7445783830f96017c0c58c0b10ee0be40118021000e001400185130d4a03c442180b3002e0b8216ec2dd0006001c00285730f192d7e120834285470a8c01e42dd991a018c3e5805f0316302c43b8061000e0014001884306ea324c16e8b018a2620da16ec0630f96302c43b80230042001c0028003182603c4059883700c6221c1ab87cb112e302c43b887f000e0014001831f0f7e14ec57b82f910a221543d087ad0e620b3458082dc8f97018402f8063191a0dd43e588af0006001c00288490ad6302c43b8ccf16be324e031888710fe0184003800500060ddc1bc878f0676324c3724ccf8a1a008c010817d018203c25afc87f00c6221c17c8003000a001c646884306ae302c43b88490a1a2d7c3e588af0ad6333c05980e3160a14dc2d386f1106d333e2868007000a000c562878c8f97018c4438003000a001c646884306ae302c43b88490a1a21fc17c887110d2008c0108383002e0b8405980f102d20f1c3e58a650d9e2aa40a88bbe802f0d5c4388869002e1eac3d6884d15961f3c42e8af7059a32c41e386d10d9e2aa412d847d024a09d40a48a20999b143427c4cc98482185a663c4af09ed32f614a83ba997709041d5834291731e8445c4cb986ae0e0c17c885d10c632de3d087ad0e620b3416f81f319630d5c1e24c7386aa31ca57dc2f906f22bea649c28f011619941234c2f804e00842fc8c2e9817000c0028007106e21fc031888705f2001c00280031816225c352884318cb0d5c055853b187b0b3c3d0885115ed302e44780d3000e0014001850b187a14dc605878c987b018c4438003000a001c352884306ae21fc17c80ab059e1e945358007000a000c5ad87d50c46228c5cac5f519252d6e2838b5a80c7001c0028003114e018c641417981562e52031c8a700c6223c0038003000a05e43ea8cab0f92141444b8c3d19262b6261ec007000a000c302c5f515b105e628085030a0e225c302887680c700140018007114e3194457887f077a21c4434801700c6204c40d881d102a299440787a719621efc17d81ab05a20b3405680ab06b221dc65788970a762ef40bc8849071e30f2658c007000a000c18d8cb080c700140018007114e018c43b831d1956222c65a887b19630a0456c4caf8a321812655c31d000e0014001851b15b206963838cb080c721fc0028003000e018c4538c65115e069444d8caf0f7e32d43ea85ef0c46187445187e90c9a32ac3084cb58356311a657c007000a000c18d85f1184e2b620d2c6231146069443d831b050317dc61341a58c46228c05582fd004e00840038005000606ac0e185d914a2292c168862f0c5a10243ea87a30f3a1e943d085f5104a285440784510b720b7c0d28ab90c920a02655c2410c9a32a60f385ca9947079c2e846458c8a1d220a8c39105c205443684c9586760a2c1234c93804e008426a850908a92066380881880c7001c0028003106e000c002800700c6320e35288428c0b0c7430240639106319443f8063000e001400188371906)))) (q (q (q (ReplayFast.packedGroup 6 0x26c04c83eb07da0ddc1a2871796661b3a04ec639122e18cc04e809b0d3e1aa434e470d819e2b9a03dc90f0e2e01ea25bca5d10f2114a046c55b096d016648d805905ae0232341c1b7033d023658a890d0d4a247c597807d860e319203dc91f0c46245c2f48b5280f30e0c2ec81c300bb2f0c2dc40598e2e23e402c88f505fe0e0c58a83bd0d92027404d807b00f201f448f86230c3a245c489808d0d3a1a7c38686b500ba17a42fa890f03861a0c42e8865121224142ac852b012e13da341c7ad154d0236319864d0d9e243c42e85d90386208a02cc09d0136016448b808d0c66246c2fb869c8973088c11081990369025e1f98426811b246c47c83830d9e016448b85f711f20e0c42e87ad0f42026c04b82f9114e06e410e822103420c7c59388f080b3246c482808d11e20c7c2898058811b241447c8383162a2434458808d00f601e4437807d0a0a05d418086830ab2156c2ae890910ee1f3c40583c70796095414f8a0318b2165c1aa84b890ef23e41808b15121a1414069805d00f21f7c43b84bf0bc20fec217840909fe0334051852e90ef1e843ae8b15121a14140f888768d070c0458a890d02ea14141c1886510c2218c40787310d05320e352891e98df316439b4c4d801e044a617c5450d7d30a665c886480b3026404b805901f203dc04f80ae854b0a7c1524c27861a2e225a8c85d0d992c56482891b0e2e247c5a88b14982711ac2954c1184ae0f12107c2f5041e0bba605c11106812aee55d84c0980f2c041e34bef822214ca5e1cb1f0d9d2c4604e809b0c3a2c4258ac50b16292e9e04d80970372070c47a831b0bee08825cac0f901ee027c0684b8f88a621e422a4b399672247a59dc95b130e2d944bf4ae785e2304c177463f8756199c372427384e618fa56bc5ed153f076c2e54a8f92d2186c4b54a6d91f2002c004800d1089296e3808a2785821a8a0a4c6cf1552052413a8a0291c3135438585ac918b105401b42db8712283c16d82de915f23c4005800d00121f22453c2f905bd1cd60b9853d0b210a961528a208007000c39a42038006080a451c0031899226e0018c6e8103000c04048978006238203fc00300fd00ce00180328107000c0414035800600d2447c00317dd00de00180369117000c46245538006154a443c00314d921ee0018a2680d7000c0354877916221bc020c0ab02ea008406f87190e6e010237ec13f02660cfa302c13102250a6e130824481bb04d41f4405f82720622012c1c1193216e2011c1690b5100860d382d0802f0c3417940078a2a0692002c5f70d75000e0118017111e229c17b8501000e0014001805f0f920a6c06e8309060e1f5444b887b171e211a00bc007000a000c41b80230a02005c00380050006037444b802110f60c5414d87d5185e17ec00a8c11004a1aea06ec017000e0014001850510ee212418b805e8043008c2808007000a000c01086a51086037435d829b0c0a1f5214dc501002e001c00280030a0e30a443b40dd800e001400186fc8043008c00b8007000a000c18b83110f92221c28380ab0faa212401080dd0f890a0614d8a528047005c003800500060a040118ad710ed220e33184e290d3197c36e478d8dd21b72045c15b019d009e2f68ae680470a0400b8007000a000c0118c0b108d008e011808b113602ac3c683bd0502034c0f883230356001c002800305a221243d18021146632d444540218bde009c010841b0a1e11423c6c87b000e001400180170f1a0a02045c281002e001c002800301161e3618a883685ab15d427c4119884e13fa045c08b111d03760d585d9004e0084003800500061a94359884306ae0b543d18a331496188c3ea88a309aa2972045c281002e008c613878d10d222bc04588970ac232340038003000a1f243df83230a1613e427b80ab01661024438875b10420374435803b11462e543ea408b90d222bc00b8007000a000c3df8c27110e0a0401180270042022c31c88a3114e0c5c3e48175015621c43ad8809153e2a3c3ea850f09f22f0c52e408b82321e3452d85710116309c003800500060a04011801711062b5e18b883694b7046400b8007000a000c3df82810046296c04582e709fe105c44588a7062e05e43e44a5b802e001461385b50046296c04481e905ea030c4414a5b8b6a309c0118883002e001c0618c4109fe14442134883800a000c00380170f7e176444387c9015621c43ad8821153e2b5c2dc48718356296a434c78d0232005c0038005000616d41d48573180e1b7c3728b3b002a001c0028003114e188c373884282331e34003800500061efc44180230bb2309c4438c05114e001c0018005068e2c6c3ea850f05021e8c412887110d22e9c08c88ae974f005c2b984f709f210241738ba70b6d1e36003800500061e32613c281002e001c002800318170c4441b4c07802e001404280cb10fd2e2e06582f48503301c003800500060a0456c42eb971607a2140c28105d6229c0d2850f111d301e00380050006321c4214ba1822614ba5c5c29317150a0644588a705d6000c002800705021efc01180050006001c0bc884900be21da587cad910850a06003800500060a0466b4ac78c821b3a045c017074e0e940454aa1899a1a6254fc017000e001400180b30186302c3e444c382ea036a175c0070006001417588368927124c261489f98e6) (ReplayFast.packedGroup 6 0xcea67bc8670ee133d6320807899e70c441764cf188d61092663c0590bea135428a81a50b460c7418d804518cf297422983ef156d2ea62fa851508952d4e241846e95ff28341cf4a5785f22bfa4a0c1ab1285183617c8305128111c60b083b2885f14d4295813302250e7e35284f709f218d4354847119b2339c1cf84a7012e0fcc22a860d0dca058444d8c6704060a34143842f017a010c447819f036e01a4678846e885f016427b83f3094e13e431a86ad0d521a9421780450b3a003c10d852f036a120c36bc0650aad183602c86a509ee13e431a847119b21aa4673839f012e11541f984a70d5a1bcc05980310dae331c04280c102b619c4022852f08c6183429b8557068601941638ced16a62cf44288ba914ad33b6311898097531eb43d0835705f22ea447f4cc78406199c147846f00ce01a424183750a5e0cec647c0a3022518d602c86df19061b6a238c031193213dc20486a50de61ab4663885108e2323c257863488e33264663885109f202cc27b84a707e611c4236806700d20dd467886d70c1a199c19d8203018233b2180c30106f211e2678c6e50c2205841468202998f188c57b89948c6b13e401888ed198e080c06080b30c6933be4d18b478bc20fec2818b4699db1e8464c8b53131a0d5c58282f906f20b3c0558928840701640048202998f199c372828d0c2d18d658e803119321bcc6638ceb0baa16dc31a86330dca183c1bb8c6713262c144b44ceb939a264403e8934998f27444ca807d1271326629d89be885f0164101888f085e033231fc0bd015e03e2217cc67159d0e7e27c80310a6a14ac0ad80a30266044c02c88ed191e2d9c31f84af001a223a018c6a513be22a4473891d198e27541cf86ef0d5627b42ea8c99139200c44d5850307f612fc4dd84f70812025c217852b0fba14dc40a87f7149613b43138625195f069c50c40318d4a331c1cf86ef19321aa435586f313da27246738cd90896115465784a707e610ac27c8cef0a5e056c0518cab006233b4033806902260dd46754ced82b632ac237866719d933be35584f90d4a1bcc4cc89d50906155c2378ced0dae199c30686fd1956261406580c1068e244c49e82f906f22fa2676c6e50c2205841468caa995f14d42958be7026633b4257860f195d33b64dd84f90826056c0518cab022600c4675c3ab19d308f419d4ce799ba14d42958133090e155a66ec49f08fe136a66cc3710a6a14ac09984890aad32663528cdd181d31960ec82ec898702ac18384c2831b062c0c68135008603d233ec13b06e90e7e3528cc713be19f41cf86dd0cba31944dd439f8d4a0e7c6738cd913320e8464c4cd999ce0d1c4c283ab193332ac32d8cd90db50e7e35289d5073e244c64c86db0c660a5432d8cab074605844cc82f9137613e427f85130a1e102449e89ab0156175c1678a4f0b6d33662bd89ba993333744dd47e5851a18421cfc3770d4a0ec41cf83af075232ac4cc8985193226ea3b9cc05159a1dca33ec6a519b2277c66389d513da19f44b787e5181d338e1d78ce08fcb339463386dd0cce319233ec6a50baa26ec67187e512ae070c17d81ab059a1e8c3c4882503f619f42dc4ce399ca1a946718c651956339e1d183ad13320d1c4c24ce38cce338c36e898507420d1c4cc47e58d4a26ec6728ce70cce338c36e898507421f944cc4ce78d4a319465583a3075a26643f2898499cb15ec33286da98cb1a9436f8c650afa32aa671c3ab19c3199c36e47e585f20de40a2893d0a262ecc4d5850307f612fc3f2840909ee33762b989c88fcb175421787db0fca29343988a9b0b6d3366352891e99af0a543384cd1882e13da663c6a50ad626ea657c61913cd32ae02c800b001a00244214c9d88a2114c24284048ad71bc42b58766993315ec3528c9d1882326264ec6a50a2632660a2893c991f183c4764c8d8a2624d2643c287044115ae02c850b0ad613e436d84f7190705845224c6780b20ec41d7889b00160034004888f04061acc1784c658af61b7c37286ab198d312631189b69867010c1114c178086088260ac2930ffd2fce06584f896a72d4c27c80cb018225944ae8ba780fa249a5a9c9611362262c17780bf167301f4497466f8cde26ea3ffc0590ffd19be30e8623136a193c4db417783e205da0bcc30902f1031636480c48cdb19b4044866e809307c402441778d9205da01fc6c9007d07de28281f6965f024460a42dd860a0b7258ac50318912c462588bf295af196456b4ad18cbe1742560c30d18650a6e1458c9c812f129c04b419b83360a6a2cec0a30b392a5622884a108a9295e3118994924701640058009001a211a48fcc1713cd1e7e3cf89168117028c045491b98ce279248bc05900120034005888a922725bc352896c9137016456847ff8016226a3b1c7630ffd243e1bb86ce921b0e2416f490586ae23fe17c82cc91f300ec54a8b2691eb004408948f181560bf416748b58ab62ac2411c383114d1ece3d9882880b3246c02c88231905016648d805912461b9c3778b3891632c0445a487994ae113243bc1d505d921be00780ae9047016449186231622245a04ec5290679026e009842480b3016448d409985c62b040ff407b963e1b4a02cc07b1906027402c88ff162a2434311853b122e1c1c04c82f706220c6c18e88f911ea23c40d58ba70bb22c9c52785b88133)) (q (ReplayFast.packedGroup 6 0x1bfc2c184bb016600ac06a84fb088a101c239891913e627944b6899713ba2b1c5aa885d0c42072438a87a1113d37064b682f9132d12ee4f984bb0a632174368436d9bba368434f86a91b6104be1b8852d1bba1a0c09785311b9a0ee46e0836d0a5612c46f186a51235378e3808b43079e1b1a6e6c3710a5a284448fc36d0a6514c61b8852d0a6237046ef836d0a56158c6d885f50bf6373448f453186e228441b68531119300340048c0319550db6006800911921012097c12f0d4a02141b88533025e14ac1b68ddf050e0a546ee891b0d3e37862fc86ff11eb014c4c1436d810a0e8436c86c706da04c447a8404825f0dc42998de11b410286050812e93ff27fc4f84de1810a377c2fa8db09bbf100c2038011119137762218485080d376e242869e9bb310e41f7840289df13bc2124dd58c3a27626e1c23d033d368e1d583ad00151a0e6e18da3002610141b8840300d214ac0b2800b113608f46ea85fb0d0537560b2800b07560e5411e889b1baa067c0db85f9137215842998711066a1b1a6ebc3350a6537565b38db08fcb0a543f24dc3802610141b880671b85374e33f89f49ba31c2c34f4dc39b8614b60b2815d0a59370e0078dc29b9f372c6e6c05319d904be09781129b97014c4c24dc98c3627c209ac0f501ee04d40574dc7930226544e8814512713716222843909ed368e6d1808706e2003c009840500ce370e08985328a6315dc2984dc186e214ca6dfc8171b7536f642e8817137636ee2d9861d035625426dbc61d13e136be6db8cbf997e27926d1cda3002636bc6dcc5f5080536be6d180130ba610141b8840300d217ac2fc8dae9b6f1b3c6dac85d102e16ca6d9caef13e936be5b385330a560ce42ac85771b5e1a0a6d8cbf713e136be1bb81b913e6277469b864113c936b6473891d13be255c012896e9b5327bc4ed8b5513c5368e6d48da30026174c2028371080601a424284390bde17ec6d68b670a660ce40db8559033e06e435288ed13ea279c5aa89de93ff27fc4f54dad96ce19b42594dab857609aa6d4c3710a56369e2b889b89b47004c2bb8da29b4b26c4282892e9b4714ac22d84049b4323b448f4d9f93d6188c4f84d9d86ce01aa6cdc10902760d026ccc48907e9365e0358d9588c6183a6c9c16102b60d0a6c8c2910775363e033806906e507fe0d5830503fd346e3858d1a9ad3002c6b44d8d890a12242d64d8b856a0e6c1f54d89858217b41104caf949632bc2764d8790f60da42a7854910b20e4c08783e507d20c3c0c44d858ca2194c101486d89aa21b26c1c65f0dc9360606384fe854705cc0ba82a29aff25ac311896e8b9b106c2e64d7d8c3626026bdc0c3061e0bca3c6c65d0f1935e66ae85d09aef351c4db4d75884200da6b9cbf90fd12e2e1d88b8a96fb108c5be83a5074e245a6b8cc150b9d35be31189f49adb0e4c19e4d6b910e1b1a6b4c009001a200a6b3c20305e1359633186610405358e32b8659040535862be80cb0b8e13fa6afc46b1a6535762108423001200da6adc137030d21260068009001621226acc62313bd355e110821f04ca0b1a6aac61d134917362f985cc9a9f12842124d2d9a9e26d2658c5671a592b7632982b70d39296e56e85928c8b191c322472b8bda296a349c69304d50526297852b0212118c035412586ae1f3c428885d19620f1c57b8257029204943954acd878a2b341664d53862e0c540224bc786ca2f1a6a8c6eb0ecd1d4e2d687530b45353e30d89b696ab19045aa8b029847172c61185ce847f08fc0054d4d8d22169a6a5c36106be01aa6a4c36706ca01aa6a3c6231375304630e89b484bb0e4c176425984ba3042031c25900c5351617f81bb154d2af632886530011016602c8abc800701640014c9b80b2326a451c0591145002e02c800a80130164004400d80b200325bec05916f9154e02c8552910f0164443487b80b221ea022c0590089011e02c8046948b0164522406b80b201aa6a1c05906760cf411d810900d5350602c87ff0012003400580370b992c5e1898b169a7f1d0407e874c9a7b09a40da4cc5862630d2641c059001a33125b7c0590aee15e45b74bcb93de0e0c4ca4abb8b4e16ac24384d8825316340948aba893713dc27f851101990efe02c806b10f6117c295435d80b20bc42e78c830b950956255814f8a6a298c29581278266323a06bc1651795009617d81c30bb206ac2d98813103a293450a80d70f4e16e42de82df05c600940fd82cd05a2126c0a78255077e049c3a4835c9a770a4c0f34d398022003c2028069036934de3698b1f0b7101ee31c807b15d534d61c186d29a671854307828f048934c602c800b001200343c7400586361c1c0024d2f894e0fcc23644678026119c1234d2d80b2118c035854b020614ba695c5f10b9529662f98a589a5319ac3724c8f82b6323a693c1651a3d349608483409a4708ec3084d218ad2334260bc5f9182d347e0ae852e9a3b1c2c5c84d1b830a16aa3bbc22f0eee2be268cc65b0db5345e159869e9a2b01641a585529a27016434d8699057e134c2a988870d8d3446063807e9a1f058405244b7896e016410a80449a1b1a64642c49f1909342e35786a90b4534261888d0782c605941774d0584be0b0a681c1d915a53406359822099ff143c04b4cfd83ca172a57fc50f15fd33ee0b285cb0b9212b444d4cf984d2) (ReplayFast.packedGroup 6 0x2cd23bfc98713c227bc4ac899b0efe25c26eccdd90d4a38aa19ac9a5066a251a6ecce2b0806376422285f51c2a35da24ac49513a114c6298899c9cb7396c4dd487390e62662741c9ed0a76274272ace5513bd2f163788bc499ef33dc54b4e81952e219c5a24b7783862dda73fc6bf069e2bdc4b94e5f869e397a73ec22514ca18443198b849c4337d458f8e209cf71a541f54e7992ea0df44c44e758da239d47094e778ffe080c1794e758c8239aa6e2c5611b8939ce0c18c8f0a5d39c606289809cdf028c01948418fc62102634cc69130d39b64c2853b12f539ae4be837d132139a61c189729ccf39443664e6593162d144bb4cd588d23352731c23505630ac413547db847e1f6a00bc033006a005a698c9231a621dc46b4437384ce0dca725c0871c9615d42974e619bf2159c725852e9bf311a42b1852a8fb7184460a8df90ce90cc629785330aee2db2195c32b0f7a1f6a12bc2570d0909e6198832f04f208c2722c9771cb62cf2083c009020e391272fc35712e52f360988bcc841b08341f14e5d83be0bd206ec13b01b9396e29d89b09cb30f941f48319172d395e4ca837912d52fee48b8bfb1115027e04f80329cab14ec4e64e538c1e0a3c30a4e459c8a01aa728ce4f0c7225ac47489809c9f25f447489669c9b06bc0cf4e4b810a19d47184e498c46391e59e89809c8b199c721c2350c213906086807e95b332ac386c00b15b1033e38681d905da0bd418980ce9c7f1b9429584ab16d938f62fc84029c7725cc1c1895a91c305fc4704e3998ba0cb271bc34f066138d611f86109c63040c0868e3100d538ce58f8b44814314ac05085329c6331e403f4e2f85de0bb401981df040538b62b089b89c572adc2018445080a0dc42998067087226e464784fa8143057c0504e2983ca0bd2713cc11137538964e985051275388e4c2838912dd38864c289df13ce25bc3208a0e9c3f25042d94e1b930a0df44cc4e1392fe0df44c94de385721a7a65cc5770af236d24f1c00902251c363ff820305e918de2f584028a5b1afc30e8b78888f111c31c863713b1111e4ed864113c50b9e430880f0a5a2c8c4c440d585ce384c386844701aa122420385f516231a946d049fd8ac612ca200c5f50801111e1738e13088e1c361f886150fca27f419c853502ca2c42223c91b1c260fc417380d51c4221ec223869384761852223ce2105ce035443d83650a9e152424484070bf217ac22384451bba384c1f783f1002632e438683951686003425881b30a6a0ce4349470d9c3e388c70d83bb002600441d3818b015e378c191870c9c470e944f989e512aa27744b68cf5132d38861738e1307e2388429a8339143636c2349c69304d62dc434584b30019388670981651b621f944fe86510019387e1d583ad001a15dc32d84b29973059465c4e1d9106368270dce1b077605840b284fc9c370e9c27b85711c33002c4644e178ae6385452286da9c2b15cc27b4e13956e0352708c7e50476383e308861508d219d2706c1610405382e291860f096219d2704c0531a6109fe1a7827f167937ee008846b1bf5381e2a5806a9c0b212c53286cf13e535f64bf8d7d130937f614a86da9bf3067c0404b1189620032173c2e701aa37f42918df902ca2adc588800c9c0733b44c24e01801637fa439c34710e509fe13f832c9bff32ac0048ad896e30a545b84873930a25bc4cc89df13da21cc4ab4db5995600340058009180532e6043815d16da14d2173c0d509120fdc1b88dd91bba2adc2038011088a111c65c8dff0a6a1a94700816510f60b9c00683b90962246c5a1c2bf16850b9e2a4887b0ba60a5414882870ba2380c2ff8559050e0a341bb82e7076a221c13581a113e636d436842e7852a0a440b280890b061744143837709f60b9c10c81a11b5e27ca701c6c10d3d38062b986a5137137fe06a8489080e36c42fa8da09bfb035455b8371002237ee29a8cb982660574089452d92d6254c65c899481ab14b406a83710c2a0ce4299491f8bea17bc33a452d81aa0dc42968df919aa0dc448f4df9852a183a6fbcb1f158d320e51b8c830a5512a600484a917dd37d64f3896f13be2d944ab4df3818a25da6f8c4ff09ee144c2ce49e993d227d259dc97d1676250a6f7c673122d37b64c289f502ee255a6f5c983018a27ca6f4c9d1139a273c4b283351299379e19789828c37186c4f54de5868e0cba6f1c0f105ce03e26ebc053130d27a64f4861b13dd373604483b29ae7190436a4c8396da0fc404148c98ae20034004888e8db3107401b46838c822642067c0a3019d0db64f3864113bd04be221848509ad03561b8812f06da320c354812f06e20db42958c830db2035429686831ae623243818533022237342018897088a223a464c52b19061b6429687110ac623226b9c12f06e20db42958c830db2035429686830dfe35cc6e6cda7001935ce1b88403088a14cc0888ca3911e225a641cdd70d8d0db61b68da0943b17c465145318a0626c21b6c683025e03546d8836d064a0dc42968ddd06ee0fdc2e985f50bee17a42018407001a01a429584b10ab21aa434f82c3072636b46d98dbf0a61232600680091ae512ee0048c8286db0dc42968a1111910cd60e18a1c81ab04bc1b8852d1bb20ddc044829505220e541d58287074a14cc295833506da1b1c35285d11b82246c2ac8dd90ba6))) (q (q (ReplayFast.packedGroup 6 0x33642a5806b0d2636c26dfc357132d36f65f68c688c5718ac0354b25929226cc59289608b3f167c1f44db995ee264a348c65b0dc21a442594969806e00cc27e41b39a9608ec5ce81b3057e352c13543ff8bde101a097c12f013a148c1ff89690ae615c46dc85ef1be62c426dcc09d0912101a6d4c95313b625ac0e18da89b4f352c19f4969825e1a944b485790aee0ffc04e852309121014200800c9a2f1a4c6d04969825e1a941ff812f013a12244b488e5080e17bc7058da092d30ffc04e8523156e32e4200ce531b410ffe097809d09120fc62fa8406856727544bd8cf7131d04be1ff891b07fe04bc06a809d0a4a100443d83f1137233cc52082b30a92153c1f7855909120fdc2e98407088a17ac2fc8d1712d227ca68bc701110e0fa41f28bff01c613ea520c365148104be04e84010a9221ec1f885770af21ba4097800d0cba345a012c02512d910066d883ff87e202742918e5319e626e21f8cab7013b02741f883ff0d4a10042954d4d8c3a273a679c5710aea003265cc5630ace003263ec9ab12ae05e449e4baf8bde2372569c53b139d100604e83f1036210046d0459b86760a0c1f242b19a960ac40354401813a0fc420083ff0bea00442cd4969992a014c42e88171c3d166e2038067175e14ca200c3ff0d4a0ffc2fa840700d202741f882a115a614cc084859b01aa31f44b48571001a1aa42008cb892d317dc2c180890d5225a263ec59b07fe17a404e83f103620a845698db30bee004c6ee83250ab203541fb85d30e0e31f42b8800d05721ac434f8633182a0bb46d686cd1b7e217263ec3250b0602240f48c1119e636b2569c57702da00322cdc3ff0d4a02741ff859b07e2159c2fa8ddf0a65166e04e85670ac600341ff870507e214cc084840101aa2f1472985610bee17d42ac83f70ba62b4c2cd840700d231f465cc375067531f638282b90d3e18cc6d98dbd0d992b4e3828ddd0d5e16b2201c6cd0c82100a1ffc09d07e20ffc295491f904a31f2106c30d041a2b4a302cd4d0b490ffe04e83f100220ffc48f8533054206c430286c7054214cc6ef891b0dd2378264ace750d990ffe1ff8a858ae626e21ffc09d07e206c41ff891a8e7b091c145828f0ba10ffe04e873d00d20fc448f8ddd03620a841f7801301aa0ffc2f68a85192a19642e882850d861a7a64ac3630d8625a2542c6c70d0e32542e8473d813a0fc40d88407123617ac1ffc09d07e2247c0d885590ba62a1423983ff0e7a0d8c71688a511c624644f289f313ba26a44cb89d30c82140c366885d10c2205c4078a4b0c421cd4641c1a7142d1cf604e8a8507fe11cc1f881b1123e156406a85d30d8e1c0437f833b044a229448c89e513e627744d4899713a6190428183f90d9a216c430882b101e188430587350e79318e4c989cf098624da542c09d07e206c42ac83f7080e17e44f989e513ba255432081ab0d9a2a146654b5186be0ac611982b0945725b41c1899692d30034161863688030a0c200491f813a0fc40d88db08fb708cc19d4637894612c434f4403932621944b4440184660a3c6ed806a83630a8466a8e53001905b63778b74813b02740d886a51b72368204ec1b10806035404e8637146e14ac2978149021e0cdc134816d0d521b7a0b6c481080211a4201816d1d2a1f6a0b6c469010205b4308463783621a9451580d5080614a41b88c62813b06c420180d50d4a027431b852a82db247c0b6409d945603542018b9d013a318a515cdb903610cc63778a2a836306c420180d51d3a2d4421c84810661318e5f78b0e8a532d9c2948e8896a306c420180d5173a06c420180d51d3618de2408d42866310e42948e89068608ec120806b027620dc19884a8887314cc19b86148663058c05241b1887238f435384031b4e318c15086370662320c06a8b5106762eb40d88cb896a315641a2836313e627944aa8b5113b9369e2018c8301aa3a6411b833b06ca36c221cc4031906035474b8c63054210e419d8bad109e32e66d38dc28873100c06a863719063a5c63185330212003c2fe82a11b4202bc1b18337087211142ff8e2d031632e44dc857109f6002c2ce81d317a6084c6e14cb983aa0bb4109819e8887111c36643319906100c06a8331021e385422185f902da2844005865d047a074c15b8296888738542018331021e320c31b80d50c06110c71f857719721e340054cb98662042465c823d0676378c1ba80690809378e32e86f71bc538fe06a8e3e9c2b18dc2fe8445087238544dc4e979d2e3a62641c4031906318c74d4e998a5614bc240810900d518de20180d50c6e2f644418e990486002c74fc10f06853a76295848108093a6e5f788369d33100c41b837117dd18de31b891a9d2f08dc19d83651b413a566e181e100153a4e11b819e96a306ac3da8641179e2d42748c1ab12ad3a3e040808300fe37ba746cbcb12d5147e385851e9d1726441c189669d13090c1a14e878c3a264a715c00b03be370a67ac9b31292262c4da8cf512c1370e6e1800a9be7183c7298674880738ac352840291cb02244724dd993be27b44ab899912de371631c80788eff1dfc4fa44039bb238ac20185f50bf6373c71584030bf617d46ec8dc51be6374a742ce85018a33b259dc85110962c745328c01141e2cea742c98513be27b44ab896f1c46070c31c8a0f05f62afa59ace5319aa) (ReplayFast.packedGroup 6 0x11c13484cd043207643ff473786ee1cda3a0c815109a292c316862f185e320a39bcec30fe626e22afc4d31d6910c64f8843117ed124e57c8c1f0e92192c702443193e2277401285f9135207c433c85d311ea18bc45288e3123209f44c1834f07f6181c5eb88511096205c3fc87df14ca1ef43168a4b034e1c64391871d0e6e1fc440087950e82124c13c8545015a03f45ad855f007a102c2184bd793060d3c1fd86bf0a862f5c2d9881d0f4e13941694bd7923230bc4528af911c6069c38a48f593e200942fc89a913ba246447188a50ab2174c13e89d311ea370a13ec3fb0ab61574281862d0a7609f43178851102e1fe4657427d8c5e30bc57c87490c9628ec410885b0b7209f43674a3b87f620543fb8cae91eb04a401285f913520fec48c88e3114a174c12582bd047620fc1af899711ea2bdc42888170ff218b452581a71476286650c84ec9477140468d89b891eb04a429b853b146e274c41b8c790df21a1c344810f0b52055c3c3483f8476302c11c88368df3337c37c800a8f67148427b47b18026357a37cc6531c69164e59e897a847306bc11c826a89d70c640c283ec89d325f454b899089a325d454b898883ef118c5b341c18a7620fa0d9ce071a1e0022094c46b19be1b5c17941138dae002a01fc1090a5d009630186a7004a00fc0898955130630244cb870100a626e4284829c822715644c189550226265c380805313721524751411393ba27943208b4510ba1e84602403f93ba00944f286410d4e02744aa86030ba604a45aa86cd0382070c42e886112da205c3d08b1d101e04bc01f870106c61b1c43d82bf1b0d00fe204861f12aa277448c88e3114a10b433c8997007e274c08981ab0f6a18840d98501137214144fc893a836706cc27582d083671cd42c68a1f09221fc42c9403f89aa00fc2b385631d7a1be2094c02513ca1a9c4aa89dd0c06174c2ac81290e020d8c363887b057e26e46c3844112da02cc5b282fb03861eca094c55913ba00944f286410d4e2554301899700f225b40d587b5007e274c4dc81f7088202cc061893b09861d6c5658b26807f152437f84d50b521b1c2d181370a2e14bc0878186804b180c353809d09a2009438088870d8e337c43d8549007e06ca012c6030d4e23d44aa8997004a30244c140258c061a9c47a809d09a21af42168679064a04a427489d3004a36740b283a519be12ea274c5670ac63afa094c6a70c060274268832511ea1af421686791d62274c0128a3b1b3900964aa87b50356265c4ee8919114a25b45158025038601e445383fd0c921eac3d88acb101e0b4416e84eb09d204a247ac5591d6226e45eb809d09a223d438088870d8e014c43d81b38366260a47ac5591d6226e404e8e1f11ea3b1675983650476302c41b8b9d18f228ec1a0810f19793b0e5fa8ec196c220da51dc3a7074a12ec23486511476184a75fc6d709751fce0888e0715260d0c2ba824100111f9e5b38b9d08c6352a0d9cebf0365130602b8a1f0fe6280c26087e69d7f0e541cb84ba97af1944265841717ad3af61d284ba8b27280c260816f0b25387e2358e1e9d77352c6a144d188c613442a6848a9d73014c4bd4d9d9a862f1c6ce4eb5813a3ad275bc1c10c9616e275ac4630a8e122a017c02f005a16f2759c87b02913ac62a486ff09aa1b1c6ee85a3026e145c297852b02a6118c44381869d5f118c2454c2f86b630ba756cc5902e6165a755c3630d8d3aa61aa83c69d4f054c752c12d030d3a8e26a85090b451be65818b070372102417682f50646039437c4ea18192104c01b4e9d897e26b274dc5670a5d106620c81249c1f0bac74d81df1c1d110627f844109f11dbe3e0885d065a1dbc3674e9b833a0baa74cc34f0659293e52782ce9d2f1b443668e8d0c723a2a515ca2b13e53a4e4d5853b134112a62548a369a3315dc68c4e75874e0e940054a3d83862d9451e8aa69c7f0d0c14b810f001538f63f28165097538b623583f50c1e12bc6f94e2196ce090c0cf84690c220a4c33a4e1f88260fd270ac52f0a56042422f806a9c0f044451b8787067a14d4596813f0906155a6f1c10f1bc31e1c6f04bad86be2eb47494de180060cf26eec5a90892169a6edc6110476370e59681489a37337c50d842709ed345e3f28bb496770e3c3a44b2d8a8e381a595c50d1a3523e604b84fe8daf194c2714119801a080c08c42ad8e921e5c156469188ca00322e2c0690dad111e17d81c311f10ffe1a5806a87e309a41ba42378a6a044411b8233006e1074179412f93ba2c1c4f2409d81aa04bc04e848907fd0bce006810f0a69035606a86a5025f0274244812f080e11142e284f713710096471891913ba00944aa411393ba2cb44aa40d5825e03543488113178a3362089cb2b013a122420386910bf60fc42028013002211146ee8371025e14dc06a85d319b214d42a58c8f0226021c04281531be607a42d586b70e1236cc1798e21088e2cec2964b2b813a122434883f106e204bc66c854b1a2e01aa348c09d091210140088407088a37741b8812f19b214d42a58b2b0d22044c0a985ab0dc71bd46cf469181aa02742448405025e33642e28b2b0a9601ac1b88535021e1a4c6d086910dea1b8c0064b2b813a1224202812f19b2152c1b885350022101c2228ddd1b86044c04381530b5636c45958df29b8702742448371025e)) (q (ReplayFast.packedGroup 6 0x265c1258af3068a073214ec6a70a92009405085fd1372027414e87408f03118c59a420d99aa14bc2208b970b3a080c3f2820c853b1c0c52085090d8e352414e4741813a387c52085610a1239842978ea50e821692391c23b1815028601289eb014231b22ccc28b033a07ba050c0a1137103561b1887b057638b441f40a1804a17f428889dd0bfe1a9c2cc87230632010c04e8781014200942ff85fd0d4e166439189dd013a1e0470f851113d618e418c8043166a335466e846301aa392c41284bb10be345c3f28983186a2af23c0ce1f0a2227ac31c83190086153443d8887057608e441f8837130602f407a80f7176205ec549800909b62b04226896d0812283c3b7cb1f10d502861b1888706d6118c29980a1191e03d23a1c11101051c8e18c80430a921c0c0c285171112377459885630ace2e546c582028b33009448d86a7004a17fc0f885fd0c0e27744f589970b3210f61a2843d039b18e447188a513060df45a2885d10b61e8458e877515d60cb40ca82770e461e043ca81cd049e23fa21ec09d1a92153423181f71d5e2fbc21e83f5106d166601289970b321c44125c02513d6277431c899711c6229430386a70d8e21ec579824b13060df41a38b450ede216c58e877515d60cb40ca82771839166601285fd0bfe010c28b86a70a92277401289eb0bfa02743638a411c5a37e473084bb1a2e260c3b78b1d10d6035420485990e8626e206ac5d30c72035443c4af390f615347088d9c8edf0df41a3876e957b283c4b64a41899e3aba47ac4f708260c34419c8d510ee2c3a40cc7e7161d200642782188f6709a468b47779ab2276a3a1c50909ed1d0621e84f68e7332f430747378a8e133c2d14025804a27ca390c363072a396419e46378dae2bba318c23b0681147e0b28c70887306ac17d8b6507ff00fc41043c99a4a04241dfc28d06790e360988c8f09fd064666f81910d8e14cc15084391ca60dac4f1419188c635aa097cabd0c21016e0068738807f20545658c44804b016c4f289dd004a17e44d4891911c622942e9803f0ab22e7c42e885b102e187c5258621137215844e98503030500fe2e980250bf20e3402d83c9135227944ee891911c6229401f8983025e274c281819110ba216c40b861f149618840c14191930619045a28ac7141e265c1bb843112da019c186852f191e0bba097c9a907f627944ee891911c6229437f819110ba216c58e87750fe204bc2058cc3192106463208b45158e283c4cb8377086225b4033806909a60c341df851f11aa21dc41b403f8ba600942fc838d00b60f244d483fb13ca2774320891911c62294192803f13a6140c1ff8b9f16aa217442d88170ff220ac30f8a4b032218842958a1908ae14f43bb860a87ff26a44e9850307920fec4f289dd0c82246447188a51372156c2ae852f0a56115c04b8631158e36bc42e885b035a2c7441583ff1606182c62c8277140518c61bb863114561c041b182c11cb118c666287b2807f0e3437f803f0a5e1b1c08783631a92134c2d485a30ed2061a1e4c9e51352277448c88e3114a14dc2a6887b0a92092c4e9850307fe0ddc4dc843113060f2429285710aea290425d43ff958e216c30f8a3a879315346a4887b057a15241bb83c914561c0472c8de0879333143c3833b0a42149c11b84f68597268c5cf89a48307069c57e8a3a824308bc23a405b871a1af401285f90cf2174c30382cb1352016c1e489830242060c42e8861101e205c525825b11c622940d38715106626e43188561162a274a0c1c3c913061dc447486d10306265c4b683770e020b041868d070d8e18dc1f58583186a0dac5ff43c9813a1c841e484631d5e2fbc3448ec2879335246a18cdf1c79016e01285f913520b2c1c687371306048402d885b0eea26e4297852b01f6025c1e48701132e0df46f2405b9826260c3b888e90d9a1b444cb896d0c660ddc38082c1061a21dc1f582ed19be1844297883702a6016a090c3fb1232229430386bd0cf214dc43d85490496274c4dc850307fe217443087f9101e13b458a8591024220d21ffc77107fe265a39bc7371d651c8643d85230d25124e3f28c64859726e44ee838d0ab200942fc82cb182614bc2958463012e0f243438e310df220dc05184fe879314ac231852f18261b1c443813109fe3b1464742cb8bf226a42ac83fb11c622942e985370a9a21ec2a489d30aba140c39b898307920b2c218c37706fa0e244cb843112d90b2e367885d10b6205c3fc8b1d0eea16cc27685b903221c8416580ad0ed62bca1e4c55910f617e44d4854913a615742ad824b07f6246447188a503e219e42e986330d96192c3a1807714061dac3cd82ab0926265c1e487c1102e1d021e4c737130617e44d483fb11c622942e987f10f9a0f22249c54910f6153424943c9868e37941e4817301fd1fc640a8741996616ca39bc2bd02520d9441f455f81f63792249cb4319be135a04ac0950122165a218c887061a20621c6c38d1b610ffe36686d111d218cc1bb896d18f20c3446a8ec083071b34368877111d218cc1bb8997030625b21c6c431004a17e42e988a511c624644ee89a913e20fec1fc874110b61b34368863306ee1cdc4c1877111d20e344cb896d0306274c281862d0a762cf4317885109261fe405684ec83070c3416085f90abe1c2c1f583e5030605fc0c2806b07fe) (ReplayFast.packedGroup 6 0x41c352802e88830a9c56641358406002409a4281834e050a017c02f020e341c35b87810cde17ec220850f09ee18d437886f3050221cc4c2466f8cde041a3c0c9bb005e312235bcd07005e35dc08387810882143c06480cb09ee105c2098635040625a435b83af159d1e060838781100a1ad436f8ce319ca0ec408c42818c4626044a98e83132a06ac18282809a0f041c68385fb005e35dc35788048353269c74189d10352391c1fd85031a1f02ac42887f909d9341e0178cd499af14bc29580971be1335666786231bd9333e73889ee998727b431c89f499671c241f24cb1930a27d44ea8caf927a266470d8144994b06ac516c0ab14a1226674289f5130e32944ac4781820e201435a8a2c886b10d42db466f900a1ad436f8a2d0db61e046728295023108063798898805f0804083802f0f0625f42fb85f5136631fc0294201820e00bc3c182010bea26b44fa89870bee25641a78179163624fc17d89bd194225c2100c201020e17d42fb8c7d1376144c40246058c0a32ba100c1070bea19bc63f820112ee17d44ce85f7069e326e4a4898b060a2c6a100c1070bea31fc4bb81070bea31fc4ce87050bee174c64d8caf1292258449783fb0a0e0802657c7050bea17dc46e831d030a146407b85ab172a058473d4c9b8bee18144a4892f069e320e1848b1a8c0b0c442fa85f711ba061428c80f701f2181405d854b015d31e60cc80348cdf041c01787830bee19bc5bcc05312ed2cbe446890311962222337c107005e1e0c2fb85f50cde201428980531cda25cc4a089291cfe20261b78850900b31e427c466f820e00bc3c185f70bea174c1de814780a6220447d8943117e25ec736894112ea048e317862d0a0609f451d8a4b07f22024410885b102e164475b86d1024605e40a38b2e805f00bc3548106860726d43208e64805f27640838c830cde17dc1818dcb020e19bc2fa8db30ba614b4428884b102e2c745328805005e2de44d28e79158d2de630e897f12222de44e78e1311110c0e33781070bee17d42e9830313ce26ec4ab89f5193610e44b74c9b993631f2181c1070bee19bc641861d00a625fa100c03b07120c0c1004c9187f636ea641c1070bea389c63fc50b158a31e627b8097024d31c64de864113691e3e4d28641135919be08386ef0db61e3c33749d993b218744ef4c03801200346014a2d8db628b436f4a3f947e12ea636cd4d13a928b612a8cd6824f14ac0938534820f1a1c4f58c6d145a041c01286650cce12ec1d18c7116871bb436f4a2d8d0e246c4cb8107004a199c33284bb18e226e408386870bfa260c0128b43088203046a880cb1276274c4b68a1386f20512083c68713d631b40128a2d1826284c297852b08c638c408384ba945b31c4516802498e31a1c6cf4c5987420e8c25d4c51895611ba622cc510a921bac29584ab19ae1b7a617c0871b99050e1e283c704de050c63f47938f2603fa60ec6ed0db530261a3899497ff12bc25583f501052fde04380850ce12fbe5968cb10a55095625782548fa7028c3e98535090614ba5efc5c50f61041e71a810701012f5e14a83a310912dde3328bde96cb19946d04b43852a1e042208a4504aa080a598c15702c203da58fc6231d052bf615d83e29483118c718470d801a00243864843908627724f1c3ad1c0e01fa41bce5509d104b60a9812d13c51e3624185348d0f00943438a41106e2dbc1d5878c95a714943c348378dd21b7c1d583ad106d2906012868714822dbc36b8db09483009466780250d0e0eac1d684bb13e2337c5fb4687804a1a1c3748a4089a31ba42684abd87460e8441b4687804a1a1c4f886f715a62af45b780250dee2bce32e86dc95a71a1c01283a3074212ec37b8d18957b1b843278bf68d0f009434386f50aca27c42688bf68d0f2774012868714831e3c4dc46878d0e29045cc89b894831a1c2e989f11306265c1a489d30a761afc42887ad1232238c4528377111226a42fc895516ee25b41d883af09762f7c5fb48898a761afc42888170c5a212c3de87f90a060fec52584ed0c5e0cbc196811b10f3064c50b484396ee25b241bcd1909751e3e2b988370f1d20fe56989e6906f10f42208d19199e1974706478f8ae610f468c8ccf0cba04643c0c57302c205743c085348a5b14b430e8ad28f03110447c474186320faa2ffcbf50101134632786da836311ac0d8444993563a4c268443d8ae61b6a14ec9bb1cb6262c54b8976849715e468f41c1908607043c78a97108d084e05e8032841b263c54b897a81ab189406a8af8839b112407c40d580421c52050c625143100964f9802513d631b44dc802513d6189c31280d5039a0ef404e829d13ba18e448c88a501421a9c2fe842d0bfe07c42e98e1f0426019c08b836b1c96015c3a2820d0fb21e6c66a855909761b34136885d10be0aa458e8b4910d61a14248840c84271a9c01282130f02221a109c0250bfa027470f85ff166a33542318e4b00d6062410684bb057638f4731821307c5073614e8607004a27ac4ee86a70bfe07c42fe8711132e10f412540d5814224ec14e89d30a0a02744ee802513d618e435385fd0bfe14dc2a6887b0a9e02c40e688870576035411c8983107e25b44dc8e1f0e8220da41fc0ab05fa283c42e87f90f4230ea3a0c0c90882149405241cd853a181c01289eb13ba1a9c2ff81f10e22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc05180cf069e0c5c18a801f005e13a425b85a089d3028c067834f062a007c2c38c9b1571033e4bb801f014600bc274898b0692033c18f855f0b43326c4ce455f8e0a135443685a301da319a25bc70509aa16ac2d18139030e021c25b86a289d3007c28c80cf925e223448188cb131625841a48379019e0d444de40a3803e1c1401786bb0a1625dc00f802f0e0a1aec28580a30a321454023858704020d3c4978ab90857320c4a442018582088411181991a7a16841f640a3803e080401787050d7614642858501014610ac4978307131510ae1a7867b131624bc05582cf0f4226f448188cb06fa0492051c705178a1e0c5218d19075e0ec40514201803e00bc38286bb0a32142c2808201069e10ac2708971124e257443e88f711762fb41a844e185f20bf4495442b869e19ec49780ab059e1e844de89031196262c5f6812484031c1435d850b019f1e0c608401f803e00c400f842b0402033c270831d163e11ec67644e7869e215a270c0cf19da007c21580cf069e13844258b1f0d7d1386379802f0d761b7c1d083770db61ef43fe80fb0a6a12ac0d48bd6885710ac018801e885710ac00f80cf15fe20142898a010a7613844288e4889c314ec3fc8d5900fa32b2215c0cf189106a6287811902ba058447c8534819f007c521865d0f061bbc68c86df0062028c0ae81610a6a14bc2418c5107e6298c60840a3801200342178c5100ce120c5d0401f8146007c23c8495035226144fa89991c36033c66a41a988f2335418a831f0c4621ca00fc42b005e028c24a81a90e1e1aec00f898513ea266470d81451376144c49e401f805e028c24a81a90e1e1aec28084e10a1e144c3118e83003d13860518d7688f30c6c6e741a9814606a43bb442b81461dda0d4c0a31b9e06a44c288a911ce24744fa89ed198617544dd8479127a02ac215896f05fa283c42e885b0f4200fc01080a9035a189450b442b814626ec23c893d0a0a27b44fa891d11ce22a42158da11356336467386270c4a1384609852b1d5e20cc2348e4b073632aa270c5370b8a28ec3d8885b121e20ca0d4c0a31b9e35dc23c80a319da14ec0d4847b8c4625ac49c8e47069e0bf423d4479805e144c08388048353028c6e782d70856188c0d4442b8a1e13e427b88f50196105c209839b1c01041e28d804319b2339c22a40cf828a0c7c49e40a3819e028c4ea889511a6242c4bd89d7131e0d241be810706a224cc650851312ca13e417c80b3083304943d68a5686a30c1c20c430389c20492083c9b10147033c08380a313be278472a89911cd613a403e884d126a32842898967041b0be453f40a3820e033c10680a3130a27d44cc8e1b028a24f4650851312de0be453f852f0eea157a159c0b31609028e08380cf041a0acc27c84f70a5e14ac0518c8f02b60fcc253896900ce1be423742b38a7614042878513003d041e4d989bb019e08344de853b1cfe212c53287bd1cca0c0c29789770c6603ec1a88e36819f0834067831b06220c745bc810709f2167429741078a1e041a067c20d019e00bc38386bb0a1e14bc2958cd7012e13fc0658c8f179a0e6c10184ab093e1a62067c02f041a14bc2958e5b019e26ec5cb80fb12ee1c1c029834f167a0b0442583eb0f7a0ddc19740cf8e0e26ec4de897701f6014c1a78b3d0582212c52a87bd065e2e1c1bb896116f6033a106c4790e0e14dc3c9842b13aa234c485897b13ae263c159820d06920df4740849d1096192c3de832f029a139a3c9c53713be27844c88e6b13661aac67584f9194202cc5828966885711e4383853708561aac356880509ee13e46688413024e120c2378557027a04e43c9898512e639fc1ab88510f4201f44948ca117a6256c4a088fe8f27014c5e98793145b27d4444c58913351e4e3c98bed14a62fb473f827f1cfa212a3c9c4f90192032c37c89688d2f0d242c9c5d7111110ae23c87070b8a00bc35586ad19b225dc68f870700a62cbc0218a5d08a2132c34b842b0446004c0da458980fa24fa23cca2d0a6e00bc58086bb05ee1624337831f08f1162601786bb0a6e323427c80b3024e120c2ab81170f262754469890b12f6275c4c7859305660d3c1be8e81109612743de85888f270bdc3c9898512e639fc1ab88510f4201f4494831f12820b323c9c2f700a60c7c18a879313ea266c4b88c69160932364d88d2516f12c06580897d13c227344c88e6b136605146464b018a0214dc580850f0a26007c4ea8ab90b2624cc1fd8d0e803f007c4c28973195f01f4494401f803e32bc4fa401f9cfe21443fc801f1ab201f4459892d11de175c49f827d19ed35664c4892b1aa302ac5ad4b01960226c4692c977165e2ecc68fc9bb16732ce44c54b2f937a26ec597837d131528b60178d1f06360c4418e86b30cde2de427b840900a625044a1892912b617645164ca58bb2329268fc6bb19c60b04580cb790a1e144c083447992fa277c4f089cd132239ac49a84e9160211e23c9cbed0f26294e49e814513311e4e5f68e7f069e214442587a114ca1ef45638c5b0d9e0cb41978a530c96093c63a8792965f26744c585d706922cba68dc9d7129a273c4b28d078bb210e2671cce3027e04e41f64ce38aae333e24386a2959b0d3c58d4a29976203ba439ce8d1b8d1e066e28cce8d6f28a45ad466f80a625f2083c053128625d40bc8928805f) (ReplayFast.packedGroup 6 0xfec28184bf0c4a189c26088170ff21f7c5258437034e00f46378a18873302f408884fb1526109a0fbc54310f207dc1cc8ba10d4a26ec5ca8d2c826f0fac1f28137031107de35289bb182226c44de887918321a944dd86791366232c1de854303ee25845f489490356176431782fb038600fc3c2882110b607ec2dc890f177a19241564c198d4a35da55fcabf0d9d015602a86be97d31a9438382c10bee0c6c3868ce319be0524297806900ca0d7c08786d70d460fb43ff84d7182e06220fbc8790a860e4c18882ed05de3aec033806903ee365c1758d850bee1c346404bdd93ea0db44ef899913ea255c03c896e97af337c0044bbf868a2cca5dccdd913e92cd62358b351c5a394c7058cd897530a2c10d4ba182da1bbc68c8b8d10912e562ff8cd313c62122397c5db0e5d2dae3ff820316d629b21e5c355143d0dfe3c38246853f0dfc14f83ca971b15e41d686de8983202c41d8685053e0f042ae855b14063ab415243c190ba20ec40585950da60f04342447782ea11dc26048798d4a21e2020c75d0f4201025bdc3ad13c517fe2ff81111975278e0878e89010a15e44f18b7988d60bca2ffc667048217fc579c46b0c2d21e64dd887918912af606b87870cfa0292472c38305f22ef43678aa9177d2236366863317e921e643c86a519be389a43cc8790d4a150c55e858311ca035c0af816302ca2f9c1a187870a660dd4033813b014a223255ec6a50a86267442486d71c4d294630e883f1b710f266b486d71b65062e0c5813707912676042810f0a5e14d42418be70b8a155c1a0813d03662236446846f0026091a446c46b048601fa43cc54302da1bbc0188d1910f215e442448798dde05b436f87831b460eb460146f78dee21e468c8b6f18b22bca43cc6f7157a1b7a43ac223043e0a140f747718e0e1a622a2c6530d35150e06e89b888570c6c5c642518bee106206ec9770d4a03720dfc51510e9037652881bf04a226ea05dc0bb0bea0372128c5670ac615942ac8c4904a202ec21540dd8a2a13540028045171d02ee384867b030a0c7428c8b390bee23745ca80f901ee02ec10180af05720e6c06e442b869e10ac2fb85f5125e2524641899c88570d3c424892f0fc22674023842b04030c6c100800484a3240c4de888d1196262c4dd8cf706fa0d1c2a185450ee2217442d87a10eea1394128832d10f20b4a597c99b03ea24fa3f0c7050bea13543f04acd856e2b32386c70706360b045ee858302ca2ee22c9c6a51cd906fe4d98a510ab2164c0df870d137a26dc31c86cd10b621347228c0e96531a94701470d837e15dc2bc80310de61c344768531874233820dfc9770d4a1c1c2ac8b29165e2ce429881be96730c7428d81a496531a9438385591b4a2cbc0dfc9bd136226ec72d8e45037e014c42584b5058217dc5328b290d412cbe2bb857910920e84582c6ef15e52c0627282ce95ff094c00c4ae58d4a26122c9ca510b26303a55cc2670d3d164e62489770ab2164c35e8e5b137a33dc4c5459398221bbc32786dd15720ddc1a789031c8a223446589b1131621442c987a1133a30145d98948959b17dc34d4ab9967226c2529c51702fa169a528c01f13710d461ab8350919315d446440198122006251ec65f10d22b9436d857d147915be32f86f10db615bc36e8165147b1f9448b40d58c4e0352020c3070081130660c84c084031c2c10041b3822206ca51dc30717d11c8615a872080931b2402442ad81260ab2500c3051479166e1ca859a85470034700401980320a8a4e6c70b1a2926863838cc6873f15ac1cf490f8bb23ada261c5050985053e2b9814e91f31c2c68941918e0206422ffc6670bfd23d66fd8c12914713545d4489983ca228a436c3251b7913be25684ee88cf0224233478b863230ca1e6c09101260f320e3c63b038e16e239fc3850c961b4a321c6430d03072c2dc401f8d4a007a0c1c6390c4a189c1fd85d50d9e1e2c42e885b102e1f7c525873f0d02060a42bce79134226240a2892c90670df45a28c5d1bc9201627c8cff09fd1ec628784f91d4213da3c9c93f028a266a3b2cd1b139918d635184a509ad17764b28c97124d16963b280fe8b431b6c36f8d190cba06a22c4c5890bbe176c4a94589934e17744a3455f933627d42c489d689d33054110447b8a32106618f86ba8337394c0cd8614827330bc37240a38272059a00fc02f003e028c4ef841917d6142c204847b0e1219ec35d893d06220c6c055896f12ae3a442ec8a5088f711ec5f584090a1613e44ef8985005e13a425b8c7e89d326644fa89ed198638cc43544b78e0a135427486ba8833028c4dd40cf8e0a145435d855f096d028e00f802f0146033c28584f908f61064384867b0d760bdc188831b0b3a14bc29b88988833028c20c8cec88f7142c27c8beb0de218d220cc0cf003e31fc067801f17d6104c20b850b09f202cc051802f08f61bc420c8ca10b42032406589691c0238bc0ef8287051a33541108e4d087e2cb42d28ea50a5d106631189ef1142237c48a899512d6395c17c841888f7033c00f850b09f2028c01786bb0ad6168466a8bb30b3a14bc29b847a8cf71c2428c831d0d75168618a8cd4819f3124051c01f0e0a028c17b80cf198e0c6c63f8977133a2b344a440cf8146007c382802f019e142c27c8c7f09aa13a62af85ab0b4604e40aa8186819f)) (q (ReplayFast.packedGroup 6 0xdee1ab838305f229fc4268acb16021afa113c8a9133225bc4d5891d11ce0db44f385d707060be455f8a7f007e072456581ad0e2a187c44f41f384e207cc4c8893500fa277a0f9c27106f6011c03185f703ee089c29b883f0a76335c320893d133215642b885750d9a0c1c0f942278d6e089c42d884d0f0318746dc46b7927a26644b789ab06da02ac1c186b70d9d016e35281f704fa15642b8857500b513064c889df1caa14fa02dc4c10ebe1b5c02d475f8a7614fc2f3c6d7124514fe57b884b14ca219436b8a6c89831b5c655427d8dae1d7a113c227110a230c47e895d13122ef42eb8d5904fa18bc3fc86d115622cec29f422780fa23bc459892715ee089c472449380c607dc18a8ae70d4a13c43af89d903ee1b640598063062a2b9c35284f10ebe124c63684c110ba216c3ae884d0bcd1b66278831514f213fc40282ef03aa14d41d3889b02221b62278c31515ce13c459a475f99be267408c472d9356279c2eb8a4b103e2c0a2f3c5e719b6130c49e44f1862a2b9c27844c18982179e7438998898313042cac07d09b7187449b44c186da24f44d589e70d9e130c2eb83770ebe247c1764493862a1cb4260445188063a2c368425990b621342828cdb127907ce430880f10b6213442e81f30706114412c859088a31eb43d0853b127a32ac45382b7164e06e4224c1a104390f0627b84f90732105c624437b8a06141449642e789ee13e404b82e684e32254469890b131e27544b2893307060d4212cc17515ee24f20f9cba712dd00662ea8b5915e2189425f872f1646140c1fd8a4b04ae10dc2ca82710a7a07cc00c8bb68307114c228848509b5018e031849304b2060c031849304b2253c029866f12861e044ad41838d4a1dfa031c49304b2007c2ac81f700c6143c1e088730f26112442e875d0f421eb458e85e706f60bdc0c18ba286f70dec435840909f602cc3e382e1184a39a23c9c98718d21e4c4eb45e792f6263c499834703e911267288b831c761b4a1e0cbb303071a9438740638d4a374c35281f704b2007c2ac849300c612540f88e9710b62134224850310e60dec2f0818280c71c3c0f880d30a260c7c35d84951b42174c30380631ba50dee2f3899083070dec4b9898917da060a1bdc37b10ae0df40c1437b8c7225d44ad850307f612fc69a83c110c21f7c3128627101e21e421b42a5868e140c3e7880b06f60f1458a87350549018e0318973132226544c48bed0f97140c0c1406380c6393c73589db12ce268c42e886110c60be428183fb097e1e843ef880f0e62165421b8b1515fd018e03189811cae302448a88df114225ac4d38b8305f20fec1fc885d10b6218c3f887ad0e62229c1bd87cb1405018e31c897d1706217442d885f10c61e8458e877516921cc45ac806290f300642ca406386fa18e41a38833065a21e457d88ff174a0be40b98063028521e631c88bb10fa21e44af497d8c72220445f88fb10f225d2249c2590d4a335435281f704b2007c2ba8571062a0a8c2498da0929f014c4b945e79cd624d40a2897c8b1316244ed894f0bce268a19acda91bea14ec19a4c498b3a2d4e29a8b530a5d30ce42e850500812fa627c8cd10fa62fa212cc25916212d5618a8ba2900f05d440344f18ae215d427887ff14f12cd62b885751c312b9e1d28c64936337dc58348c985f20b82403c595100e2e7a43ac111053e03241d280a5067a04ec05847c792ba25942618926866b2c8c19a89a28797070c5aa439989ee13e41f982e78b3a14d212cc39904b21af40fb82e70a1e2cd46248b0f079630cc59a84f919a22fa406082030f67388468b8269036d0b9e1cc82590d7a07dc3d988c905ce2c3c3598c3303ee38843e381b70b8a335a3e3c2431c1e2d9c30882ed08d20a5433a42e783ee09643d988c907321af424a853b0fe6044454986b3084e26c433f87c70ab221d474b835705cd1f1e0fb81111526335c27f8d8115cd1ece12c86bd03ee31243d987c698a313dc04b852a9893232412c439984b21af438781f70732143c5d98ba3062a232459a888f17d230ce2b8857500161f942944be989f233444ce80cc966b1fcc0888a93166a15d43f28008966b044454984f9146e2674573cbe71a2e080a43acb331d2d0e6612c86bd03ee0e6402388c910ea2b9c35986af0486003c7108b670c2231e4234867505120882573c7b303ed21d658787c70fe6044454986b30d5e26c443a884f1a7a302a4d8c0c9074a0e9c3ff82f091931af459a47c7961e1fcc0888a93084e13dc27d85750fca080a1ccc2590d7a07dc2898b3507321ece1218b670c2211a404b8675052a14a427b472d81861cb21ccc399161d13062898ca1186a0e94464425983ee096435284951332277c45489f5123a239c4f68bb912ae17546618305053e24f4055850502ea13044d583cb83ee2cd41e582431c422d9c30881b708d21ecc33a43cb8a1e2c3c3d888c9074a1fca14fcca101860c5c61a85711cea2b9a12cc1f703e226c435284950e1e26644ef88a913ea247447389ed127a175466180ab060e14140ba84c1135601045d187cf10ba0c543128e97122615742ad8383053e280c51d8259079513061fd84bf0f8e1894313853d09821e8406a4ba191360bc25cac033006a0bc24d8c1f101a60c7c352870f1332277c45489f5123a239c4f68ba30baa330c4d5849510f3) (ReplayFast.packedGroup 6 0x48e6518513024504a62ba85710fe60e5400441238f7e1f540bc87c880c707dc66b85c50246018c009824319be06dc213819f1be207b400183be80c707dc0318463092604a401b412f8d4a01040fb81c10d4a04ba031c1f700c6335a083c1f700821a9418d8017020e15c42ba822705d6143c2fd81a50cda0a8c1ca82b504e2119411e81d31c7d11960f981110f0e0d0c0da8ba884e3010c3c58221109e066413842eb8636368400282c10bee144c02382210446226c3ff828b03a609c669e833a844f07dc08385750ae20104352831b044e143c0d282a3072a3aec2318df2844f07dc08385750ae20104352831b0382001416085f706a6144c02382210446226c3f98c78838315d42b882a304e20e54294410783ee0104352831b002e041c66b81c1044d041e0fb80410d4a0c6c00b850f0bf633440d284f9020e16746f08397072a0a8a0e0c1f700821a9418d801719ae0704097c041025e090c5b387e70c2211a41ca8674853f02941b080b084fb25bc49e82fd164d09c6151839504821fcc50d8b0e844f36840e0c707058217dc67141b1810e0214087807f05e6091c2418da6825f07dc66c80411c5a2c3c091c7f302220e5c1ca8a930231018e2ab81090a6a20142358032802f01041c986a503ee0c4457480cb05da30d400b85711cee3054142828b09c6018a00bc01700820e4c352831103ee30d457480cb025e31f417681231bc22e5c0dc8da10e0e0fac1f382b9068a352c3ff859108b6131c4288817163a06c44d18a89192106c60d884f3096618cc54185b883631aec27b85d313f504be28787b119a22b3c00541239d76118c5b382ea80c70d0c5cb83eb0e0e368200bc1f700820c4457480cb0726235417684f115ce21dc3ff801708ca107429a852b02121a942ab8487091212cc449866d0e0e0b042fb86a2808307dc020801f0ab21a9409182710a26018c6e580531bae25cc1bd895a80c707dc020801f0ab21a9409182710a2615d42b88063063e04bc0e0852d03620a7a0e0c84b14ca2a446d941b193ea386c4cc836d12de32ac11382f9157e0adc0d8412f8c0e1304138812f0f56216c5488d3118d2266c4b8827d056e229c0d8c1b9182d04be42687751cfe14dc73686f9036221b474c81c1044a04ba260c9f51c3626144cc896f15220d1c17c847790ba216c43187a10eea1cc463a83b9859a094c6f282810659048e35281f70082007c2ba85710772372c1fe894f02463ae21fec0c3062e2e8461a43b98d4a07dc020801f0aea15c42ac83150772076417683fd05e2030c2af8cb10d6e14b21fec7e507730ee473b42dd856e0764110429f906e277a13ec98718d227844cd89d7115a23ac49089ad0d2e27d2138c55f196209c4548885b109a04d629d8e7e8247014c657404180c607dc02086a5053e04d42ac85710aea0f240918bdd0eca114443383fc824715d42b8855906a6181c1928679098209f4091853b0a7e0b744ae8945108e06ac17d85d9111a00fc42d427d9332183413e4135853e1a940fb81350a1e010403186d309ee2f743b2840915de0ff44288b1d08ee26444ae89451326070c2e0447786f6300214fc6a500c604d42fa81f70a1e010414f804508ee16542ac8b35074a21d42f3841308a612d46d986370d6e294236cc3571d0d1ade4258a6519d62e7c4e7893700fa264a31bc9df13aa26644f3893d0a0a201a2f3cc9d111e13d472e45958d4a143c3d88cd1133a39d4715884f19f206da23bc6d7166a1b4a201c8670b210ff629d8780877f0efc1a0435388d633cc3298cc885bb1fcc004837704821b445df8c0a84fb277c454899912ae24744b78dad03860ff455387ab159631cc16e8834826b0104192806303ee1a941a9805b04fa1d946d986b70a2604d213ec32500b609f42ac85710aea100c31b8d6888070c9402d875f02450d4e352804100c607dc14f8c7d06a63a1c3528c7d0b2a35321a9c6a503ee09f42b885750dae2cd4679800b00121acc5ca418b8d461a6414482c280f3268c3c7894700f2257a09ac041026a2e9c03e8935125a249449b85df140104d64c4892b02f22512091c98f12ca30a44a640c78356048a02dc9ab07f636b2020c06303ee016c02089d7018e1a941a989f50bce22242b885750269031e02089d703ee018c02d86a508ee28b2020c1f700c6016c287842d03e2010435283530bce15642b88575026a09c406389df115224f44cc88e71866100a09ac50f063e010c09a82b70316305c5d580f9051602f46cd80ae8bcf1a942878be919a213dc27c831f133a104c05e8203111e0adc0e98c16818f3a1c1bd8ba6808307dc03185f700b6143c21681f10d4a0d4c23b82710da615642b885750082031c2f340418df20102369c6d719a213e44ce820288ef1a94287831f008611dc36b8cd1133a04d223bc0430ae215d436b813486a7143c18a84f10db22b9c66882598196080a0f9c88f019a2e6a063cba710ca218412c880f03e5010633c89df115224f44cc896f11ce14141c180411476202c42e834506a60d5406385590e7e1b4c3248476818f13e41cc8969018e1fcc5eb828d1815016e03186a500b636cc0fb827d0dae337c2ba8d688b231afc30e883e892737c429a41f38a7616342c884b502ea2b74457405b8926018c35281f700b607cc28986b78d6e26444b3837b13bd1ade1138c011d0e))) (q (q (ReplayFast.packedGroup 6 0xe44067801703820b2c02d41c1802e000c60c80cf0d4a0e4438285f70732011c4dd81c106ee26f40ef8537165a0af45ed83c083bf0e642fb87050a5e043c75383bb1b22169c15b8d00838317dc38286a51bc2043c0ea8849099a07020eac2b703da1a6a00bc0031832033c1c881d5002e077c1bb8c0f080e14dc20189bc880f1334382852b1a1612ac34c440395120f041e5827110a22bdc3418db887971e3c4d143c18db21c5a0efc0031832033c00b81d5011207dc1e082ef0d4a0e444dd81df1bc10f0638286b10949077e045831705da06e41e540cf8bea033a00bc6a50722000c00b8db5074a381c6f08c190e0a10a41e0839f1d4e022c35985ab0b4e0bd4269852703be101c1fa80348783075435283910006005c6da83a5062e0bb40dc89bd0d4a0f041e5cd55151232444098a4d1baa31c42dc43c193be3a4439641d58006005c60c87050bee0d841cc80cf030613341e081111d4e022c2d48a790a8e2cb40ea8407057a2ffc35043c18a5e14d459682bd14a90e7e6f0808b05dd060e10181828723306435280030dae0e421ccc7050bee11ea1c8ccdf1092043c0548bef0a5e0ddc11d853713760d0430889bd068a18cc38b4361862a2b9a097c1491bc2381c0848d43025e0fc47108b0e829301a42a3814886bf36143094353909e01ac5d68b51161e0d4c151435b995a24f210ac5f5042a1a8a0f5ccbd03d60eea1a9c4c908221a444fe43378ace02a2175c2eb1922204c5268b24866b19044d942eb9346257c4d28439128d080638285f7040211ec02342cb99ea2bba14fc7050d3501e603c845104e2217214bc991128a264c21c895c84e3205c648407980f2262210bc5630ace21220fbc2c304be099c19d41f3965a38520f6c08501120a3c60a83430676087408483f083d70a1c35041d3997a2b320e0c47b03822cb415e84a4838316a4753852e836f28dc11e82331c2a02020d4c601042e0faa0c1c31514f2226c17741078a8e2cb46a58e11165a1c8c5ce8106828f28dc6098818826f28dc6fc8149020e002c68b82691c4104be2358c130d262cb2083cb0f08d6304c2a384070c1e224c5ff842881ab38446d040c785f20152054c09f021e381c744807e813f02140438b78802f043c1d38787165a3a6a001c1f7000615cc00f8b190d4a005c02086ef0b42385c36f40178ae61a941cf809f0d5610f436f83ab0752291400b81a8813f021c51c83ad13c62fda020c0871339005e2558492800707dc0208003003e15c42ba809f0a1e02a438385f5002e00143378e091bae014c15c894312b6176421c854512fd02a628786a50ab211e415180c71b9e17ec3bb8dd31b9e12547338d7f10ba216c3d08b1d109a03544f680a910d6010c204818281ab14ec72440a99152261448e88e713da24f405582fd01520352063c50f07fa0e6c17782ed09ea0764142804503061aa409b409f8d4a07dc001801f0aea15c402083bd013e02f43378a830cde372c0a38dd6817b1c1c18d8005058217dc289869b008e13a200bc70706220ff400b87ff1acd027e35281f70006007c2ba85710ab2010423c82a3092a368406380bd013e140c31189a6818f0e6c46a82ed1c5e0a2c1498af2817b125404f853b1c92212c4298a65101e399c2c68e9d13dd027e4ef89f513da26ac71187ca80c702ac169401785720e6c09b4003808207dc00b81070d4a018c001850f013e15c42ba8da10e0e2ce42fa8045017a07cc005823d072a0ae419d835f025e1a6a05ec5750ae200440888009193a0efc27a829e813f07dc001850f0d4a018c00b804107822ce46d0400380c61a940838017064a01040fb88dd000615642b88575013e1c1c02d81b703d602f40088cf3072a0ae406382970d361abc358859b07d6352c1b083370312117c05780f50a6613d46cc40c78c660a3c19d8345038102f621380bd018d06de192805b013e002c1ca82b9047a0cec1a2835f036e2ff434d85d31b661644428884b102e29946dd83fb059502f6383811100120efc1ca82b906c20d0c147869b0d5e1ac427d83eb017a06220e0cdb30227100c36640c790061f543df87e90f8a21142ef83ca813f16244f4844310ba218458e880f1bd237d419a8a8e80071a940838017008207dc66b85c5036e000c007809f072e0e540f6819f067214d44028097019a144c27b409f8006004c0318325020e005c352805b0082027c38381f719ae14dc1de8de1021237c42ab8409084e12bc2508473091a1a642e98dd50eca36cc6008113018e0d6c1ac8391071e04a630e889d11b6244451040038d4a07dc00b8cd70b8a018c0208129072e0e5408c8247000600cc348841d0925000e0888003181504a60318107002e0c94352805b0082027c38381f719ae171470381b11bc200cc0848df10aae102420e800d0572333c2e986b10b360d140898dd4818f36cc4d8889d11b624444a880c71349044e6d985911802214458e85bd160e070c4a8409f8d4a018c6d04033806e00cc27f40638d4a005c02081f700c6143c0e08b39013e15c42ba83530252044c447409f89f233441cc859d013e37840078397019907060fb80630d4a041c02081c103a5089e2358e5283a7143c27b84f9082e104c04f82431b261ecc151412f836e2ff204fc969013e1fcc1ca81b280c71a940838017008207dc09780630ae215d41a981290226) (ReplayFast.packedGroup 6 0x5c6e180cf06ee03741d38397021e14bc1a08537068a18441348633033e075c066409f802e02ec2f780330d4a052426c809f0162220c00440b18162198c15140b196c2222a04fcdc300ca1a94042809f066e01fc0d9815701621aa428c85aa817700cc35280171b86019405d8085013e0cdc03f81b302c202c406885131589034601986a51b8608ec04f833700fe349c1bb87230a6e0d14308863301a1033606689ed1226255c4cc8e9105f21102068c9bb019b1c5c33f40bb81ba033a020c111017628da019c017006617a40668187001e004c56a8041010e195c38f801f0f3e17240eb81e3033a353c46e83bb01a21c1c35083d507a60f3c35d8341145214720d4c06717c9061e00b80330bd2010432b80310b9214d420f8742808300cc35280cd002e17a4020414788d2061a019c6a50066051c6d041878cc229220a3cbd9002d02ee3c68b408067033401980bb072e0e5400540bb8d4a368401986a5002e267406a404181ba0e5c4ce4033819a005c0208397072a03740198dee80831a940208da10067005c2f786a5019a02ec08781110672286c01940bb802e17bc35280cd0a6a14bc241846b0aae1f9409e81b300fe00ce01980ba80831a9406680170082037602d889b148a172a066c017019a17a40a3871f01b9051e06686a51c0e005c2f48147010e022432b801f0f3e172420f84a10106075c3b885e903ee2dfa0a3c0170bd2037606e81470e0e1a9470380170bd2033c01a81070b8a06c400681838572196434d40dd802e17a406e814795aa378c00540dd8d4a381c00b85e9019e00d408380dd07e60bcc29a86590212172c2ab8285090e1a7201ac035006e173a083c52b0a5e043c02d83f3006d037635285c5002e17a42e785c90cb23054123810f17ce0cfa066c01701ba1a947038107028e021c21184f709fe144c066831105da1abc0f18cd917fe17220a3c6a5020e36840a38016820f005c3528137020d046620f8a08820f2c4400b86a51c0e02a406788830bde046206ec01701ba041c3528e0719b2061c043842317b213dc27f81830a2603343578b0a830f005c06e86a51c0e33640838147030626745f38ce91bdd060e2e28e8f1aea0fd424185570e7a1bf20a3ce070152220c097c00d001600ca083ca370a5614bc0838423025e12ac6f88b0d0065041e51b852f0d4a042408781471bde06dc19d83f11d2a35d427b86af020d051e2978109021e14ac51b8c1308c600cc6a183f11d29037606e80170d4a04de5ec8da0825f022404386910a55037600b86a51c0e267409785ef01ba2f9c067833b1bde041c11e88c4825f1a9409740dd8d4a0372067ce070152220c006800b006e033a097cda11c0e005c05488830233003405d41078b9e1724149867281bb368470380170152304c05d85ef019e00dc06acbf50cc6002a067cd7117f502ee2128bfb0cc62b62045c5cb03c2067474f8d4080f317445fd819d1d3d016e2e78c150b9100c625584a70b91007e2e584af0b9d005e00180170de215945e2801f07560eb4018805b1a321e0c6d18c0280b7005c35280030aca1bc436d801f178a2d941d683ab1b4600346ff40178006005c06e8561003d005e3528003002e15842858beb09f2022c02d870900f233444d0873704060e5408340798ac213e40458c51012e151c5968d4b046e0cec1c9839505ce04640c284a10b55016e00180170ac2142c27c805b00f217d425b4079802e000c2b086a500f236847088dc28117043c0b08de080b7005c001856117d6102428584f9064a1a9462880970a6e2cb429a8237021e022c17380bb07320d7c544805b15de03541ab8296817714d40878da10e7204ba045c003002e15845f580970a6a043c2858c51165a08dc2a58537081213e43528ca1030e022c382835f0b5612d42668119019e0e94544833b068a02ec06aca890d7e214440b8b1d1922268c1e585b6817726ac4ef89f506da255c49e803b0a0e10d2045c003002e15845f580970a6a043c352808b148a183c6d0408b8d4a01e62b0812f1b41005e3528003002e01e404585630ace035405d8d7681ab0c943528d770402016c42486d7028d022e00b80030e121a94045851513421cdc0838397072a0a8c26485a301aa2cb2083cd4b1bc2381c09b833b021e042433683528117005c03c83250d4a000c045805b020e051c66f81370dae0e5c4244147951226f40c182ea826f052475d4107802e1a940018da1020e04dc1cb81468117005c35280030402022c1cb8da1026f041c09b408b8006005c352820106363784084808b1a9601ac15d8cb2811705246d0407980061c241c9831115d20bb404580790ac6159c73b407986220e4c0018709073e01e40c285170e6e352c1f3408b85160a141a183eb030a022a03cc3110726000c3848de1073e2ec433d81850a3218140d480f8802f000c60c8705002e158c2b381c100f214542fa84d50d762e3c0f58215064203b40df8ad3165901e60e08003002e159c2b1855918320c9435281d3042e2a2402d83c90dae01e20e9c1c10006005c2b3856318321c141cc80471092074c2fb86a503a9070600180170ac6306438281c10a2a17d426a86bb1aa62e3a0e0c003002e158c2b380cf0ab2306435282170dae26ec57786a513762a246aa827110ba1b340c1c3351369033e1b08182802f306419286a50006)) (q (ReplayFast.packedGroup 6 0x2bdc42a8731078a0a6406782b314c5033e06784a10d0e1a721a1c9ff047b00bc03c823d048e246a067c4230842033c25d433f84aa30bc5cc41b7895606da19cc4a7036e1b6a103cb7b01820cd4531820717be109a173c2e70dbd0cde67789da866b030461f42e78d82081a135cd8305ce28f2097c16102ba09ac531409d801204ba020c9b9005e01e4020809d025d0c8631d8680860306740f342f39b06197c1d8891685d71b6c173c6c11a4d08561758214848f0b9c25d83ad1902091a175c66508d2284429a85c50212365a054c2d70752334c0548b6a85cf19942348eb30476184a165c78b033207ba05ec02f00f202f425d409d813a043c0098b52854730c41d480610ce10a7629c8af8847b1ba45c68a3e803f075c00f41b78d8214aa0d9c9eb0bc625520c3c9eb01d317844d440e787f626a2017c079005e005c69487e5005e005c335807916d2290c6d0402f80f206dc01783a10dee1b9433389fe805f06dc03c829d075e265c0db89d313e214ec03c829d0756260c54b88550e62212c3de88510f5a0d244dc837712da0cbc18080fb12761f9429a83ab13060a4414a8997010a02245a9823d0366298c27b802f1086039c074818712a90a7636f86e50cba1c4a146c145127506de4dc828d00f206dc48d42278022089a14bc409168d0a3633387e5173106de53981b6844f104c24d41b78cba1a1c3748b730cba1ba437041b3802217441f9842e80f315e42bb81b7001606cc0048037044e005c3ff8ad10fd201e45fc422796de06de14b8a85036e005c33385770ae6079456d85cb0bde089c21241b7852e2a1400b829f051a21a437386f3160a17fc2b981b719da262c14e8961136e25241a488b0836f0a5c5428017053e0a3443486e70de617fc4cc898512de255c1bc82ff051a2c1400b88690dce27b414f86f30bfe06da14fc5f1026d0a3600b86670af215dc2b98291051a037456886170bde33c214bc28f0cba2a1400b8b050dde17a45b9428f9622246a144c1db1a5509c6265869884d708f429a4247875a1b9211ec4a707e62d4a11bc31917c508ce4f6834f1301085e17d896c842b2dec25d42039826080a103cc130a5e109c0ad8a62840714ac520852e83e70afc31a41ed87ce0dcc1f5410d821a2d4a0f5c2bb07c6081c13541e1857a1a720efc12708de2d4c0338c8e83ab19546d041d382e60f1a09cc6690271070632a8a42836f26644ab8773130906ce2bb8579001906c61ab80c6830f30bc1d9889b190d060e4ca8623133105b63778da082930b843d48ab4828f15dc57140798bd201e209bc663153d048e0ee831502330d745c441138cc6185a045c033011615e405ec3ad1bc5027608783ad0231022e0198017013a17a4377816d1a3201e632a8d40806b1eb44644033806602f42b3801700f217a401a85750e1a059408780851a12022c3268e891951022e00b8079017a00cc2b38575021e05942f4809f0d4a156408c808b01ae18cc1a289bd022626ea08cc085029102f600b803300f217a404f80bd01b32b5400540bd806a005c03c85e90e0e00cc04f805b0232160c20d80bd084203740c380d90245046604f81830016046203cc033013a15d401a816500f21a942ac80d71d760d1423182a10c1e14dc31989bb137a2ccc3664079806602740b2810f0aea021401a8017029202140438673002601e45a5808a813b005c58886a511062f6415140358066005c04e85e90d4a027c01a801315aa002c2b3810f02ca035c7448be703522c2201ac017006602742f4809f0d4a051c3268c5f1a46365c084813703622d8401a413781ba04dc6a04147802e00cc04e8147010a043c0b28148828f17a404f80dd028e00d400480d9817603620a3c5e9013e004400681b30cb2041c14f409f895a12c42e4409d8d4a00cc04e809f021e05947448da0813f005c04f809d1c3a002a04ec017013e00cc0a38da111060a8c08781b100fe11ac307809d0b86224a0d9c5831aea016a0a3c147013e00cc00b8da10366160c02d80dd0fe635d20d9cda1028e005c019810f02ca06c401a846b05422f9c19e41b182c6059455e41878b06357402d414986fe0d0a0a3c017013e00cc2b3805b01ba04646d081378cc6090430b80d908d600da08cc5671972002401a410785120a142e540bb85160a3c2e5409f8d4a005c04f81471b41027e00b8033095a12c42e48bd90ae2158c0448087013a046444b84a90b8a2f9c1238c0a806700cc00b809f017617a4382865715410356076804481a3108c5f540cd8cf61c2428a84530856011205dc6a5002e04dc04fc033002e027c2f480bb019a004c56a800b019f043c5a940cd802e00cc04f80bb0e0a17a40208035020e07cc2a380cd1a960afc068800d072e29845c940cd8066005c04f85e90176010401a81f3019a03441798b6d07e6228c06740d18bd2021411980dd0675033e0668017013e17a401980bb0082041c29b80b10d4a172402d85cf0c661964087833d06ee0e9c0f38399137626f438b86cf06ae21743fc8d58819b005c04f85e9006602ec02081070a6e00d40f980b10d4a1c141a282670d3618cc32c800d021e37841bb89bb0e2e26f205dc64d1bb501e6009800f010a0e5c3398078816335d45f5409f962200cc00b809f016217bc35280bb0d521abc55d815701a902ee05480d48163027c12180330d4a) (ReplayFast.packedGroup 6 0x51a08cc119062a27ca08cc1dd0bda0462227c0131845110e3288653002911061828870887b055c0aa82f48877288c30844398cc22f82217c6db0dba2dd40b2801488570e945af43bb86820cec0ae83ba84c32ec4130442984860d021d0c3a307420052212c3d11ab5097e0d7825f1c99107e210841389ee15a41afc4fb06be13da02dc09f00b5104633086630029020e1cb8014810313fc27c841b0a4101fe03f808301020052203c64d0d3a11fc307440389a61a621f8c64d0d350f562f68b9087a7352c1cb83e8879707742f686288793256438d893e878f06ac17d8b2714ce32d21e0c31d0a261aea1d9c6590cae00521d8c5e312ad06360218c4101862c5c0ac818c875f15f42bd801485c700ac01682e311750eb618c8aa287571c2435d439f931a30144a543919562192424c85be84bf097c10e40378aa61b1a00ac0090975003638186c680170b043858aae8013002c0068009006e0054352862319550dfe034818a86e717dc53a4037806e005c48440378016003400480370ffe17a42e7436d8a2a0db20e0c38305f207021b6c5f511a104fe09f855486c314ec4fa435f89ea058c02d435d8a1e106c2f784f7013e016c0b184fa86a7188c4e443499a76173a1a1c7ef18aa03046b1433f8e121454215433987de1eba195c9bd060700bc4d742f386820cec0ae8cbc85d731a44368e3a85cf2724165c61d13850ace1fd89aa8547134c0c5429d92c60e0c4c6428d90da0b7a143c107156509ae2b68aaa81bf1d8c06f42618f0e19f419e4255868e31ec57d424b970a38ec367409d813a27ca10ac625145d02763fc823d042a275c04e81ab034e06b44ac85f7124223ac45689bd0e2a272c0308513127e02ac5ad853d0539027621687a1102e292c2e98a9d12b226f44e5808b00c2261c289893f00c60d3c04e4215847a10b440b8215133608044ac81ab153a292a123c623013908f63528dd2842b08541ab809c842b0ef43d08215073222f44ac42158f422cba103c017139507ae2058a0483c332644e441d598820bc4177856d0ad2226a0e0c357060504be2f8812281df088410f82bb036902be0218319025e0b046c4878b0ffe05ec0e0806504c209a40f583ed1662058407780af1a7207542e3843b03c10756227868d17e1070602182c1063236243c581d7036906de18c8043059608820b6c9c9029f188c4e241478afe00bc2c1413983022f4a012c02f004904be0ed82b5044104860448085056a088444d83e2818f0b0c14182870675018603086bb0d4a27d406387050cfd031e03080170066261c35289f5024625c435d80c7000a19fa063c9f5069e275c29d8b3d10a21e84478893f10aa1cc44cd870f018e2bec56b89bd014e05a438f80f3018235a2030c3150636272c18f80611379027635289f480c325c44cd893f0066261c1a381f50f3a285452b80b3158a1a942af405986ae0e0c57b8125196e2152017c02f00b2159400b856f0d4a07046d0405980b22ddc04e802f0aca01645ae80610db61b7c33384bb075a150a04ec02f0dd61b8a03cc8cd0d35018601785650ece018404e816102ba2b1453185350a12025a02cc059024227ac68c80788243279403c80590cf237240a3802f0aca311203cc079005e159425d8059024204bc3b3412180f212ec02c8b8d0a8601e425d8059024227c44f2802f0aca1b6c32a861a824300bc2b286df0a92349a054c7910fd6048203cc02f0aca01644dc80619bfa1d9a02cc02f0dea1bac4ff404182f61d02017c04100f2005c030865f0db61bcc6c18059011600bc09c8a6f08e202a429784f9029e1ad42e540a98082022c0178079002e01846c1865f0db61bcc02c8139076602a42f785cb0496053e2e2829b0c2104e65ec82f28153010403c801700c2197c0458d8311ea00bc054842515a2172450e819d0c21033e3d088fe8153022c00b81470de604e2030c04100b2005c03c806103aa1b6a030c05902da010202cc6a5008300bc4dc89d30082260c02c89f10a7601845bb84bb0152298c06580c1019e25b2054c0a900c2274c02c89f10a7601044c189b9005e01e425d814f01960ec41a78207127602ac56f8054829f25b40208983005e12ec054806113a601644f8853b137201e410380cf92760d3c17e80bd81560152054c06113a601644f8853b0082260c4dc80791b06197c211837718b2265c54b834910961ef464f406193ca36dc02cc0411306274c4dc807900c213444f5805919a619942348a9306ee30740a780fb132e102420b8613068e26a4112832b168d0166030804113a626e401780790976016417983b1173218cc0658a6308122774408899709a2260c4fb80a9066a24ec5c582ef03720bdc1a380ab149e16ea054c3b105cd016625d898312da016453180c102c224ec5a18a13132d01664b6898300b2265c1bc84090152277425d84d113d627dc05e86330b6e209c3f18b4713520cd414640bd89760bac5cc40a984d612ea030c0411306274c4dc807900c209545cc86db06ee1bb44cb833f0152298c061828c8153095419c406180f226e401784bb025e018448d4041937200bc03c80411862033c4f880a913ca02f432d861a819f0ea436f8c31048e06dc61884bb054635845c54041805e01e411e821513a608f44f8853b12da26e4017807906861bdc4cb80410cb62e641bb8dbf1b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1dfa26cc8510d7d134614a8e0c89831b242b5832a89771de43cc410d8d7a04346d844a7870e2eea24ec56d17e5043608682e6892b301c35f449380ce134c2448752821b043400b4479821a3752209c08b0069043635e8db1021a11e401a410d8826353435e8db111da0c942f48c110a1604341734487872e2f4223dc4ad094e14aa23cc08b05cd113e09e8556886315d42b8801488271af42098db0883f1a6c252867688271af417384130b0e00bc02944138d7a00c417343fd805e022c018805300690e76189839c875b13ec27b80c100b50eae24384d687430ecc34e439d81862a1a138c39b073a0052008c5eb04e1003e008815b001d0046737815b00210e4601a89828717069c2d943398c9a08ce31480790535078e0c2870b075906c61d083af0dbd0496570841b08f2283206cc41b0671034626a870b050e0ecc3cf407d86220eaa01acae519da03641c8807d125203444b986a5130a00d41198af70716250a068c39112b608744bb407d81b225cc06886a5130a0e442f4803500fa1c1435d812512b60c544a0880915ed049606c897301561a944c280350361036606883910bd21c1c00286bb12860c74188892912b60f1c4ba835d12ed0346068850f12ed0346068851312ed0346068850b12ed0346494897500fa25cc1c885e901561c1c352898501a21fec519861d12fe19345c88cb51285034601a8b5a80fb25ec352807d130900d601a85870b2500d61c880350bd22ca201ac97b0a6e0e4444088fb117e25dc285856b0d4a107c4c3898512f2158456280d101660e8c4b980d912b60bac17c8035024903661c880c90196078c06c85cb1aca35f21d1c5610a161c2473985a68723005c4bc438b90a2260c3d689790be200bc0188987079618a44ad81b910450d860d3803e84eb127413a874882cb0c5c10e8513018630d400b84fb188212b40b28580831b0c4c288818c86731424209425585f20952146c2d705190c860098338822b1a942184061805e0182082c5d5064101fe082807e8217042c03f40c9819201fa088c11100fd00460088114801f003c08a42ff83b624e216ac8a111be24544f689ef03b624e44b58bcb06a22652004c6f30a620b54672857d00110b5637985310db61b7c33283a300110a261b089d6826f04dc14442c591aa21dc03f42ad89f213fc284842685130054330879e83ab030c18e81d483b700cc0ed41518bb2070c3c287ab1042216c0fd8151121e0e44156423385fe08ca124c2ff03560882019c033136d08ce1ab8b36806700cc01789c4806708cc12489ef006639c2132caf5059909262f881df0cf62742019c033138908ce10e896b13de144c4ca86a506f627b2110c12506ae2f3a10ec3170a2631044fc822111aa0872110c51313f2108c620816507f908766ba84f5076d08460b280dc83bf08440ef85f103b508464e28205802e068c5888bd9053e00520efc587127202ac35289ed1d06077c02389c5002e00cc1198e4710a201543d082fd00c625ac0d0838a83bf02c40edc017138906d63838b90833f06d40348634817f1384493830712b900c600b80310512005c2f880bf002a2c44352871f1c4d02fe00f81a30d4a389a018c031003e005c01780330d4a18cc5888399076602fc0cf81a38a26030416a419f9b66092c42d884d0a5a26ea05fc31f017e2a1a086c561083e2b1406881de8063007c35280310a2600146d040b188f62b82018c6a5003e368400b85f10cf60c7c01780330e0e0b04671870d0a5614bc56b8a55025a00540ae83ac803f005c2f886a5005e2c4400f831b0e0e0b0456b803101620cfc3868ce30a5e14ac5cb8a5507d6057400a40b1800a080428e4031802e2b5c09782c10e0e0c6c00285f10a16143c38f8ce3008e005434d83730aea171c6f8852e803f2c4400b810d03b6007c60d85cd0aea0eca00fc017021a04bc58885f1003e0adc018801f008e068c1088b11056e00bc01982bd0492076c0cf401f808e076c00b810d025e2c442f88221043a02c4009801f01b215d401780330d66077c27c40b1802e06d403482050a16158456280b101a21f4a102c2f7005e00cc17586a50abe32c42968635092a213435c8a7e83b7005c086812f162217c40eb81db0061068e00b810d025e2c442f882b70346087c0eb8031802e00bc01986a500621c7c6ba801514f60d7c05985010a1632c429688510eba187463141a3962200bc0198017021a04bc17585f10d4a081469586330d1e1aec285855f1962068c296410d802e17c401780330d4a043402382c5062a07741c58aed089e09940da42c585d626f44dd898b09b60d5c0fa87a1136a0b144bb410d8d4a043458880170be200bc01984930a2a1c1426a86bb025e12ec31983b30496159c4dd885b0b46213429b8e7e8977172c10486a089273044658410d802e17c401780610a2a157a018c00f021a00546ae809f006104362ba810c806300c4249410d8022021c086405f87da0f940ab805e80b30c1402c44b7857e098c28f44b3933224f44b789d514262612223c9311382267c4b18447129512a60eb8a58826b266409a898e89431544443449b92c6267c4a583c7126112664c6837d12f10296052807e892b25742ee895a891b0e246b9447b8a1e17bc20d8c1b08f312c41af4473830a1c2c1f64471830a119628b85ac86930d242e444518962) (ReplayFast.packedGroup 6 0x2472030c2730551007600e89bd0a16018411e401d847a0074030c09f0bee01844e5401d803a143c195401d837e1a94023801d13ea027c33f804986361c1c16085f706e6088c0cc819e803b02744cd400b823200cc4f9884d0066002c1a786bf08fa060c12d801d03161dd4471899706fa3a643fe8193023e285a005c00b03061dd4426834f0d7e048c0248e99032601ca024c183003a21341a786bf08fa096c0c5800b02461c943dc803301a60ef4565838900920c2c58041238066188c4f5877515960d3c35e8325022e150408f876113a60cbc17b870b030a0ddc0f640738306213412d834f0d7e11f40c5801d0e8a1e54392876b0eea187413c80ff00e6052c091400b8c4600cc4f5884d0066002c20789d2801700cc1a7800b12762b2c0e8400b806624ec0bb820312aa002c4b682fd040d002e385830d0015081e019893b1596139a0bbc1830066271c0bb8c8a8407080c01989c7004a2f640864203899a1c2c0198acb069e24ec0e88a2712a9002e160827107d605fc0058015008e0b720c1cacb069e0b4c42684e50d7d048e1278e98823300bc01989c6820f238c4528a0481371a6434d85cb0b92133426a81070136079a019c1190066272c08c884d0d7a1304123411980662b2c1a7802f013e005c2f880610cfe00bc04f8031053e17c40c181190c9a317c4b8847b11e235a449f82a10406146c23584ee8067048c019884d0c460844383884d0246188c10382118d7a3a0c59e4207869e2b2c1088017109a188c1038123069e1af41928591026b19341198610824700cc3848211002e2b2c1a781350c46081c33d86bb0a1624bc56581350e120d3c10386bb0a16145427181d11292048c100896a840f17a42f882ff03a2254a09ac2f706360c7413440338422005c1038acb109a0d3c35e8325026a188c4ca85e90e0a095435d82f7059e23040558945006624aa12ac50b13150846103898d109a084412a4269869e0b3c4608c428423084456582690cf617a40a74269869e24c427181d112c604bc4a542558d7a091e0f08b3c8423270410386c9109a0d3c31189af131a2714108894b000a007c59e4211959620540d585d918ae0b4a103c77506fa3a641128207021a0ef4565884d069e103c0fa821109c2005a108cacb073e26fc1cc8930840f213457b8acb069e139416783070c460bfa0edc6231229062e4268b3d159614ec48589071232005c0c580a7015623bc28c8acb006623cc4608c0505ee0bec47e88f718ee2ebc03e40338732188c019418b802e02441a782cf05a6062c47781ab11e617c4097867b11ee095447e418b802e0c2427188f3025e23da0c1c02f047a00bc0c18971013e14dc2fb8061031606fe28989bc831700bc35289f5011624fc05582fd01d9060e017809f02fb04bc00b41778bda0092050c7f70141058e4a5817712f1035600980d4827709a409d806a82c3194c30882351b2d04fe14e86ce827b243c32583851785027e103809f06ba0caa04ec6a513ea0a241ab84d9013a26b204fc09f0d4a0a244fa89ad1396022c01a8b3d013a2142076c035069e0152068c5df1586332a04fc24713de1a944fa809f135a256410385e9153a06ac1958a4b103a1e9c1e4821d0cf625c4482899a819b05fc1e9409f813e1c144f786fb1add027e04f85f50479027e06689e10a2a027c33d807d01d9033611e80458bde145407284d51672033402280d1082a115455b88e081db24fc022897112b21a946e9836d0812329206ac6110c2a12ac236409f813e12d428a80e509821a9406a80ed024a335404589c501e31a946a340ed8d4a005c1ad80ab0306053c4f6895709d20ec41538685088220e206ac0e509821a9428a86bb062e076c14380e50a2a1aec18b84c10d4a027c26780ed0116035409f8da10992220c00a817d14a6057c10881631d120984078843f0691035626080e50a2a1aec18b80ed01161a9404f84c9099e03540df80bb002a05f45298555027a04cc19e816101e210fc2e7819d069103b63528cd481ab0cec17983bb0522172a062c33b074e0e9400a409f8a2a1aec0c5809f0b560354190409f8316145435d80e509820dfc02280ed0b5a354c1f786a5013e022c01a80c51ba5027e04f813f037d0fbe35280e509820fbc2b18569135d0fbe26d8017027e155406b8133077e00521bfc5150643115422983ef0809062e28a86bb01ca13040c58455089601146a980ed03b616b42d585510a8e12b40d481bf050f188c5dc41bf8982039428a81251ba6161406280d70069062e03385150d76039424484811b1a168c3a980ed02fa12f400a86a50801039624985150bea1c1435d84d501ca06fc2d180ed02fa12f43f0801481cb062c28a85f50e0a1aec2498317156e0c841f7801706da039427d89ae8317124c28a85f50e0a1aec26a86a51146297407685ad0b5612b41bf84f3050e00542b3818a89e717d438284d50a2a1aec2498a5d01da16b41bf86a5002e062e2aa80650315124e26a87050bea1454022836d08aa0fbc249840489e31b7467d86da81bb172421184f90dca058406e416b870e05ac55a44e99986277a271c34f11e1007e28585131932104c001cc99000614dc00f84e2886317c414f864d0e3e10c41018014803f17c456b871f003e10c400a864d0405138e35e8b1e89c31934308441380a6104a26dc035018a)) (q (ReplayFast.packedGroup 6 0x1afc42887f916b626bc4cf8b55067e1bcc3838090817b1a9405e89c882ef02ac4c6830706ae30f20b0c3f3083a37ca006c887001902164438daa8027021c0428427002607ba0acc1c314622a9c1bb83310039054617480a482971c7c1d98cfd0029052610b8954827f05cc0b781378b4a01e2083c35503a5028605180788133026403c404b8096041a014c04b00520282099c04b005209d2097c02902a104a602580290491049e025802904410166014804b00b104960258214824700a402581ea823300a402581c0820300a402582a481e7012c5db40f1809620d2076c04b0052286206fc0290096191206ec04b005234fa06cc04b140d02fe0258029183d00060148000817700a438c40b180521c72051c0290e29027e014804b14050276014804b0e99026602580290e910256014804b0e4d01de014804b00ed024e0258724811f012c3a240578096015a03fc04b143d01e60258af880e70c7407a40558c3a0acc2d940518d3e2dc4161404f8be604da026c17b018203ca024c395176900b62b4856d002900a601488e2805717cc20d8511075900a6465804f11ae00a4352800308f2239a014c8b7009e235c1ae88c70bca00a4459830917021e1440a8cb48053013c46b804906ba231c01680290056087428988bb00a222dc17d804c80a317c420c404d8bca06ac04c40498d4a1aac473804f11ae00ac02488df0dde1c1c47588c3119e013445b812f006222ec21885371625013602788d70bd201342f28125118d013638388c3009a00b401481ff00fe1e12026c7050df60132027c8e30b6a005c467404d80a2239a024c62311cd00ce121823b02160404230806a804b1c04019802500921b1c027860f0c2a110c625887b009a121c25b8543024e29f2027cc4b0e0200cc01280490d8e21ec2a78cdf02c2013429182bf002a29842438a7d0a8500ce38080330c9a183c02486c70906312c5ec887b0a92135c1a540258d4a1c0402486c7189600942a6887b0a9207ca026c7010d4a0094660887a806719340194049910e312c2a6819080671c042f58b9100f1000e00185f1006619340da40339832000c35285f100660f04383820502d900ce2f880b1000604bc352804d003a0a7c023803308121084211801500920154045857500e6023c02786330b96075c72085350a5e0294231844e809f013c3528035012225bc4ea89ab141e29a45a340918c46013a047c04d000617c40588047009200cc211829f002a007409780550aea1a94045803508420c6c2ce8d110a5e075c29b8d2b043e18cc0d08091069e023c39989268123388c538827c811f2cf41a788510f42018a039c17f00e50126100804880e7142c3848aba80ab1a940b640338be21a94097829f148e317c2e48661002a00cc0b6404f83be2742019ca7b0aea167453b8d1080071a94026812f053e17c40198c5f0b920b543308015009e0d7c285851306a6000c2ba8cd91125013e2f88033025e01343528c5f00e500ce352804d025e00742f8804f017e01540398629037200cc04589ae806700d417589bb009600cc3d5890d05c6257443e8351124d01ce6a382d480ab013c14f85f10842108c0588015008e01cc001856d0a1609ac688815503ae2aec3568d56800704bc02686a505aa17c40588047017e0a7c1a9808b00aa12cc72f81d704be000c13282c70891015668880bf011639042598e5f014a000c053805480e70a7c00a812f0d4a01342f8864d0c52075c688826b00e6022c2ba84311c820ed46ca80a30aad01ce3528d1104d6193405880bf03c2272403984f90d56343430740738d4a33ec0af80a5014e0984076404f825e013414f85f1063e01cc2e581b903ae013c1cc808f1aba144c0d180c109f2056407b820b0c1e101c697408f8d4a00744dd898b00fe1eac411896080ff21340198af7006a022c64c404f8d4a0b54078804f1ab901ce352801d0c66193433082d5002a013c039885b06a6022c01a8033137501ce09f808b0495013e352851301821aec135870e809b17c414f83030cbe0ebc51e86ab01b9012e48c804f1206013448c804b11e601cc485850b025e23dc04e891d0d92024403f8537120e2b1404580b307460bac47e82f9029101fe48c804b11e617c4039890b025e23dc04e891d011e0364477807f1201023e48c804b11e60e640ed407f811e024405582fd0a0e037c6a84073809a027448e86c91232161c29d80730126144c287880b11de24043fc8d5080e7027448e8919009623cc03988fd000a076a039c04d013a247402588f31232024409788f707060be41ab853b0929013648c804d1242246402588f30be2076c377865509e101c61608319182d01be03f806a80db1c2c252404b9232012c027c017120d012e48c804b009b1a9448e404b809a01c4027806f009601b40398128812714044858095003e240a039c09d123a076c04f84e1013a247403981f10c5202ec0dc819d03ce024c09188fd06ae0462091c09d123a01cc31481b901261e140c588fb072635b448c808b06221c1c574811f979a003a08cc7890fa20c141e6409f89c2098c0398629053624640458906812706ac049808f03f207f418283090bca23f448c88ef1672240204ec6a5123101e632686110c1e1a6c34c80790506127c23f82c3002a221c03586c7026628d419c4073923217a435289150c46) (ReplayFast.packedGroup 6 0x6760018d9e8333000c6f34193800637aa0c8c0030f69062e00183228307000c4aa417d8006274a0bbc003114905b6001899682d7000c3884165800627920b1c00313d5056e00186a682b3000c4d44153800614820a8c0031275053e00189dc829b000c2fe413d8006180a09cc00313ed04d65608052825f000c6e0410d821a049a094c0031371022e0458610824f000c4f8407580ea03fa017c02f0009047e005885a8237102421a410b8ab60fe2062cd170c2a18441dd84ab018903ae0618c4109fe10845be8c3505ea0edc07581510216226207bc41700290396051812481ab077421c8271184d027667285310361026e113821281231c2c5e4800c811700cc307406f8e1601bc443855109a616a41ee869e80df01bc269870b11f2003434a859e80df1c2c0454033848208ec019801508ba119c0374083872a020a045c9cd0d8d001600289c680fb0b04239403f868e1f3c3e687a10eea0b3c1968de504f6053408d803e80ef1e5c155401d803a27ca00bc96d0007005c00140739502210a02ac0770f3500d603482a280631844682869e802f00c4002808b002e00d4260801d0c4639c408687050bd204d2018c031000901261c1820c806b026c01a8004807f03fc3a5809e806b022c01a801701220ff2001c6a5000626ec1ae80d48063012400b400782160cf2001c09d000e000c4d5801702fa255c74885e50062279c02a881d0f4e26ec10e871b127900c604e800302fa255c748808b006a005c4fa80311332386c1828347179e1f043e7832d1416089427089ec806300c401f80030622005c35789bb0ac212745ec84f704e22264176403f800610cc03e4031813a000c0be84128007000c07285131375000e04e80d5007e255c0018031000d00fe072896f056626ac0f885e511ba06ac17d809d13ea00fc2d989c90f56207404587a7006a0b446028c25014e2664059807281cb03544b7893d13560f1c4ab8049013a001a06ac09d002e001a068c0df00f1033662089f90ab210243b786cc818f0a2c180409d805e272204dc02f00090246001805280a302b40504049800600c2022c841086d00ee21384af0c1d007e18c8138801f1d5c04e400982a6056c07b4005981a053c35282e7000a252c004898d060a06ac35289c9000e1bbc26089bf0c9e1e0c36e800f006a10bc1d484a312c61a6448285e90f3a270450a8158801f0c146534009935e1a944e4800700120b2a003c00f003a00144a5889118962724003898d093206ac1828126800f00ec4e2801f137e00144a58007138205b402287a3133e28cc65a4007801e00d401d8c4b13920d3c002894b077a271400f89bf003a03344b18311000e267c58d8309126214640ea89ae807719e4007801d000a058a007c01f137e007400286a5139205dc02480910252188c4e28705001e0e9c1d28443002a133455c8050801f024400f89bf0d4a272400e80050c4627143828129009206a40bb809b031600ec035823b0f0e184406a800f0ca621fa01dc6a513920074048898d02ee00144a5801f137e188c4e28705009204a404d818b138204f4316862f01ca267c18281ab1122045c098807f1d1210ac0f482ed062e24c401d836f0f9e05ac04f840b07f6141c068409b84ce07dc1ba81310855024635289c9029e01246a5801f137e1c241de834502ee1a944e4801d000a252c33c809101360f64063840317ea17a44e080cd057207a412e8962819b06ac17d82cd159618bc09740c78e121a2c35d850b135d026e26981650e1200144a581ab1ba2062c35184430bea05fc59f83eb063a111a048c397072a0f3c22180cc8093007435289c9018e04a40bb809b0092024204dc01d0d4a27240638129003e26fc0c1870502ee110c326839702fe27041f48299023d02460028183003a1a944e480c70252007c4df8705019a0a6408f89c10bd2024404d411f800a252c063896305f6007c4df818302ca06ac0e181fb007e1e12066cdd1099a134c0668014818f007c4df81830e0a00140bb811f018e0e9c1d28443002a13346918050818f1c145ce833b067a08ec12080c7031607a417a815b08862a6400a418b8bd20fc208fc31115d20e4c08f8d6c82ef1a94173416d800a252c0d585e90cf61c6c4984165800a252c2f285d9133e01144e04129931a00144a5889112c60a740944119894e30ac1c0401f9896007a02cc29705b5007e4d78587003e27240f0801d12c600144a5889103560bec02c8265131a0d640b68679012227042ec803f025d0246383800506ba17a41e0849a803f161c002894b135e1a944e481e102ca24c40bc8177133e0c4428781a5029d0016625809103c2130400e89c91122188c4e285f70e0a0e6449880ab135e007c00286bb131a0c5408c41838316271208cc11912c5024604889310306312c0b682510a2626ba0c1cc4b1392062c4e28707131a1bbc00e81831382024449889af0a2608740c8418383162714383898d189627240c189bf1122064c4cf85030bae18bc31683fb15ee214440b87f91496069c076419383162714377801d18961c1c4e48183012224c428d89af131a06340c8c37b12c5062e625835283071a940488931073205b205ec64b0d9d024635289c902ee02441a2834f006a0c6c4e4810d0c4627142fb82c10e0e2e441f283970885024635289c902ee02ac05e82fd12c6))) (q (q (ReplayFast.packedGroup 6 0x30c7148074802305dc0a8801102da02640cf40118e020d8c0088159019605e40c1405f851e04340008391005e00740b286210c3e05f402f87cf10ba018c0464099813201d402b875b016f2b2c047409995ae0e940f2818b05d902360b681770d9e2aa404686330c8e026403c80271d51023625380df0d9d018e04681770e020d8c049853700c600440ac80e70196060c62381791026206c0a88a1514d6324c0768017029206ec16f401198aa00441d98083015b043c19e4063812607e40f6806b057e0d8c38081a103560ac40c18075019604fc5ea8a610765017e04686210c3e18640bb87a100c60544055808f02da1c041b1809303f207b403582bf00bd023e055830718e6008601080a080c7205c046801d02fa05dc1a1815900c614dc29e80790126023c1ce8cb50305024e3808eaa811f1e8409784e50042028a031c0e702b2034c3d687f9102e05f40bb80ed09da069c0568c470126023c0c187590f360e7400b80630556032c0b6812f1192046405b40cb8e020d8c09f872b0d8e195c1d5408d82fa068c281834302b1017e29b87a10ff213b461d80e705ee0d0c02f40638452069c0e2875080af05f40a880810166130a000c165005e0074147810d0c42187c0be817700c61564094855d0ab6033c065808d0f42034408a809f0456000402b80930fda1dac23a80ff040220c2000c34d154a0cb40d387c3000220bc3f68474822b1e8403f8aa5034e02ea068c7a10c8e03f2046c16502ee1f04416808d065a05041a680d0811b02340b240cb8712032c00b40cf825205f400e855b0aba15640b2814f0006033c380812b10ba2b1c1c48017022a014a0a0c3330c1603ec22b81d08257059400e8003019e053c3d08b1d01fa09b448781830582107c2e985f90c8616dc0ac8017081205bc0a984f681fb05dc04f804b00fe069c55240cf82da2d141be834710b61dd4196808d845608b4025406382ca0434147802f00c6023203ac1eb03be0052031c0cf003a018c03a81290c66188430f80cb151605dc09b813f030606ac62a8aa502b2039c03c85e502f2028c2d9815110260c3c06182d90e8d01d603180cf003a188430f81770252032c07e86d5034e217442d87a10eea20ac552833300ae024c3f6876b00ea11d2065c37d02da0ddc08a8183186e05440bc81590bd6052c0f580cb0101018e067801d045a0504193832902520df40b68377022a060c0d58c370c42187c0be817702a202ac03180a30f4201e429e8171025505061168609019e0074310861f01f904de0be816d028a30140a8839d030503f60be81770daa028c42e812900f21fe43d0853d154a16c40d580ed03060e740d140cf8b6a0074310861f02ee005c1c480cf026e08ac30486d50176028c42e885b0eaa1df403c87a10f5a1dd41a68c75170e23c417d80fd039e02dc1724137819e005c1c4817701ba04dc36a8633027e060c0d580a1069a297c552413790b61dd4051832d069a01e206ec01707120c940b681b11521033e00b8389064a05dc11681a701ba04dc09f816d15220d1c067885c827f1c041ea4137802e060c0a481bb11b20b7a06ec63307661b540a0885d10b61e843ba8aa5026e0cca046c165051e00bc00e814f0006023400b848d10b61dd442e8b1d0f420e2443186210c3e05dc683818301ba028c00d8079069a2a945c388f1065a16bc07e8151045634dc2db81b90246056403881fe81bb08b40d381c90e9d023608681650c4200bc00e861f051e000c0a7808d077a0b5c0bb817d0c42187c09480dd003602ec05187b70fae01e429e813f0306045436a885d0ff21e845528c750b620c2c28284ec827f14f409485d903562a943d1879d0f4a28cc4128a65101e332c52585b90b6e1b5426f81b9081a0ddc2488d7b0b1e05c40a840dd845a069c06e81830bb206f42c5874f1051037611687010582045436a885d10b61d443ba882b0372182c22b80dc822b0c34160870106ee04541f58067198a0bbc065818881bb0c34199832d01f60d1400281bf00bd02360bb816502fa0074001832502da3254029837d068e20cc42d8861028a04fc0948775101e05440c6832d02b208ac1168503011a02c406e42018eda0cca0ffc12f059d05be2eb81290b7206e40df409982e605bc04c4027825e0644013818283fb105c27f41c7881a1f5c3ec80bb038e0252030c061055d0586210816081172fd404540058a6600120fdc52f00090446088800483f3153c00241f78a4e0012081c103000907ce292800482130424002410f821e00120f7c45f000907b62a6800483d715d400241e98ac200120f3c54900090786234800483bf15c400241dd88b600120edc46b000907662318004810b19e409c405180d2021200dc01b00a102be2f980ae83af0e6c68140118cae00420eac5091a4100ce121803282af055c21241d38a5600120e8c53500090706455802d03b206fe061831305e106d60b1817d029e1cbc0ac4195803a053c31c8177003202ec3cc87d7081a124441e4143825e0e440be816d002e2e0c1a38b2110b6218c3ba873103320cb408383c5049a06540a141b382c600740a7891307122d5a0d8c3471c71000e0018cbe80e7000c0394149800605220d4c0030365020600180808097000c02541a580061da20c3c003030d068e0018e2481cf000c07340e9800603a20cfc0031455) (ReplayFast.packedGroup 6 0xd8c01bc04305ee17cc007819b0c2a0a6c10f40298e0600dc2508471099e221a011c19d0052008c0be812f0292017c01b836306d2221c250800f01360764699800503a6057c05c4023805e00740b18029033a008c01c812f029207e40f6806b0576221c29b805f05ee026c022839100aa08d400a817b0d820fb202ac1590a06005c0a4812f00a218440d0863301d2039c507885d102e1fe462b84ec808b08ec349808303ee369a011c5870052067402f8149025e0bdc14780070136008c26e86c7110e076400281d30916057c6ef40398c320592011c6c30136008c15a86630fca390c72983e303b206040354023802a05ec01181fb00ea04a2011c15f020605740e98afd018d001e1b18007110619840418022805300bc00e819d02b2058c097814f00521c0c0be803907220d8c022861902ca04a468b807503a607ec0f086750115011625f86390bb605dc00b814903e204bc1de8537015e0114405885d1646015436740af9076011658e86390bb630b42ae80ae8073056425f814f0c72176c00b8177029207c409783bd0712314c42e885b10be1fe458e877516922e943978257008a0ccc1968503023a0b2401c80cf8a72322201cc10501e500a60a7802f003a067400b812f00520d14443836300720e42022c68504ae003c13782a90c0e12ec118403982c6314c42d800f0eea2e1c07d81ed03b20012014c02f003a058c0a7863902b2176c0ce817700be005c0a4812f006e1b1c0be853700720e44629885d10b62c740738627174a140c014403982c60564097814900be067401b817d097e1b1c29b802f003a053c31c85db05ee053407386190a060594067808308761664121884f043603bc14c8039008a06d2067c16302b205f425f83e707ca05a414c8597101a06d2057cba50b7216dc0e58122800f220c5fa860f03c2076c0ec8083002a352c003409b8cc2026a044c0c70c1d021e05780870111032e3078d23018f076403540bb821e110c045405f80be005a05cc015047e044a05bc4f503f502d60608511046d018608481fa806f1c0c27582bb006d01562ae855b0d961a1412b827300aa0182059c1d903a50026060817b166200240f58166816318fc11b40ad8a2208dc0608043024206dc00a82bb152a105c035848508a502a628880f9176200141b88cdd0899026e0f0860e813301c42fc82c1052606dc32b80ae811317e4160808909960e840db409589da0fdc017844d189e0072049c1c710d502460848004801f003c147408f9a920cf2046c1e703a501e608881fa80df22ac24e8d5b0b4d004637f84d516e201bc557869f05260042037c6ff09aa2dc415b82850023135437f82f505da062c0718464801f043403780010dfe1b1c023800f025207a40fd88ab1d4e16a42698d490021011e02380010e1601bc363810c80df00040f3810c808f0004047800f02520234000870b021a221c04884d302fe06140ab83db07ba168c03786a30a120ecc09e804710ee34f410c80791829023e250810c811b00040f4812880f312ac0e94023815a0052007c023001e0004086828f03ce024a011c165005e003c00b800102da067c097810d051e079c30c861f0c421bfc36383451a92134c0118c730f3a285417080b3025207a427c81fb0b520694753402382ee01e403f8799014600bc00e81a711fe1e745658a150f9a0b7c6a281c502520aac0f480230785003e007810c80c7047c507405f85fa054200dc4f709fe1434059815105fa0b82008c1e903a607ec0988c8f159213fc1f98097084611ba007c00f00020a3c38581e70d8e00341b5812903d202440e981fb07a207bc0ee8c8f025a01bc32c82ac801f04341c8816d068e04bc00b8379000205940f3861f0c42003c00d81a7045a297c47f400f859e1e743de8129033207a407d81fa8007310427c833501350006086800107220594017801d051e188430f817d02ee00440a780030252017c1bb806302da067c1c18385070e02340a881a302ea02dc18380ab0eb6216c06d88b5001e02e2046c0c3198a30d417a818305ee06e42ec81ab07fe16e2031c70106c6024c635833d03f207b4427810f03e601ac1588bad057e005408883e507d210740c480e309fd017e094810d00020e44147805f002e018c38083630126324c42c839303f207b45cb862a80c7017c00b8165005e00740008011029e000c3108177158e217442d87a1163a20ac03181830bb2162c2dc85b701621e443f5822f0c16125c23a406382da04a4017801d0022000c0a78063031a05bc0ac406382ca188430f8177011e054202fc02f003a0044001814f00020e440b2828f021a188430f817d05ae017c2ad86d510ba216c3d68b1d1056023469b82df0ba617640c18063025d023600e817d0ab6000c0a7839102ca05dc0e181c90306028c05880790f2214f4117860b092e123c58385d300c605b40b98a5a80c71c041608721083d017e094862102fa05dc02f855d0daa216c4158063039202c4054406382fa157436a885d163a1eb469b82e50b82175c05980b508120564512815080bf05dc06c8df70c3e170458185d70b5e10343eb87d90ef602ec04a84590452182c3a78830802304a40868001072200bc14781650c42187c02f837700220d0c031819f06c6024c63580cb067a07e40f6884f018e043c03582b1175a0ecc6bc406381d6)) (q (ReplayFast.packedGroup 6 0x8ec00a806b03c207e40484023805a07ec0fc806a8037000400c864d0c1e076402280bb11062fd40658d49067a2ab40fc8078800300440004019804e04a4011814f0036058c008817d02da003c303801d00520e440c9837d168a051403d814310ba217c4308151102e1f7c5a4880f031a00640ac40298046003c008816b0062352401481f90d8d00c60ec802d03be37ca013c023029e006c0b1801102fa05b4007801d0ab2156c2ae8027072200b401481f900c100a66a48029001d00b60f680b2804f0df45a2834710ba216c3d08b1d0eea189c575832d0c4a09dc07e4023804e00b442e87df0f421d740b1801102fa05b40078607025200d40118663082201d40188056806b05b400e839106fa04dc0a14027805a21743ef875d001e058c008817d02da1564094805700621044013403181820cd427f829702b1009e008817d0252009c01688630e62216c3ba885d0f4216d40b6800f0c0e00c4011810707220d1c1dc402d80360074366801b003a009c3674029808601aa013c011003a04a42ac816d001e067c1be80270721006e0b1816d001e007431986390c7a00c4014801b029e04a40078607002200740168023028500c60a7816d00060644183818302a20e74094401b86ee0df41c88d2301120d9c00d402d82c600440be816d02ee003c0118391028a04dc0a887a1032e04040ac402982c618f431981290d96008c1c88347007e2a6a013c02301d6198c33082590101008e691808903f20d9c08481fb077e01d2008c0230dfe00a400e800f004e004409481e70092007c0f486c70a12025c1c681fa8023008c00e800f004e00a436b803102521bfc3638d4909a6004401688ab006a16a46ad8157087a055410782ef04121a8a018c047001d004e00985b2804f05b43268031004e0e441be80408093079c0f4806f0d8d011e2a986c5008708ec06240118a1212740ea8015074a00442a986c50fb500d609e80348053008c0cf800f000601040148128808305b437f864d006218441c8822506720d1c19685ed0f8222e40c140298dfe079c0f4801f03f63a8c04b802909fe14342ce40318c9a1bfc4418d230aa61b1c6a484d3080617b4018402983d213da011c01d02da003c094802306ee0df41c88bc70051008e0948163003a05b40078023029e18e40f381e903f603ec419839103ce007c01481e903f6002c0ed83650476043c00a811106760a5471a4023825200740b6802307220d1c0f381e903f603ec6f287c10eea1e8460281f50306054428681c10092005a011c00f025207a40f380411a46008a020c6630cc200de00a810f03f500a60f4802383ce02340ec81db1a9201ac03c81090851007e0f4808c8037042419e4013835a03c2002c1d901760012005c1e103a5000e094802f003e052409780030582005c02f82f7001e00940938023005201f40f183770026374426984cd1a960e4400587ab008a07a4213801a802714340f1807d0582110c32884d10ada0e5c02684fd1656363c09d80130d12086a014c12f0292017c001801f001e008c0a78025024e00740ac8177002e05f401b80290ba6042c31680410086011c5de809f0c5e01fa023c045025e000c0128127003e056402f885d10b61fe4005839117ea084c08880a5014e039c2818a8c808b076c3074043871e192c0e5805c80832f044258a6500820e3c05e40419782212c5328bbd10a2205c2a081170216027c52587790c0e093c0658391071209fa014c2c100521a7201bc025024e18cc221865100c605ec0608391010607ac08781668053009409382c1190a00a4263803707222d3403140378582020c30784430d1a0102014cc850c6a1a343074023858217b40118c5f080e30845b140238bda0b040f18d1d00da0ecc268856d1999007e0a4812f0006017c043809900e216643088046801305ec05a4003833a017c0a48023025e0bdc35e8029006e221c02286c70dda003c09480030a22010c0048181003e08dc0548bb1016d0026288802b008601ac04d82bb07ae02bc11c80ad0c2a03d40ed82128007010c2ac812903a607ec288800903c22ec40018015003e345c6264045805e007409780370292017c011804305ee07e403582bb025200ac288809b015e05a402881af008a15640014045829200dc0fc806b025e0bdc02f802300860aec094802b015e01440d0814f02c618e404285110a6e00a40be86cd14b6217425a88170ff22c742d98c5709be025201cc43b008900de02f80230292022c01c80370ab201540e94037825e00dc376801d00be0524011801705ee01a42e98129029e1bb4033802902fa1af4021816303e20ef404d83d707c202bc635839111d20e240d9885d10be218403d88170fbe2d2440781cb03920652057c599100102b65d880e1067a13ec1c884090365026e2888043016101a6097803700d2019c0a4805f0046010c17b84b907be0f84056812880731b0401bc1ed025e1b1c1b1806900ce052402f802300860bdc01c8481006e003c0cd86151a661664437821f043211141ee8bd2806f052401b805e811700ac09440398072122c02ac1d9001d00e6097814900be008c0148cdd098a00e40bd80151ca6003a01cc023025e052402f802919ba01a417b8039001e1b1c1b1806900ce010c0cd86151a66166443781cd043d00e6097814900be008c0148cdd0d8e) (q (ReplayFast.packedGroup 5 0x2406180cd0616056409a85010f7612fc03a873b09fe00f408d400b800a05f400e800101aa053c00a83910272058c186817702a2068c005842d0032204c3fa879d00360494051818f034e075c2d9807507ee004c16280c903fa09c200dc0ab0a7a30e45524011803a00140be800101aa053c00a83910272058c31c8177003600240618159026a042c03a86250c4e00443d1885f18ea02fc367401b800a05f400e800101aa053c00a83910272058c0bb8151034602ac005842d00321fd43ce8627019e31d4010401994ca293445a8c5b0125002e002800101aa054c0eb807509ee025c0b0803a800b000c00b800b02c600740a7863902ee00141c8838918a62afc42e81c90f42006a005c003002e00740be816302ee002c0158159030e00141c8801915960d8400dcc7501c900663d587dd10b60162005c017003a05f40bb81510156002c0028159030e054c1c8838914fe1fdc565836105a22d6c63a81ad0a720282005c00b0be6106c0f5805a8013030c00c8009158203da008c0c3104a1ca462084ff0a22102400840198a2227e200ac001072621645e38c6b048200cc0878109002a01ac30784b1005900464358336800b00041b18004801712a45ea804f0b3a34440ed81d0800b004468b800b00ea035c22880050195002e00580368027076c0b083f4800b00041b180650212024401181e10009004600081f903da01ac11d8038800f001c000400d8002079c00f81d9001900060178000800b035c0a340018002181c00c867900221af40bb816d02fa0074002802707220df40a28151003600a40c881830796053c368885d10c204a440b880f031a05640738503162a175c39a80128053009c1c88347003a0df430384770da1006e008817d003a05b400c8001000a009c1c8837d028a05442ac81290ab615740618c4109fe14440ac80e7003606440c183cb029e025c2eb81d101f620cc6f2864b0f82012c40b838a8037009c1c88347003a0df400d814f012e074407d88331bca192c3e0804b034e2f3a00dc02700520e42002c01d02da0004303819f002e000c00d800507220d1c36880dd10ba216c43187a10eea1cc447f8c7304a60a045c34005803200040028001003202ec01f808f0fca2ab200dc0170006067c00e801102fa05b40bb8001003219e42ac81290ab6157401a801b029e00fc1c88073068e00c43e087cf10ba0cb41e28b4504f609340998076807f02ec6a486310045006e00c80010022193400d8c610c22183c1c88c8500a617b456b8b4f0d3a0af412240358ab200b2018c7ad01b20a32014c3cb00a5009e05d8027000b07b400240278856352419e8341074e) (ReplayFast.packedGroup 2 0x15b0252003c00180250001000e001800d001d000e00080030dda02740074003801e001400180150325000e0028183035606a400e81630006005c003814f03860ffc5754007800a001c0c9400582c60074000800501aa053c31c82d703e205f41de8139002a0e44008800b01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h26 h41 h42 h50 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u105 := (R u41 Z2064 41)
  have u114 := (R u50 Z2541 50)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3752,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,Z976,(R Z1742 u114 114),(R Z2696 u114 114)⟩,⟨⟨(R u71 Z309 71),Z3911,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2869⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,Z1381,Z2223,Z3305⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1540,Z2432,Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,Z1786,(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u71 Z1991 71),Z2910⟩,⟨⟨(R u6 Z644 6),Z4013,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u90 90),(R Z2275 u106 106),Z3323⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,Z1569,Z2479,Z3566⟩⟩,⟨⟨⟨Z164,Z3831,Z164,Z164⟩,Z1045,Z1833,Z2817⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,Z1207,Z2034,(R u122 Z3196 122)⟩,⟨⟨Z686,Z4033,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2345,Z3375⟩,⟨⟨Z905,(R Z4134 u45 45),Z905,Z905⟩,Z1595,(R (R Z2620 u49 49) u59 59),Z3593⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3885,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z1884,Z2844⟩,⟨⟨Z554,Z3972,Z554,Z554⟩,(R (R Z1345 u25 25) u59 59),(R u42 (R u41 Z2121 41) 42),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z4067 u43 43),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2409,Z3437⟩,⟨⟨Z937,Z4157,Z937,Z937⟩,Z1633,(R u50 Z2659 50),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1746,(R u54 Z2704 54)⟩,⟨⟨(R u71 Z313 71),Z3915,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2891⟩,⟨⟨Z616,(R Z3998 u45 45),Z616,Z616⟩,(R u26 Z1389 26),Z2254,Z3309⟩,⟨⟨Z787,Z4090,Z787,Z787⟩,Z1547,Z2436,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,Z1797,(R u54 Z2767 54)⟩,⟨⟨(R u26 Z433 26),Z3935,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1184,(R u71 Z1999 71),(R u122 Z3089 122)⟩,⟨⟨(R u6 Z651 6),Z4018,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1442,Z2317,Z3331⟩,⟨⟨(R u26 Z856 26),(R Z4110 u60 60),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1573,Z2485,Z3572⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,(R Z1054 u69 69),Z1842,Z2823⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,(R u26 Z1281 26),Z2042,Z3211⟩,⟨⟨(R u7 Z695 7),(R Z4038 u43 43),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,Z2358,Z3382⟩,⟨⟨Z913,(R Z4138 u45 45),Z913,Z913⟩,(R Z1611 u64 64),(R (R Z2641 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3897,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1892,Z2849⟩,⟨⟨Z563,Z3976,Z563,Z563⟩,Z1356,(R u42 Z2132 42),Z3292⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,Z1522,Z2413,Z3445⟩,⟨⟨Z947,Z4161,Z947,Z947⟩,Z1637,Z2678,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1773,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3921 u45 45),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2902⟩,⟨⟨Z625,Z4005,Z625,Z625⟩,Z1408,Z2258,Z3315⟩,⟨⟨(R u1 Z795 1),Z4096,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,(R Z2458 u64 64),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1822,(R u54 Z2777 54)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3940,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1191,(R u71 Z2004 71),(R u122 Z3093 122)⟩,⟨⟨(R u70 Z667 70),(R Z4023 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1453 u25 25) u61 61),(R Z2326 u125 125),Z3339⟩,⟨⟨(R Z892 u90 90),(R Z4124 u43 43),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1579,(R u54 (R u50 Z2560 50) 54),Z3578⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3876,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1067 6) 54),Z1849,Z2835⟩,⟨⟨Z526,(R Z3962 u45 45),Z526,Z526⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2049,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4043,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,Z2369,Z3388⟩,⟨⟨Z924,Z4143,Z924,Z924⟩,Z1616,(R (R Z2646 u113 113) u123 123),Z3617⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3901,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),(R Z1904 u69 69),Z2855⟩,⟨⟨Z575,Z3980,Z575,Z575⟩,(R (R Z1372 u89 89) u123 123),Z2203,Z3296⟩,⟨⟨Z752,Z4076,Z752,Z752⟩,(R Z1530 u90 90),Z2419,Z3470⟩,⟨⟨Z951,(R Z4165 u60 60),Z951,Z951⟩,(R u65 Z1673 65),Z2682,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1778,(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3927,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u7 Z1976 7),(R Z2906 u118 118)⟩,⟨⟨(R u6 Z635 6),(R Z4009 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,Z2268,Z3319⟩,⟨⟨(R u65 Z821 65),Z4100,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2469,Z3546⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,Z1037,Z1828,Z2811⟩,⟨⟨(R (R Z500 u9 9) u43 43),Z3946,(R (R Z500 u9 9) u43 43),(R (R Z500 u9 9) u43 43)⟩,Z1198,Z2019,Z3097⟩,⟨⟨(R u70 Z674 70),Z4028,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R u42 Z2340 42),Z3353⟩,⟨⟨Z898,(R (R Z4129 u43 43) u60 60),Z898,Z898⟩,Z1584,(R (R Z2616 u49 49) u59 59),Z3585⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),(R (R (R Z1874 u5 5) u33 33) u45 45),Z2839⟩,⟨⟨Z537,Z3968,Z537,Z537⟩,Z1328,Z2060,Z3247⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1499 26),Z2382,Z3427⟩,⟨⟨Z929,Z4153,Z929,Z929⟩,Z1624,(R u50 Z2651 50),Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3905,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R u54 (R u6 Z1921 6) 54),Z2859⟩,⟨⟨Z579,Z3986,Z579,Z579⟩,(R u26 Z1376 26),(R (R Z2219 u105 105) u123 123),Z3301⟩,⟨⟨Z763,(R Z4081 u45 45),Z763,Z763⟩,Z1535,Z2424,Z3483⟩,⟨Z972,(R u42 Z1704 42),Z2692,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,(R (R Z1743 u106 106) u114 114),(R Z2697 u114 114)⟩,⟨⟨(R u71 Z310 71),Z3912,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R u54 Z2875 54)⟩,⟨⟨Z610,(R Z3995 u43 43),Z610,Z610⟩,Z1383,(R u42 Z2234 42),Z3306⟩,⟨⟨Z781,(R Z4087 u60 60),Z781,Z781⟩,Z1541,Z2433,Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,Z1789,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u71 Z1993 71),(R Z2911 u118 118)⟩,⟨⟨(R u6 Z647 6),Z4014,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u90 90),Z2304,Z3325⟩,⟨⟨(R u26 Z847 26),Z4107,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1570,Z2482,Z3568⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,Z1048,Z1837,Z2819⟩,⟨⟨Z510,Z3953,Z510,Z510⟩,Z1210,Z2035,(R u122 Z3197 122)⟩,⟨⟨(R u7 Z688 7),Z4034,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2346 42),Z3376⟩,⟨⟨Z907,(R Z4135 u45 45),Z907,Z907⟩,Z1608,Z2626,Z3594⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3886,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),Z1886,Z2845⟩,⟨⟨Z559,(R Z3973 u60 60),Z559,Z559⟩,(R (R Z1346 u25 25) u59 59),(R u42 (R u41 Z2122 41) 42),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z730 71),(R Z4068 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,Z2410,Z3439⟩,⟨⟨Z939,Z4158,Z939,Z939⟩,Z1634,(R u50 Z2660 50),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,Z1752,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R Z1952 u118 118),Z2892⟩,⟨⟨Z618,Z3999,Z618,Z618⟩,(R Z1400 u60 60),Z2255,Z3310⟩,⟨⟨Z789,(R Z4092 u43 43),Z789,Z789⟩,Z1549,Z2439,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z1798,(R u54 Z2768 54)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3936,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1186,(R u71 Z2000 71),(R u122 Z3090 122)⟩,⟨⟨Z656,Z4019,Z656,Z656⟩,(R Z1449 u25 25),(R (R Z2323 u105 105) u125 125),Z3333⟩,⟨⟨(R u50 (R u26 Z860 26) 50),Z4111,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1575,Z2486,Z3574⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,Z1846,Z2824⟩,⟨⟨Z519,(R Z3959 u43 43),Z519,Z519⟩,(R u26 Z1286 26),Z2043,Z3231⟩,⟨⟨(R u7 Z700 7),(R Z4039 u45 45),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1486 26),Z2359,Z3384⟩,⟨⟨Z916,(R Z4139 u45 45),Z916,Z916⟩,(R Z1612 u64 64),(R (R Z2642 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1105 u118 118),Z1895,Z2850⟩,⟨⟨Z569,Z3977,Z569,Z569⟩,Z1365,(R u42 Z2135 42),Z3293⟩,⟨⟨Z745,Z4073,Z745,Z745⟩,Z1523,Z2414,Z3446⟩,⟨⟨Z948,(R Z4162 u60 60),Z948,Z948⟩,Z1638,Z2679,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z992,Z1774,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3922 u45 45),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2903⟩,⟨⟨(R Z627 u69 69),Z4006,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,Z2259,Z3316⟩,⟨⟨(R u1 Z798 1),Z4097,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,(R Z2459 u64 64),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,Z1823,Z2806⟩,⟨⟨Z474,Z3943,Z474,Z474⟩,Z1193,Z2005,(R u122 Z3094 122)⟩,⟨⟨(R u70 Z668 70),Z4024,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4126 u43 43),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1581,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3579⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3878,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),Z1850,Z2836⟩,⟨⟨Z527,Z3963,Z527,Z527⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2051,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1492 26),Z2371,Z3390⟩,⟨⟨Z925,(R Z4144 u60 60),Z925,Z925⟩,Z1618,Z2647,Z3619⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3902,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),Z1905,Z2856⟩,⟨⟨Z576,Z3981,Z576,Z576⟩,(R Z1373 u123 123),Z2205,Z3297⟩,⟨⟨Z755,Z4077,Z755,Z755⟩,(R Z1532 u90 90),Z2420,Z3472⟩,⟨⟨Z952,(R Z4166 u60 60),Z952,Z952⟩,(R u65 Z1679 65),Z2683,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1780,(R u54 Z2755 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,(R u7 Z1977 7),(R Z2907 u118 118)⟩,⟨⟨(R u6 Z638 6),(R Z4010 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1419,Z2269,Z3320⟩,⟨⟨(R u65 Z824 65),Z4101,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2470,Z3550⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,Z1039,Z1830,Z2813⟩,⟨⟨Z503,Z3949,Z503,Z503⟩,Z1200,Z2022,(R Z3103 u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z4029 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2341 42),Z3357⟩,⟨⟨Z900,(R Z4130 u43 43),Z900,Z900⟩,Z1585,(R Z2617 u49 49),Z3586⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3882,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u54 (R u6 Z1076 6) 54),Z1880,Z2840⟩,⟨⟨Z550,Z3969,Z550,Z550⟩,Z1339,Z2061,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1500 26),Z2390,Z3433⟩,⟨⟨Z931,Z4154,Z931,Z931⟩,Z1625,Z2653,Z3652⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3906,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),(R u54 (R u6 Z1924 6) 54),(R u54 Z2860 54)⟩,⟨⟨Z580,Z3987,Z580,Z580⟩,(R u26 Z1377 26),(R (R Z2220 u105 105) u123 123),Z3302⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,Z1537,Z2425,Z3486⟩,⟨Z973,(R u50 (R u42 Z1707 42) 50),Z2693,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,Z978,(R (R Z1744 u106 106) u114 114),(R Z2699 u114 114)⟩,⟨⟨(R u71 Z311 71),Z3913,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R Z2884 u64 64)⟩,⟨⟨Z612,(R Z3996 u43 43),Z612,Z612⟩,(R u26 Z1386 26),(R u42 Z2236 42),Z3307⟩,⟨⟨Z784,Z4088,Z784,Z784⟩,Z1543,Z2434,Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3789,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1794,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3933 u60 60),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1178,(R u71 Z1994 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2306,Z3327⟩,⟨⟨(R u50 Z849 50),Z4108,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1571,Z2483,Z3569⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,(R Z1051 u69 69),Z1839,Z2820⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,Z1212,Z2038,(R u122 Z3203 122)⟩,⟨⟨(R u7 Z691 7),Z4035,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u42 Z2348 42),Z3378⟩,⟨⟨Z909,(R Z4136 u45 45),Z909,Z909⟩,(R Z1609 u64 64),Z2630,Z3596⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3895,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1889,Z2846⟩,⟨⟨Z561,(R Z3974 u60 60),Z561,Z561⟩,(R (R Z1348 u25 25) u59 59),(R u42 (R u41 Z2124 41) 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4069,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2411,Z3441⟩,⟨⟨Z942,(R Z4159 u60 60),Z942,Z942⟩,Z1635,(R u50 Z2663 50),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,(R (R Z1768 u33 33) u43 43),Z2742⟩,⟨⟨Z315,(R Z3919 u43 43),Z315,Z315⟩,(R u71 Z1150 71),Z1958,Z2893⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,Z1406,Z2256,Z3313⟩,⟨⟨Z790,(R Z4093 u45 45),Z790,Z790⟩,Z1550,(R Z2456 u64 64),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1799,(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3937,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1187,(R u71 Z2002 71),(R u122 Z3091 122)⟩,⟨⟨(R u70 Z661 70),Z4020,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2324 u105 105),Z3335⟩,⟨⟨(R u50 (R u26 Z863 26) 50),Z4112,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1576,Z2487,Z3575⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3874,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),Z1847,Z2833⟩,⟨⟨Z521,(R Z3960 u43 43),Z521,Z521⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2045,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4040,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1487 26),Z2363,Z3385⟩,⟨⟨Z919,Z4141,Z919,Z919⟩,(R Z1613 u64 64),(R Z2643 u113 113),Z3615⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3899,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R Z1900 u69 69),Z2853⟩,⟨⟨Z570,Z3978,Z570,Z570⟩,(R (R Z1370 u89 89) u123 123),(R (R u42 Z2143 42) u58 58),Z3294⟩,⟨⟨Z746,(R Z4074 u60 60),Z746,Z746⟩,(R Z1528 u90 90),Z2415,Z3454⟩,⟨⟨Z949,Z4163,Z949,Z949⟩,Z1639,Z2680,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z994,Z1775,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3923,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2904⟩,⟨⟨(R Z628 u69 69),Z4007,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,Z2266,Z3317⟩,⟨⟨(R u1 Z804 1),Z4098,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,(R Z2460 u64 64),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3817,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,Z1824,Z2807⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,Z1194,Z2011,Z3095⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨(R (R Z896 u90 90) u114 114),(R Z4127 u43 43),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1582,Z2594,Z3581⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3879,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1851,Z2837⟩,⟨⟨Z528,Z3964,Z528,Z528⟩,(R (R u26 Z1295 26) u58 58),Z2054,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z717 71),(R Z4045 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1493 26),(R Z2380 u106 106),Z3424⟩,⟨⟨Z926,Z4145,Z926,Z926⟩,Z1621,(R u50 Z2648 50),Z3620⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3903,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),(R u54 (R u6 Z1915 6) 54),Z2857⟩,⟨⟨Z577,Z3982,Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),Z2214,Z3298⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,(R Z1533 u90 90),Z2421,Z3477⟩,⟨⟨Z965,Z4167,Z965,Z965⟩,(R (R Z1687 u105 105) u113 113),Z2690,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,Z1783,(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3929,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1170,(R u7 Z1978 7),(R Z2908 u118 118)⟩,⟨⟨(R u6 Z641 6),Z4011,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,(R Z2271 u106 106),Z3321⟩,⟨⟨(R u65 Z830 65),(R Z4103 u43 43),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,Z2474,Z3563⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,Z1041,Z1831,Z2814⟩,⟨⟨Z504,Z3950,Z504,Z504⟩,Z1202,Z2025,Z3158⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2342 42),Z3372⟩,⟨⟨Z902,(R Z4131 u43 43),Z902,Z902⟩,Z1587,(R (R Z2618 u49 49) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3883,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u54 (R u6 Z1077 6) 54),Z1881,Z2841⟩,⟨⟨Z551,Z3970,Z551,Z551⟩,(R Z1343 u25 25),Z2062,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4064,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1505,Z2392,Z3434⟩,⟨⟨Z933,(R Z4155 u60 60),Z933,Z933⟩,Z1627,Z2654,Z3653⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3909,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R u54 (R u6 Z1925 6) 54),(R u54 Z2863 54)⟩,⟨⟨Z583,Z3989,Z583,Z583⟩,(R u26 Z1378 26),(R Z2221 u123 123),Z3303⟩,⟨⟨Z772,Z4084,Z772,Z772⟩,Z1538,Z2427,Z3500⟩,⟨Z974,(R u50 (R u42 Z1710 42) 50),(R Z2694 u114 114),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,(R (R Z1745 u106 106) u114 114),Z2700⟩,⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2890⟩,⟨⟨Z613,(R Z3997 u45 45),Z613,Z613⟩,(R u26 Z1387 26),(R u42 Z2238 42),Z3308⟩,⟨⟨Z786,Z4089,Z786,Z786⟩,Z1544,Z2435,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3791,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1009,Z1795,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨Z421,(R Z3934 u60 60),Z421,Z421⟩,Z1181,(R u71 Z1997 71),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨(R u6 Z650 6),Z4017,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,Z2311,Z3328⟩,⟨⟨(R u50 (R u26 Z854 26) 50),Z4109,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1572,Z2484,Z3570⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,(R Z1053 u69 69),Z1841,Z2821⟩,⟨⟨Z513,Z3955,Z513,Z513⟩,Z1213,Z2040,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4036,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1482 26),Z2357,Z3380⟩,⟨⟨Z911,(R (R Z4137 u45 45) u60 60),Z911,Z911⟩,(R Z1610 u64 64),Z2639,Z3598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1890,Z2847⟩,⟨⟨Z562,Z3975,Z562,Z562⟩,Z1354,(R u42 (R u41 Z2126 41) 42),Z3291⟩,⟨⟨Z735,Z4071,Z735,Z735⟩,Z1517,Z2412,Z3443⟩,⟨⟨Z945,Z4160,Z945,Z945⟩,Z1636,Z2666,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,(R (R Z1772 u33 33) u43 43),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3920 u43 43),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2894⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,Z1407,Z2257,Z3314⟩,⟨⟨Z792,Z4094,Z792,Z792⟩,Z1552,Z2457,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1820,(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3938,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1189,(R u71 Z2003 71),(R u122 Z3092 122)⟩,⟨⟨(R u70 Z664 70),(R Z4022 u43 43),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨⟨Z872,(R (R Z4123 u43 43) u45 45),Z872,Z872⟩,Z1578,(R u54 (R u50 Z2554 50) 54),Z3577⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),Z1848,Z2834⟩,⟨⟨Z522,(R Z3961 u45 45),Z522,Z522⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2048,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1488 26),Z2365,Z3386⟩,⟨⟨Z921,Z4142,Z921,Z921⟩,Z1615,(R (R Z2644 u113 113) u123 123),Z3616⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3900,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2854⟩,⟨⟨Z574,Z3979,Z574,Z574⟩,(R (R Z1371 u89 89) u123 123),Z2201,Z3295⟩,⟨⟨Z749,Z4075,Z749,Z749⟩,(R Z1529 u90 90),Z2416,Z3469⟩,⟨⟨Z950,Z4164,Z950,Z950⟩,(R u65 Z1670 65),Z2681,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z996,Z1777,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3924,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u7 Z1971 7),Z2905⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,Z1411,Z2267,Z3318⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4099 u60 60),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1563,(R Z2461 u64 64),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1825,Z2808⟩,⟨⟨(R (R Z496 u9 9) u43 43),Z3945,(R (R Z496 u9 9) u43 43),(R (R Z496 u9 9) u43 43)⟩,Z1196,Z2016,Z3096⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2329,Z3352⟩,⟨⟨(R (R Z897 u90 90) u114 114),(R Z4128 u43 43),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1583,(R (R Z2615 u49 49) u59 59),Z3582⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u54 (R u6 Z1073 6) 54),Z1852,Z2838⟩,⟨⟨Z534,Z3967,Z534,Z534⟩,Z1322,Z2059,Z3246⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1494 26),(R Z2381 u106 106),Z3425⟩,⟨⟨Z928,Z4146,Z928,Z928⟩,Z1623,(R u50 Z2650 50),Z3644⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),(R u6 Z1920 6),Z2858⟩,⟨⟨Z578,Z3985,Z578,Z578⟩,Z1375,(R (R Z2217 u105 105) u123 123),Z3299⟩,⟨⟨Z760,(R Z4080 u43 43),Z760,Z760⟩,Z1534,Z2422,Z3481⟩,⟨Z966,Z1693,Z2691,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,Z1784,(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1172,(R u71 Z1988 71),(R Z2909 u118 118)⟩,⟨⟨(R u6 Z642 6),Z4012,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,(R Z2273 u106 106),Z3322⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4104 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1567,Z2476,Z3564⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,Z1043,Z1832,Z2815⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,Z1204,Z2028,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2343,Z3373⟩,⟨⟨Z903,(R Z4132 u45 45),Z903,Z903⟩,Z1589,(R Z2619 u59 59),Z3591⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3884,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),Z1883,Z2843⟩,⟨⟨Z553,Z3971,Z553,Z553⟩,(R (R Z1344 u25 25) u59 59),(R u42 (R u41 Z2119 41) 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4065,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,(R (R Z2404 u43 43) u45 45),Z3436⟩,⟨⟨Z935,Z4156,Z935,Z935⟩,Z1628,Z2657,Z3654⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3910,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2865⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z3990,(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,Z1380,(R (R Z2222 u105 105) u123 123),Z3304⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1539,Z2430,Z3501⟩,⟨Z975,Z1720,(R Z2695 u114 114),Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
