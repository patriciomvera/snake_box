import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2160040 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17248952545) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 12885426193) (lf 99517413531813) (lf 99517413531813)) (lf 1450199766641705027) (lf 123710025195679)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 16644472884) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 1062977070778040484)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 1941613)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 12953559227) (lf 999917878962176150) (lf 141303419363565))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 6912532515) (lf 1916945) (lf 6912532515) (lf 6912532515)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 117660629778496) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 131407143526599)) (node (node (lf 101715094462601) (lf 3506533) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163456660) (lf 123709085573321) (lf 132507057823917)) (node (node (lf 53328528793625) (lf 16107217008) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 123709622493337) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333088032240467976) (lf 123155503644696) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 29139004497941) (lf 3473729) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 102815008792731) (lf 3506545) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120764072) (lf 14698569875) (lf 140203907735787)) (node (node (lf 8265006124671490523280) (lf 12885426183) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117023) (lf 120410684874907) (lf 207816154103866))) (node (node (node (lf 1286277) (lf 3473689) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 8634112179769926238370)) (node (node (lf 6641530511650192507012) (lf 3490121) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 15705227350) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 9150666052578913616040)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 855787295844221098) (lf 118761551593620) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 1916935) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047702560) (lf 53332690034775) (lf 140754603065534)))) (node (node (node (node (lf 1335429) (lf 141303956250817) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 14227767313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235326147) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 1892455)) (node (node (lf 963857191810515078) (lf 3318163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1387141674136010772) (lf 16644866148) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040845519) (lf 1639370194458083372)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 12685107373) (lf 123709622509781) (lf 132507192074449))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 2031633) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 126456722931776) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 1071984270166999206)) (node (node (lf 101715094446217) (lf 3424615) (lf 101715094446217) (lf 101715094446217)) (lf 20804059158) (lf 8265082710607389065360) (lf 15906676909)) (node (node (lf 53330676293661) (lf 17046741118) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 136904298930377) (lf 141303956185273))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 1153045214564843680)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 4094124075) (lf 186923151433796) (lf 132507192058063)) (node (node (lf 1306066984232058915) (lf 14227767303) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1144019871287689390) (lf 120410617757850) (lf 2097340))) (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 195720318328868)) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 123159932829786) (lf 132504104607913) (lf 132504104607913)) (lf 15906480325) (lf 130307900334283)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 29140078370853) (lf 2031623) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744829) (lf 53332690001999) (lf 17249067257)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 122610245099679)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 196819494158374)) (node (node (lf 18143619751945) (lf 3473761) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995733) (lf 16644882534) (lf 103915996995733) (lf 103915996995733)) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 12953559197) (lf 123709622509769) (lf 141303419314385))) (node (node (node (lf 188423) (lf 3326217) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 92369177608216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 117111747289283) (lf 1585320401457348640)) (node (node (lf 14161207443) (lf 3195197) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 14430150867) (lf 62129856897103)) (node (node (lf 123708011454623) (lf 10200743943) (lf 123708011454623) (lf 123708011454623)) (lf 8523341883) (lf 8265118743802991411352) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 15705210964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 119311307530437) (lf 140203773485287)) (node (node (lf 15235063971) (lf 14630469639) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 53332555816989) (lf 2089087))) (node (node (node (lf 385041) (lf 3522851) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 128108474425541)) (node (node (lf 2080579607) (lf 3473749) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 131956025983066) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6375989319) (lf 131407411962027)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 35738222026781) (lf 122610110882003) (lf 62129722499121)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197728417) (lf 69825498701855) (lf 141304358969585)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 15301640209) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 140202699579551)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 16644522042) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 128108608643239)) (node (node (lf 1261025489527668744) (lf 3375461) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846777897163571364) (lf 17047568510) (lf 846777897163571364) (lf 846777897163571364)) (lf 62128917192777) (lf 15906726093)) (node (node (lf 14966841503) (lf 15436128358) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 119311441666201) (lf 9445818464107209818288))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (lf 125907840344261) (lf 141302345490649)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3408241) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184553) (lf 14698602707) (lf 69826438291535)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 12765570287955624935450) (lf 1153058409375531192))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (lf 56630687948871) (lf 15504007363)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 119861129461846) (lf 62126769446959) (lf 62126769446959)) (lf 6241755205) (lf 9150666052579048063176)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (lf 35738356162593) (lf 53332555767837) (lf 141304358887615))) (node (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 125356405981236) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489704943750) (lf 130307766132901)) (node (node (lf 5838659603) (lf 3408215) (lf 5838659603) (lf 5838659603)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 11658630518499585654812) (lf 118211661586583) (lf 13577312605488510795824)) (node (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933327044768) (lf 69825364418591) (lf 141304358772929))))) (node (node (node (node (node (lf 286739) (lf 17248952513) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 12886089792) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 1433759) (lf 3506473) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 1044961022799544484)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (node (lf 169328817643556) (lf 126459138850916) (lf 169328817643556) (lf 169328817643556)) (lf 16040714443) (lf 62129722662989)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 972895731106496662) (lf 132507192107217))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 6912598055) (lf 1917073) (lf 6912598055) (lf 6912598055)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 1234000593027235859) (lf 3473719) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906250925) (lf 119859653066816) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 127008828350631)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (lf 4228177943) (lf 132506252353743) (lf 16175177933)) (node (node (lf 53330676293663) (lf 2031621) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 136903762026697) (lf 1728691))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508168) (lf 125354526933016) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8412670170696942895236) (lf 1153045214564909264)) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 16644636744) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 120407194837147) (lf 3539313) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120764056) (lf 8043744303020015894674) (lf 132507192090831)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 122060489244874) (lf 17248919741))) (node (node (node (lf 1417349) (lf 3490073) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 15704850472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3539273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 131955757547606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906480331) (lf 131407546245347)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 855787295844221082) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 55528088969251) (lf 1917063) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047604256) (lf 53332690034767) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 141303956119745) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 14228267092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 1187857) (lf 3457327) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 61029808136231)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (node (lf 1387141674136010772) (lf 139653278580836) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (lf 12685107357) (lf 119311441764553) (lf 141303419347177))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 2031761) (lf 127005338443943) (lf 127005338443943)) (lf 97926681115943859833552900) (lf 53332689952801)) (node (node (lf 14161191059) (lf 3440955) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 15705047104) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 1044962122311188646)) (node (node (lf 6789122479188201341064) (lf 3457383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463366166) (lf 8855378520966094717072) (lf 8855504637150434525356)) (node (node (lf 53330676293657) (lf 1187847) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 123709622395033) (lf 141303956054201))) (node (node (node (lf 6198790635083801870468) (lf 3391763) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 16644243480) (lf 128104447402149) (lf 128104447402149)) (lf 47833655337027) (lf 9445746397715736690848)) (node (node (lf 83418980732527781374738436) (lf 3424579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 102815008776339) (lf 3195259) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455803985946) (lf 186923151433748) (lf 132507192058031)) (node (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689374) (lf 999919527894007962) (lf 17181802684))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 1342097980676988962) (lf 102266661453876) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127007486173379) (lf 195719848296484)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 125358956118106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1062963875027697860) (lf 130307900334251)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 188022797295638) (lf 62129856946257)) (node (node (lf 55528357437477) (lf 2031751) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 69825498701911) (lf 17249067249)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 14630920282) (lf 2751782947) (lf 2751782947)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 128107132035271) (lf 1612349146650951718)) (node (node (lf 1261025489527685140) (lf 3490145) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 99517816152213) (lf 139653412798566) (lf 99517816152213) (lf 99517816152213)) (lf 53331750395977) (lf 15906726117)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 12685058221) (lf 136904298930391) (lf 9445818464107210014928))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 1035923583082487942) (lf 98966247473176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907840311491) (lf 12986944728738600452128)) (node (node (lf 12013756563) (lf 3277117) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 136904835916005)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 14698586323) (lf 62129856897071)) (node (node (lf 106113677893785) (lf 10201653272) (lf 106113677893785) (lf 106113677893785)) (lf 8523341871) (lf 9150593986187843141784) (lf 140754200232120))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 105564391079976) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648939) (lf 119311307530389) (lf 131407411994831)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 51133398294605) (lf 69826438225983))) (node (node (node (lf 647185) (lf 3227941) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (lf 8486430125394151096454) (lf 130307497681093)) (node (node (lf 47830836387863) (lf 3490133) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 16644784218) (lf 12550840499) (lf 12550840499)) (lf 7449731143) (lf 131407411765419)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 122610110881991) (lf 1657386792662171728)) (node (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933595545776) (lf 52232909938767) (lf 141304358969569)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 6912548903) (lf 15302008932) (lf 6912548903) (lf 6912548903)) (lf 46734412128323) (lf 9371954918371161194702)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 139650460008506) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571348) (lf 16644964464) (lf 846777897163571348) (lf 846777897163571348)) (lf 101553310987325458780586000) (lf 15906726061)) (node (node (lf 8191210140627843104918) (lf 1916933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592315) (lf 136903762043033) (lf 9445818464106941382832))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 29138736029715) (lf 3375425) (lf 29138736029715) (lf 29138736029715)) (node (lf 91277957943850287122169894) (lf 125357748158536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 10404224882845128286226) (lf 3441009) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184537) (lf 14430134467) (lf 69826438291503)) (node (node (lf 8264866511433774596240) (lf 12080701492) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 122610245066955) (lf 1040475))) (node (node (node (lf 1286289) (lf 3375385) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 119858042454056) (lf 128104984289417) (lf 128104984289417)) (lf 98531217821735768159698950) (lf 15504007331)) (node (node (lf 117108525703317) (lf 3408201) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 123159664394326) (lf 35737416605737) (lf 35737416605737)) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 2214830107) (lf 3506559) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 118761551708308) (lf 140203773452495)) (node (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 35738221944865) (lf 12839366271999406604316) (lf 141304358756543))) (node (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 128108474179749)) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (node (lf 12550824083) (lf 15705309280) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 11658617006051033448476) (lf 122609976533143) (lf 1657386792661942320)) (node (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 9445602263833815416992) (lf 123710025195735) (lf 17249018097))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17248821441) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 13422362641) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 105565599039546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477220814650114056) (lf 1062975421309026468)) (node (node (lf 711652314142883974) (lf 3178845) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 169328817643540) (lf 15705342052) (lf 169328817643540) (lf 169328817643540)) (lf 14966972615) (lf 62129722662957)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 999917878962077846) (lf 132507192107185))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 16107044881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 1843297)) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 123158187999296) (lf 12684992677) (lf 12684992677)) (lf 128107132035209) (lf 131407143297191)) (node (node (lf 119309428007063) (lf 3359079) (lf 119309428007063) (lf 119309428007063)) (lf 20804255782) (lf 123709085556937) (lf 16175177901)) (node (node (lf 35736342732825) (lf 2031749) (lf 35736342732825) (lf 35736342732825)) (lf 4362592287) (lf 119311307448473) (lf 15168323762))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333091880732491784) (lf 126454038577176) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8412670172895966150788) (lf 1013431976446263456)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120665752) (lf 1744981) (lf 132507192090799)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 122060489244826) (lf 2097388))) (node (node (node (lf 1679493) (lf 3522841) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 131952670539816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 7822230218758660702340) (lf 3162443) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494582086001678942224) (lf 16644751446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 131407546245323)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 52232641372183) (lf 9372026984762365821102)) (node (node (lf 29140078338083) (lf 16107044871) (lf 29140078338083) (lf 29140078338083)) (lf 1441187618913386528) (lf 69825498701915) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 14362001425) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161600707) (lf 122610245099727)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 119859250413626) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 196819964190790)) (node (node (lf 13745439023113) (lf 3408225) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447603) (lf 15705358438) (lf 103916265447603) (lf 103916265447603)) (lf 1712209) (lf 16175177963)) (node (node (lf 14966595743) (lf 14630821978) (lf 14966595743) (lf 14966595743)) (lf 12953559221) (lf 136903762043093) (lf 132507057856721))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 17046683665) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 53332555735073)) (node (node (lf 10403111059) (lf 3473723) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3506535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 87046200935750735069642768) (lf 1105937) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 136904298930329) (lf 136904835801273))) (node (node (node (lf 7379382255801213173892) (lf 3424531) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 1153045214162190496)) (node (node (lf 86321931657363) (lf 3457347) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559987) (lf 186922681532436) (lf 140203907735759)) (node (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751483038) (lf 53332555817045) (lf 1933500))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342104577880981547) (lf 105565196386356) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 127008023044291) (lf 1603340847750348836)) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (node (lf 8855234388183685070992) (lf 126458467762266) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1695823) (lf 130307900137643)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 188022327394326) (lf 62129856946225)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 53332690001951) (lf 17249067233)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 15033171985) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 15704997946) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 131407277777123)) (node (node (lf 1261021641035644936) (lf 3514795) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916265447573) (lf 16108044400) (lf 103916265447573) (lf 103916265447573)) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 12685058205) (lf 123709622509721) (lf 9445818464107210014896))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 102264782405656) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 14161240211) (lf 3309885) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 14295916739) (lf 69826572574799)) (node (node (lf 123705863938201) (lf 11274616839) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 9150593986187708924056) (lf 136904768684216))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 101716168319113) (lf 109962437656616) (lf 101716168319113) (lf 101716168319113)) (lf 47834057990211) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 16644735060) (lf 35737416622121) (lf 35737416622121)) (lf 6241787981) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648923) (lf 119311307415701) (lf 131407411994799)) (node (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (lf 35738356260913) (lf 51133398294557) (lf 1720444884026638398))) (node (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 8486466154191170060422) (lf 125909316706469)) (node (node (lf 5838675991) (lf 3539285) (lf 5838675991) (lf 5838675991)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (lf 7449862223) (lf 129207851638955)) (node (node (lf 846764701413228692) (lf 12080685108) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738221977645) (lf 122610110881943) (lf 1657386792662171696)) (node (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545760) (lf 69825364451415) (lf 141304358969537)))) (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 3154436131) (lf 15435874321) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 109964048269376) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (node (lf 828761849185206420) (lf 139654083887216) (lf 828761849185206420) (lf 828761849185206420)) (lf 101553901283135817486237712) (lf 16175177957)) (node (node (lf 1318945) (lf 1917061) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 123709622493385) (lf 9445818463007429755056))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 117657945423896) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 46730922074131) (lf 3408193) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 14430134419) (lf 13503584176538181550126)) (node (node (lf 8265006124671624773776) (lf 12482723847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117051) (lf 122610245066907) (lf 1040443))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 15772442819)) (node (node (lf 117110136316053) (lf 3424585) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11806208975238779502624) (lf 12839352759550854397980) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 15704948788) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 837768498751226002) (lf 131956428636256) (lf 837768498751226002) (lf 837768498751226002)) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 12885991488) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 999917878962176198) (lf 1657386792527724592)) (node (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 123710025195727) (lf 17249018081))))) (node (node (node (node (node (lf 1204357) (lf 141303956250849) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 13422960712) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 123710025162911)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 1062977070777794724)) (node (node (lf 963857191877664902) (lf 3342685) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 169328347742228) (lf 131956697071716) (lf 169328347742228) (lf 169328347742228)) (lf 16040714439) (lf 1639371844329504812)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 12685107381) (lf 999917328870719638) (lf 141303419363561))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 16107315312) (lf 96218610196643) (lf 96218610196643)) (lf 97926090784102505085681668) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 125357211287616) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 1071984270166999238)) (node (node (lf 101715631349909) (lf 3408231) (lf 101715631349909) (lf 101715631349909)) (lf 20804255766) (lf 132506252353737) (lf 15906676941)) (node (node (lf 53328528777241) (lf 17046683653) (lf 53328528777241) (lf 53328528777241)) (lf 8523358271) (lf 136903762026649) (lf 141303956185305))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 15704719384) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 1153045214564909216)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 864796144299262110) (lf 122060489179290) (lf 17181802684))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 16644374568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 195720318328900)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 131407546245291)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 846779546229620890) (lf 188022797295686) (lf 9372026984762097385646)) (node (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421881) (lf 53332690034719) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 14362484822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235342531) (lf 140202699612375)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 123157785346106) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 196819964190758)) (node (node (lf 18143619768329) (lf 3440993) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740197) (lf 131956831289446) (lf 101716973740197) (lf 101716973740197)) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 12953559213) (lf 119311441764505) (lf 141303419347153))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 17046839422) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 1585320401457348688)) (node (node (lf 12013723795) (lf 3178813) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 16644571200) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 1071983720075411622)) (node (node (lf 7969822186296669536392) (lf 3539303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 8855446076609906933904) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 1187975) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 136903761928345) (lf 140754200363224))) (node (node (node (lf 7379454313395251101828) (lf 3522835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3490115) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3309947) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 1531274456545656852) (lf 140203907735727)) (node (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (lf 1144019871287591070) (lf 53332555817037) (lf 17181802684))) (node (node (node (lf 253969) (lf 3391779) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 130307766132963)) (node (node (lf 47830433718291) (lf 3424597) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 15705260122) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436465223) (lf 131407411962059)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 1540282755446259734) (lf 62129856716849)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171361) (lf 69825498701903) (lf 17249067201)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 15033573472) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 140202699579599)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 131953878499386) (lf 11879686315) (lf 11879686315)) (lf 119310502125705) (lf 128108608643271)) (node (node (lf 1261025489527685128) (lf 3539297) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996881045) (lf 2031850) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 14966579351) (lf 15435874309) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 136903762043081) (lf 8892402629997261095088))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 1585320401323032608)) (node (node (lf 7748434236364146507923) (lf 3277119) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 14295916691) (lf 69826572574767)) (node (node (lf 123708011454617) (lf 11275395112) (lf 123708011454617) (lf 123708011454617)) (lf 96114251527134608856825886) (lf 1794139) (lf 1153058409375531192))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 15772475619)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 981886983818403986) (lf 3441023) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399583387) (lf 118761551708356) (lf 140203773485263)) (node (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (lf 35738356260897) (lf 53332555767885) (lf 141304358887647))) (node (node (node (lf 1302673) (lf 3326245) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 123157382692916) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489772093574) (lf 130307766132933)) (node (node (lf 47830836371475) (lf 3359063) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170899) (lf 125359358771296) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 122609976631495) (lf 13577312605488510795824)) (node (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595480224) (lf 69825364418639) (lf 141304358904001)))) (node (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 116561118134336) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 128108608413863)) (node (node (lf 101715631349911) (lf 3457381) (lf 101715631349911) (lf 101715631349911)) (node (lf 846776247694688404) (lf 17047683198) (lf 846776247694688404) (lf 846776247694688404)) (lf 114912858317001) (lf 132507057823949)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 136904298930389) (lf 1859795))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508196) (lf 119856968712216) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 7822338331541218279556) (lf 123710025113761)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 15705112648) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 10404369013426501156891) (lf 3482023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 864792845361676440) (lf 14698569923) (lf 132507192090855)) (node (node (lf 8265006124671624741008) (lf 12483354682) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117039) (lf 122610245001371) (lf 745531))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 15772442787)) (node (node (lf 117110136348821) (lf 3457353) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 126458199326806) (lf 62126769446957) (lf 62126769446957)) (lf 14027432139) (lf 9150666052579047833768)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 117112082825364) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 1826911) (lf 140754603065566))) (node (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 1062977070778040516)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 16644833376) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 13422362629) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 8191327264458147414166) (lf 132507192107241)) (node (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 140202833862875) (lf 17249018049))))))
set_option maxRecDepth 524288 in
private def p2160040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a42634cbfb1305319e397868e98cb30fc43e4c638c2e31863ad87de98bf119c3534c5d9792242a62dc021003e007408c830b18b3312442e4be58fc22f943f14c578596022262ac8ef0c6e314e410890e98a31ae43d74c4f88921a32626cc49117922be4578378981f008400e86d7181d312e19787b2989325444494c47871a304a5e0c021003e2f02617c023003a30bc2448c458a32267a621c5fb0b012ed6010801f176a1eca616c5971859310646d8c3f92a2246a61ec72500d930ee1928b3910f5218e48a886298732e6c4854c378da21eba61ac4370aad30ce44e8c3192aa22ea616c7af04222e7c61648679292219a617c6b90da630ae6158996985b265c36b8c2b843625ba614c6d7179d309e1b587c8984b0bcc1b14869929a21a2611c021003a086c122899705c21ae44cf4c218da6267a60fc4c90b9130761c3836298372d0c3474c198a9a260a60bc8231101305630684c70b95304e3f787c898231ca40364c0f848225ba606c6c118170ce43d84c099126207c43e8240980f1d1c3f04c058b26202c3d74c0397922242600c58d0f692ffe2c687b297fb164c3f986050c9616042c2853b09f21ebc249847297f7008c00f854c97e322744148bf097f30cbc3d84bf78a62160a5facb3911212fce2ef858097e321ec1204bef8c22161a5f6c72d0d512fae29985c497d3209c44d4be786720ba41324be58c321d3c0444be3871e01b25f0c82511e52f7e3ff87b297bb1ff43d94bdb8a9a2f6648f8bd7927e23c25eac91511312f4e46d8bd192a223b25e7c3330f692f363358bcb96e2225a5e4c95512a52f1e4a3893a978b183c2c34bc388a21a3243cc94510f12f065da87b0915320a44544bbf8fde1f125dec021003e0c1a5ddc46717492ee621d84b0976f2ec44414bb5865e0c1c4b94bb38d661eba5d8c82511c12ebe2d187ae975b11642b384f50d192eae47d894712ad2ea619788090f612e9e23386aa8be717cc22c8566974b14c42c5858297470e341fd4ba1900e1eba5cfc4670d7e165c355879f0b052e764488b9b92aa24925ccc4230cd52e5e3f985ad0f652e56298858d0b012e4e341868109d210fa5c5c50717152e463ae850701112e3e13e86fe971b08a436086aa97170b3c0444b898fe21f7a5c3c4e3053a01b21acc35915f52e16170821b03da2e0e347823f124a255443d4b8189c61f125bfc7a306aa17125bec3c5078602225bdc74d16f31fac3ef4b7381f603e45974b49864a1a3c5a3c8a3168724fc495435986b22d2458044bb878a18643f3435986b212ec13d827d142e275c4c887bb168e2ba426484c716860064044815105f62dda5a4cb4916e52dde1b181990b892dd60a885c496e712ec1ac86f30dda1f2c1a78b470fc22c025b8c823123d2db607a832696c3108c2a44b5784360c925a2c0f5018a15ac2a58b3f96c223da1acc99113ae12ec13e835916862d145ab8afe86b312ec13d8a1713ae26441ac8b6d16021eec574814f02a205240448b3f166a2dbe37b85090b852db65a28b490f910d6625d8b4516da172c57487bb16020d643e686e70fcd0d661ac87cd0dd61e925b6cb450b922ba43dd8b0116da1f6c3e44b6d897617245748b450f762c045b58b490fc12dae37387d70f8d2d2e30a861301112d165a28b01142e26445af8b4a96d3207c449830496cf195c3d24b65817e152a5b1c45308462d465a8854916c320a44754b5d8d0a19fc366820896b722445a9c82916a323dc2b34b3b800a07bc59d4b4589760d5c13e89d713221eec57485c91687150429f801889772d145a8879f09762d0c58087bb0b922ba25a1c4bb168a2d443d0836706d2285c4eb8991078a2d0c5af86fa89772d145a887a106ce0da450b89d713222d1c58083c50786022425d8b5a96a32d1450b89d713222d445808b5d16861bfc5b0836706ca0be417d8b5300312d864eb8a1716a22c045ae8b430df226445af4b5d96a22c045a28a1713ae26441e2836506d20be417d801916ba1bf45afc38b16692d7650b8991097e2d6e1c5838900d92d465a28a1713ae26443dd8ae916a213245a3836705f20bec00c4b4787162d1a5a8c6fd166a0e2c1b38b4d8f4617225a2ca1713ae26445a8816d169a053c0a88b3f16b22d0c5808b47166a2d125acc6f90dfe0aa4271806c969b2d440b68a1713222cd45a64b51942e26445a8814516b12d465a88afe96b32cd43e64b519322275c5a882f900322d5c50b899102922cd45a04b519322275c59f8a1706c206445a886f90dfe138c5a9801916ae0524263806d01120a9c16581dc96af2ba43dd8b0116ab1fa43e44b53942e275c26484c515d202243dd83c316012d460c88a1713ae264416780890eae140c5808b450f762ba40a48b34969f1fa43f14b4d95d21eec5808b4b8f8a2d263f48afe968f285c4c887bb15d20e24260806c968b285c4eb89910dfa1bec32e865f003205440a58ae90f762c045a1c7590eae0222420c841106b016440ac8151069203e40780049683197426486fc967f197432f8018967b001459dc059101e25244194b3992aa227259bc9250d192cd638d871900d92cce26386130b852cc6233857c88bb11742618414965f08841118b2d800a01d4409894d10812cae42080749653102420286f6964f08a43554b2583ee0c72591c153000e01b2590c027014e05ac0a9807700d9) (q (ReplayFast.packedGroup 6 0xc7a6b8c7eb1a4135be20b855c9adb34e43d24d6b83da19a2647cc8f113920a641489531acd35a62cd8c829acf0e9c3ea4d65813602643fd8d638d721e6a6b0c7010ccd357e04d80951abb119c35f8597095d356e2cb87b49ab303141834d578dae27dc6aac21b0d1d354e28c862e9aa3255c450c9471141353e4ab8d4d928e24a26a5c1ed06062f2c5cc4d498e5e287c5118d478cae1bda6a2c70d1445350e110868e9a83114c28c856711ee20a4485862e9a7f01744b481cf041134f647f8915114934ee3288a229a73004c00a866091db086c4fb481f903e23b269bc09b012a01ec4d7805f12d211e422284aa9a433484511437d86fa0f42660c3071982226269ac1ed061534ce35986c5143e289c10d8d3185c2090a697c0f5035615ac47b8829121618c2696cd2b104b23fc41288a516d934ae07a856a9a53016c4b480ab01cd349e4758d2581ea20a447b856a9a3703d4062856b1a360c12691c387078d348604d80990e82347e38687989a3b0b843ba4d1b98a6224268cc54102a531d663a86689a2f1cb43ef4d1586d61f32689c3330f6134460d086349a1f1fac3e34d0d8fd61f12685c95d07c2209e41388c49a1303d44f94d07942e14643b94d058a321df2681c39907620fdc1c089fe9a0310843334cff81ea33f61cd832699f720043e24cf9882e157a67bc7010f9933d610d869099e70bd417b801899e310943334cef8d721fec3d84ced864e045c675c89d12aa216a674c7e90f892f1e5e3885e99cf165c2c68a070846282a672c56d08fa0452671c1a50182044a409c94d102533860d583e49083210403a4cdf81ea15b2148c29105160f9266ec0f50651336e48d847e966f114c28c8773126e255459b4cd983460e941f14cd7818a153266ac36d07c1334e1b6830299a31b0c353483390660162667c5df0c9133360f68b98998b177c2f28cc49997005c2664cc9818a152a663c4230ccd33162e18a1290232f6c333480f9022203a661c4530acd33065f0854a997f03141824cbd8846199c5ec8548982b14e460a4cbb979619a2472c94911c932e620284e108891c96401872497c70e445f14cb789ce139433f4cb5845a1aa2659c7270f8932c65c084ca995f1f7c3f183c11715326e2378c9a995b32b455c8593156932b62cb85a915b532ae3a5879a995300e401e8587139d32963e287270e523292653c64f0d051c963e287250e4632960368ca387221f22650c0410231327e573858d15ad324629c85c297ef119435348939922224a5ebc58f17ed207e40f890d0c61237e46f8bd70a99327649f88de99371d243534c998e0219fa64ac2f316cd324e2f08630991311243574c4584220c9260cc2b107c522de4d1884912d622dc60c4c238e5e31a260cc021003e30646228c8312e60c1c449881f0f6621f419d833d12f6308c4b74c83866a1eca60cc0230042007c6108973060e226441287af11e63062610c3350f6122de4d187ff12f6008c010801f192622dc4b983071126320c44b48b793461ffc4bd8c9319121ea43d387fd131e21244b580eb12ca257c011801f003622dc2a6898301ba04bc610804e9913008c01088ed11e2320e40f882310fa247c641866b133e264c3668c8912dd324e6498c949833169c60c4c9593461ffc4bd884912d6008c00f87b50b4e16bc2d6859b130625fc4c789870a9a23ac41488f712a632544d383a70bd6266c2b387d50892114c3968997192f195c3534c958fd2268a649c9a30ffe25ec424896b0042007c00e8335067a25cc4b783071126207c43e87fb190e267a622c023003a169c2d785ad130625fc4c78bfb11da23c440f882311b6247c622848897131d045c44c238042007461147798e021de2648c95110f931166418c44991f255448c4bab9756159a646c94711f5322e2f58b3f0acd314e4aa88f6985714644778c530c5d30863668c29132625fc6388c3f184122de61486bf185622da611cc2304813226010801d190f0b841224c0f9736246245bc6cb116e303a641c6c5190532162cd80dd18f714c42ad48b798f6264a422c845126622da458c94d116131a6229868c988714cc3d248818ca21e92424c88113450c8e19183e2903b01d440e8848910303d44404bfd8faa0f8c3b786349783146431a491b924a255446c488181d6261c48d8881131e164c5fe89a70f76262c5dac5391885220648d8023003e0074440858d0b2e260c4bf854d11da207c42e811903562f044bd48819236007c00e8c85023206ac4bd8bb5112e22644118825110223cc6344c858046007c42e8861103e208c47688811831246e3ff897b12361ff44c7491b92be008c010801f003a006c0d5811910ba207c44988ed12360c1c2a68973130614c42c685830aae156c20180d700320bd43d28655190731c44c94c5598aa153a617c8ed12a224325e0cbfb11da23cc40f882511322f04610c8db10fa008c010801d185e0904244896f0a323082616c62d09112ff64b2895f0c0a16143d787e30fbe2e2c34d818b17f922063d785310b061124011801d1102237c242897f185a303a640c40308e51a8e35187a498ff177c31a4c7d870e1f3263dcc6518e131e60a883688e3f1c7c0364c77871a1f22442c827110921fe4a3887e98eb2f2448c4c738bde1f52638c023004219aa637c43b0cfd30f63918c3c98db1cbc3464c6b88a6) (ReplayFast.packedGroup 6 0x3106034806b072d2f9618e831902e6038a5c9cb9316f700ac341479989ce14a22a8c5510f3201f403f89bb16f62df4687870d13c52df61c68d2296f71e643f887e10e82278a5a5c39b06491e665bd8b4b0fe22f943f88b4b0f0a2dec5be8c410e9e0b043ef86051c8e38ac3cc870d152a1fc45a5878516f632a4620874f05821f7c3028e471c561e643868cb18f7e2bba620cb7b1696022430c87f11712154462086d30f620ccc53e4c4196f62d2c0448619196206543f88785188214ec23985850b360f046ef4b4984362d226efcb4b0fe22dec04486190fbe2e243f88d0d0f921dfc3d8833f072a267461e4c418fe218643ef8195172a2e245a58b7b16fa0e6465887851bbe16042c3859b089231043e248e191c22454496868c98831cb4380871d0efe1ec41998b0514c639345678abd148a108c020866718821212726c21b1b1532a65bd8b4b0fe2158c30785390fc61f7c654874f011234860c885c48aa332c45bd87f10f0a2d2c2b182ff0aa2183c29c87e30fbe32a45be874f011206546ef491f8e3a1f122a8c91f0aa132c65bd8b4b0fe21d1c6f28c510d721f8430c85730d5a315e01d8c56923f2dec5a587f10e1a1d0468787e11a420d3c5be86fb002232c22a8cb7b0fe22d2c2a8891f1c971d3c724c3c30fc1247e4f1891e96f7185c5bd4e4595122c8e3df8ac88aa31fc43c285510f91226e013802b0ab91e162cb8c368aa31fc45a58d210ac63434154871d0e461dfc3d7859b0b26154430785390fc617140c8816d164515462a8874111362c143a3836b08461e145768af9148a173406288f30a9134865a587f10fbe1f8430286170c32348472287af0b2e0f1c1608e478f2a1e6c39185289c8b1fc45a587e10fbe185c30c8d210d8a1b4c715836b078e0b043cc87010e1a2c14721ce3f14c539066a58abc9c7714c42c6855a9c571e343e24d21877e0e440448963187a1f125a5c7f11a41247e0448b7d113b18643f147858fd634343bf87af0f0a1c041b5889b0846352c3338919123e255449f8897060a0c0c06281df136625b4518804d04c2084444e489b9a1a1c8c1b5874f0e9a1d044c08cad138e28e461e80c502da0c145a5889b156e231c2e688f50a9515463a3874d0e9e1fac2a88e2b1a1a38b471d877f0f5e16343a08ae09c7f07b471b8d6a9c7727ac57280890a62156c71d855e9c7b27ac0444e3b80fa162c30c8c810fc606542c34e2b8e822b426efcddf0b0d377600a80171bb915463a08e2b0aa22b425a5cb4b082317142e38411099915463a0874d0aa2343471687230a66157c0158e33187a38e60b685c88aa31cb43a387411a1a38b42a885611c722c32632cc65048138e658b859f0b462bbc55f84531256178457d45518e5a1d1c3a08d0d0e461dfc38087eb082e00ac61e838b0aa238d471c87af162d20fe4a4883e9c732afc2d18b168aa300ac17f8b110f5e168c2a88441002a005c2048ddc9c6f2f2c1814e3588a638ba719c405099938c657985a3156d38be3468c0f0ccd38b60138173187938ae3a08b049c53009c015855e9c4f07a4712c3750605388e2a48bd90cd5378e6f185669b17362c3494e21884611fc5e9cbd30a91387e2f58d669c3b1cbc6b34e1b8fd21f7a70cc7f10f5d385e3688de09c2b1c04709c2e10ef9366604d80950892114c6cc4e1184361a4a706ce0d13fd33ce4b489af19e52ee62d18bb891df251c47785489c1f251c477491d928e2472706c7bd145d217e4a3885e9c171fd43d94e0987c230cc1934e078dea172a46ec94711b9366e2c58d9a9c0b22841934e038f7a27fa453c8c7114d380637a83689bff1cbc6feca1f1bf7195c5114df980ee016c6fbc0b302a5365e3898d969beb005423681050b0d37ce3a887de9be314e43d24def8846153a6f6c969135e33cc3d24deb98da287a6f4c519035618da6f3c1ed060d37963f587470fbd378e5a188fc9bc3026c04a89af00f612bc258842d08f1377e2398015002e103c6eec2fd0f49376e6e888c09b5f026c04c8dae9a07026404b8d02918b231446389170c6137664fb86d7095d35263968d489baf0e9c1934dd58d661aa25dcc6cb013602545dc4dd392b21dec6e8c93f1279373e3fe864a9b9b114c6e5c51908fd372617987a49b8f1fa45d94dc58bc235026e1c2f70f49370638e809b01321fec362879c97ab14c42be48f391e62f541824dbf8e26288a6dec0f51a560e9c69e83269747026404b832f174536ee00980170a8536e659c88ea9b6f0dac3e34db58d6e19fa6d9c32716e60c92421c84300e936c62298cde9b5f1cb46a287989b5b359439f8a229b57243c47dc94711f634aa6d4c4531257159c47e893f12561a326d3c399064d36962f08d2a9b471eec5174da18e5a1e626cfc7511445244e48a89129b3b01dc4d780dd01ae04126cdc531166136662548a069043208405c88950609365e3d184c916820d7c2e54d95812e025419a85a71b01364e10d8d9188a6159c411c8fd104624ac3484d09867634241934d8f81d615aa6c6cc531215362e495882311460c926c4c6ff1445361e03b89af02360294082495392a636164aa89369b071d9c37b4d8181ba04ca6bfc885048935f636089f6971f197c5c74d7b86d61c043e34d7987321f826b7c0b91add35d61cc8d750ee9227644e8925064a1a3c6bbc3991aeb1cb43f04d7381ae))) (q (ReplayFast.packedGroup 6 0x20403e86229d831e1c3c586f69d7f14d432e87a49d7b15ac75dcd3d06513ae60cb81089d6f19643534eb585ea1e940e883189d670c6c19082f50415013e04a804e964314cc32884350992157c37b89b30b921c545904e71800e002417e4df581ea28fa4f7c01703b2132c37f49eb8cba197c00c49d780260bdc4eb49e780d2054a4f1c029004e0c824efc03d00761aba4edc6f90d0a26be0e689ae93af035c4e9c31d06360a9410549cf8882155a4e5c5a3138f1afc3da49c383da0c0a4dfc39b07bd26ee2648414936f1b2c3da49b38dee0a7437f49af853208224d6c39b043625a6192896398660f7a4afc21b048634ac022495583d619a2319c633127a1df24a8c53b1be900664d08018929f26244a7494d930a25324a5c97d129525264c88948928f26944a349459352251249fc99d127d24ce4c08932922b25d448a490992da2422481c999120523fe4ca88fe91cf25c447348cf92f2233a466c98d119902264b48088919725a446548c992ce232201bc025006d00b64b0802c9173006c45c42bd805239c214bc2bd052d013e012804e80970094025404d804a0132022c08d0089010e0468042808f02340234045805e0112021c02f0085011e01780468113258c044401180220222007c00f0111003600680888033279c00c494f939e00624a6c9cb0031252e4e180189293275c00c494793d600624a2c9ef003124fe4f180189267271c00c491593760062484c9b30031240e4ef801891ff276c00c48e7936e0062467c9bf003123364e98018919726bc00c48c9935a006203fc07f003101f603e8018807b00f400c403b8076006201bc037003100b601680189173257c00c40818102006201cc0390031016645c8058800b22e40024877917221da418c8b9106101d648480749033242440c481b9266206a40bc945102d21ce4a2887290b3251442c4853928a214a417c945105d1f064a687c0918f25344734851929a2142443c949110d21364a3884c907b251c41e484f92a2213a0e4c9510391028e4a880a2911725544814847918e211a41cc8c7107121964638864909724544254871922a23fa200c93f08010aee49f82ba8f83252c3e0486f929e1f02200c8cd0801213e4648400909b232c200484b919e100215dc88b0575072643781c8908f21c40e440a39096028a41ec84d014520e642780a280eb211c03a4059907a016241bc83700b1206e41c8058800b206c00248199032001240bc81700090ede39783b696e700c45b94b2f80662cba6b6c0b31ad937d60088df4995f00f46574e8f8ca23a3a70bc5a31c2d1ede19e87b698631ad46184eb18d9a302a734c33d1cd130761798c1c972300f45c840fd806203f2172c09105c906b604781ac8197007c06541f1804207c20f9c02103e50896019822488b700d422d4429804610a2213c023084d146e049851a971b196c5c64045803a0112021c01d00851476049851c808f007402340c9803e03226adc6cb1ab539c614c8e708f971ffc3e5429781320a5a5d1c7ff17451e6604d8798990300f4640452f813614ba23cc03d08f111c601e847088eb00f423a4477807a11da239c03d08e5110e0158442809f00dc0274529813614a2296c09b0a5914ae04d852a81c3009c07040e5804e0392071c02701c5039e01380e685db026417642eb81320baa178c09905e106e604b81b8837f025c0df404b806e012a0e0c0970381013601b804c8377025c0dd4b8b807a2e2a082c0390209041e01c8106846700ec119422f807608ba084c039021110fe015843e81d3009c07442ef81320bba107c029041d06f604b81bc846300ec1184235807608d2222c02b088911060158440888f00ac223420d80520832105c0290415082601482089ce7009c7394e3389c238ca65cc02b19713abe36687b49d5b07dc1008280852f0a5c1774eab83560f82754c46f0d5d3a9e1f387c89d4b131c32b87530ded3a8e32b86ae9d43183474fc4c70b853a7638987cc9d3714e42be4e9988061aaa74bc04902653a561088e9388921aaa748c6ed0b9122564a388949d1f1c5437b84e10cfd1c460c983628e1f1c3c388806c9d1b09d41b0483f907e01d2745c29d05013a262ef87e29d0f18143f1442b890e12241ff842a9d0b0ae415b83249d0717ac695483b80b2242441d492988a6251c494868c927b24f449f89109d0303d41948d3d0add39fe3ff8e7a9cfb164c3d94e7b87021f22446c59b0f65205607583289027204c00242e385c6016440a888c9cf30abc15683249cef09ec1b048d3929a234a3e5c3810f9539d636b87b08f6f1b5c2d787b69ce7029c0b580e69ce307341064e6f809204aa736c1d503a60d82735c72d08921a9a734c0490b5e04c266eccdd1475399e2d787b4908b1d443f343b78e621ccc03a8845076d399636b85970f6d398e13e83609cc31eec5644e5f88be160a72ec2f306c1396e20b866a9cb3117c2be4e578c1e1f9a6c2c6cd0f6124966c289249cab1b5c6ad4e538dae1eda728c6d70f69393e26284149c9b17ac2b54e47887219fa715c36906c205b45ac4ddf80ea20fc41547218e261be238fc7210e3d35b605a8d6c9a4701a4033872a9a1f14cc3e48beb1953170c154816d170201b2618c64f08ca1aaa1e5c19503322e521e4c3cb01060f2247bc1ab1a560f8461888f689df17a431a84ef0acd) (q (ReplayFast.packedGroup 6 0x1b3c02484ac9daf1e8476b5053886e4012828c00f002200e2827c5830a0a3202826c5071901412e20b8556979b2f341834fa5812602347d24fa38172157c5684bbd90021f2200fc01f003a22dc5de8fa312d5412643289008143219c050504785b20f7a822c7fd0ac2193432384fb09ca1ebc24d852aa0870aa41cb5041891a100c220503f8dee40f620584ff08e140ee4058f698b523da281cc6070c063d3a81bc50d0c9540d6017803313b240ce0f68240a063024c048877a98231c9c608502f9ef607b450c502d883e11fa815c027005615844c25029812e026c3265027806a00c42b650258bf6191a811c4250e063bd27ddc64f1f752cc62c88b309f0b3e147cd50218e061df280fc1ab07c540763828774a03708543474fd38cae1c4c35a8fd30df14066202901789c21102809c5c51f133ef42af4f858f7a29a47c4900b0ffe1fec5588b1d06da0b8480b8a690ffe2ac43fd8b1d05c20db48098a690ffe2ac41b6830303be2c6438986511f0a1a0280bcb0b20263bca80ac82f106d404e62488bd137d40464138916a01f14642298567201b3fb423f500b8f7a2c7a804c62f02f618da26dc51709b61dca7bac1df1ee9401e2258566a00b14c42c58556a007027c07e50018b1e156a7ffc2af04853ff6299855a9ff714cc7d04ff98b5e26da7fbc4e10b913fd634086850d9610fa7f9c5310a663bb27f8cd53156d3fbe0498ee49fdb314c46c4feb8b361ed24e3c5af138d3fa628c877a9fcf165c5984fe587423f8e1b68a129fc313e42964fdf9d9a17227eec36b06093f6e2d18fa09f833f042e14fd98e1619fa7ebc6851fab26bc37e4fd3935e1a027e8c5d91f9f031c2a54fcd8a2e18ba7e5c6b10c9e1c743404fc986da3aaa7e3c65f0f493f161b58cf69f873ef42e44fc1832617227dfc63509aa18c27dec16b014e038222dc041090e116c2444f0b806a00bc78589c49f771ad462f4fb99e822caa7dbc449090d3ed63898684847b08f43494fb38086121a7d8c9fb001a0044007891482fb14c42ae40a182fa028409e4faf8a1e113c2404fad830a17a45954fab801e239a786c00f128d0a2678680ca838f071c144826a9f53027c2b54fa78a1e18d2424c01f003a212408a4fa5891228127d1c89910c604527d0c43b0aad3e7e21a85569f3b02fc184441b907e106c5954f899f123e6e3de8a829c731f143e485331c7232a27ccc42510813e5e53f872f14f5204e0618118883720cc20d88129f2b1ef45804f939e823322616c89910c62f8444b8c9d018a01042118b61185a32827c8c6510d013e3e41f8b2b1086205c4198f4108353e360e9827e97e703ac5f94f8b90fa08fa7c4c7bd163229a44d48a2f1dfa2ac41b68f2116163be471f4f8786da3d6a7c2c6c50d662c744d68b129f0716bc7b44f8191e6152a7bfc59908ce160a7bec4230a993dee046809104893de615882b7047d3dde41f8b2b10663d04212854e8837106c2a44efb864e3a1477d80fc9eeb105c3424f73921a354a7b8c4230cd93dbe2cb8f089edb1cbc5544f6b818a37ba7b4c6cb0f5d3d9e4c4896d111b0cec4464f658e262aaa7b1c9950e2626727b0c5af1e113d7e2cb84b09ebb25f459a8aaa9eb703147558f59989a0c127abc65f04e61be27aac36d03460f827a9c3731ea3031c1824f4f8022003401d4f4d8ca21c5c3424f4b808212227a4c7030a2e1dca77ac1ed0cd938e61c88be3170213a42e48ef50abd32a63e487c519521712687c7c90f8a0aa42998e291a1e38e4389872700da05b40b985c90abe3d1e2808e329c731f243e282a90a6638a46878e3902e601b45c085c91deb029c7664e39855214cc714855b0abe168c274844100da101471c45d38ba63bd27a2c73f0d4d3d0e3898b189e8317642eb883490c332744304bf597ea3bca79fcbcb060d3cb62eb8f2c9e7b2a9c3598aa89e7717345b04f398e023412383c70700b224c222dc3ff08b53cde2c687ae9e6b28744ee88409e6707b46b74f318356045a6b7cc3f189219ac6b783069e5f163c2ab4f2d8a2618ba795c6830cfe0a9c1044f2985c23382793cb150a322afa792cc2f0a913c8e20b81df194d3c8638987c49e2303142e6854a94270b841ef498d942626347884f1f87620c9a78ec50708e13c6e32786b30d4d3c661708d049e2f1c7433f4f1581b61582789c64f0cfd3c4677e8aee9e1f1ae43d8413982722cf2780c5a71e013c3642988369e1714642434f098d7e1eba783c093011e18d2782ca130022003400788cc9e070db44d6c2e113590016214800511a93c0619d87b29dff1ef43df8af49dfb1f143e4839116693bee42c884291af001446b4ef98e021f1277bc5d71deb10942a44cc1818a3302779c36d13853bc63de8eef8f762a32776ceed1dde2ba42fa8ada9ddf17942f58ad89ddb2c0457385e115e93bae13886fa9dd3185c30c80109dcf13ec28284ae9c5709f47154ee58a2e14444204ee381ea15ba770c19302a906ee0c681ba9dbf10f43424edd85920b340ee4edb845a1aba387c27d0e1e1be276cc0870a023b5e37f89b304fd3b56282850108293b4e01e80390b05041e0cb81069da313ec2974ecf8a0a11e2766c19302a52dee0148b7a9d97146402084868c37186c28486210106065c3b3869b0b053b2628487671d8f020c3114ec58cbe187e17a87a48c37187c042861a9d87) (ReplayFast.packedGroup 6 0x2fcc4b6859b0fd226a43ff897d0ac61e844b3896116f61ed44ca833d11ce0b841d38f3f017e333448c8923187e2ce44138939064e0f8c3bd81790e6a3bea79fc1ed1e7e432a5f9c34d1a5a38244c287a117e63d9c2cb87a713022dec21189949ecf001c004800b069a1ff43fd8f67126643046968e09130a0314003800900160d343ff897d0ff6006436586d70d7e2654473890303da0b841838897182e434a7b3cbf3001634b470489850f420194014842321752fce0058d2d1c121e840328029217634b47048985000e0024005834d0ff61ff43ff80c51ece26044c88bf30f561e9c86d88e7185b07b46168306a1b7018c012802904c6099c15f82ee97e734b47048985000e0024005834d0ffa264406287ff12fa06ac3fd80191ece260428c8bf312422264182836b1ac21f325f9c7a310c6244c0898bf30c693d9e0058009000e165c86086cb0dae26544738bcd83da2f321a6cd2d1ece1ebc2c989910016001c004859b12121ec470489850f422dec4ca8597018a260487190cb12e20ce44be82ff05fa439c00c90db0e5a1f241b5834d1eb61f841d389a8a1cf3d9c3d88d2d1c1226143d08b7b132a1ebc2cb800b000e00242cd8909018a438c8658971067225f42c989910aa226a41d38f5b06d61f1c386893ea1b714643e287c90e020dac3b9830517d2250a7b3c00b1a5a38243d08065005242ec7b389811a5a38244c28423000e002400590db21be242406290e321cb3be433350e392462fa4870cc270609437e2cd90dd867a1eca86dcf67130234b47048985000e002400588e721b307b4666892317d2427e61383029ecf001c004800b0d961b5c35f86d1132a239c481801903da3d9c4918d6b0e021f1c1b58303213e225c10d897d182e435e170823e9ecf34b470489850ac622145f48307018a3d9c4be90d585c2434e10d823ea1a307b471b8ef4a19f383c2a550cb999a260285ecdd11a0942a632487a70c8939c636290a9132938a62298cf4937f0b844df4d2d9ce226240058009000e1ff485e87b30b5a24243e48e2912ea0bcc4bc8d2d215b1ef44d44e2986d61e8c71489850016002400382ff1a360bf42ef8b7f215a23342fa89a8a17b39c43fe87c906d61f1438087a31c5226144c4800b0012001c18689152196177c85e89951a3625b419e8e3f11cd43360f682e120d622fc1ef50cb800e002473887fd0f920c3417e800b21962dfc46650cb8012001c73887fd0f920c3417e90ad0f7626a2864c7bf12f1431e1cc8b6ca17b1e8485e50bba1762652862c7bb1199430e2118f251aa54306015802500ca3f862568fe1096142fe0d5881f199142f60058065005242ee3318f631fe942e621190b783da388a85ac7510fc142ce04490b18eb22672857c6bf08e142b63f487e31c360b3c1e290ab81121d5c4ce50a98016002400386d30da2239c6a58980a14f109420e8b3ca1430b844734e719ce21ffc84f87c89ce342844d4800b0012001c8538e711229429e17990a58f7a25e2738d0a1135226244c887a31c5226142f5897d1b7a25b40308027004a002c00480070f76233485290a7025604b43d587c50f921c041b58e70a14f1e8c75c8109031e1712852c7a3037a061c84c85c49daf1d4c76b50a38a021722850c7e90f920dac3e28701131226443d18e29130a01840058009000e427c4be90a318f60bcc1a689150fc63ae484c8e71121203d40d58d2b21422402738c7a1004e00940058009000e04b409587ad0b5e0cf45bd898111ce26540f6842306062f2c3364c7ba13e01840058009000e39c41868c7b1a5a2422851c7e90f92427c3d1800b0012001c2ef85e11c361f8c466834d059e17140c883c6a143002c004800710ca229c0898327018a0e6c4ba82f3119d427e0048007213b0e341c082fc9c131e8c2c6889a9a5b1fa473889790016002400389e30f660dac1c6897d073638242ef8d2d129e18144c881ab0bbe002c00480070c1e16342cb8551119a26144c080190b9a354c808d01107c1382673889e3071a25f44bc839b06d61fa43d887b30f46002c00480071c361f8c167909d078e264404281951c12253c2cb85870d3611ca704c1ab01ea382284ec5930b5226244c080f5064e22944388cdf08a618ee4cc8751133907060e081b90c76426e0c587e298f71fa43d98027004a001c5cb8c7b0b363ae40959099831a06f263dce1b0fc60b3c1e38195031604aa2c4c58918f51c5e38b871500d9425e06e831a9047208c2b6491b9236121a84ac21b01ea114c0208cdf11fa240460b8865114e090c08b83d90655424e20684f908f1424622b84591659423e1c9839500d9423668787c921171f141c4838b09d201b2844c39906c5421e0a485c8a10b0314479854c8a4f149c2575083880611e2840c5270c9941fe07a8a4ca0fb0c9c5b4cb69113d41ee558839b153541e61b1829b06d141de0c38644a0eb30941b382c71d1541ce1028680a0971e7c8258666a0e33474837cc3f127141b61939059074a20fa835c91d0cd141163e287c90552411403684e70c8619341f79069831a06e2822c17102e64112833c3590f7e2a3a832c359151d418e50b800f001a252259dc1e716753d1632b8f44830b00d441a8184a0c31fd4446505f8ff23a1a82ec18f0209416e32c865b127d061627881851655416619382b50651415e05d8304a0ab)))) (q (q (ReplayFast.packedGroup 6 0x26943d786970f493b3e31f89a9000e002c0048543129e39c629c90c490f318fc4d48b7b12da001c00580090a86253c2ca8bb52189089643c82249b9f0b3c1e7463f96f625b4003800b0012150c4a786050fda446c4a3800b0012001c5cb833d1b9e239a2a1cb7b12da002c00480070ac644a42d69119067a239c7b189a90fe6446c6e78b7b12da44a400580070ac616b488c833d1ec626a43f987af20562614186802b004e00942ff8eb90a8604b489587a50c7e3b3c88a87c5095239c433786dca23718ec4be830d00c2002c004800707320e6c3f187e1119e182430585ff223544b613d83c306d1373e2d687f300ca1f7c3f1872d059e2d244cc8c510eb63c24044852b035e373a895c30d001600240038b67127d3d8e89487fd0c7625f41d3800b0012001c5bd896d0ac616b488c833d11ce44543e287011ec60c9410d8999176631444ca90cd00313d8e3fe87c5222a227c624830303da3d8a894c00b0012001c4a35127874a03ec1934f5186ee3d42892c5f7089e159a891c19d025933561cd8cd4a2431fb43e4511f86c6233a815cb7b12da15148155119804e0094003812f0266436e0c4810899cb1b043da4b7b800e002c0048b7b128d32865e88cc898bb17a47d34b7b800e002c0048ce5129e31742cb8981223a2dec4c890fd130a031431d897d03563d6c1b587c912fa002c00480070ff61e9c3d5801921b6239c1708ca107c6218c4614c5d8c7625f45bd8991000e002c0048ce5129e43f44c2911d223e3d6c1bb83750fd226a43fd8019018a06ac88c80eb01e203b462e91210c62177c2f285810a722332890c63b12fa259c4b0801b121e242c48b8e0f112a22845e48827060e0c9463983e3038a0b6420d4c5d92ce258400580090036001c2e68f41119a14e42c185810a0a177c308808905563b94595863518ba31ca88fc00700160024672894f223a2dec4c890fd130a18ec4be8c271eb5447631d897d061a01840058009000e0e641cd83a7119e26a43f487e10fc6183c30b861922373b8404482c906d144665bd8991000e002c0048ce5129e43f44c280c50c7625f40d5811310ba216c6248b39060a0c9c1b583a716aa26a2672c63b12fa2dec4c8830d00c601840058009000e158c07a8ce5129a440c46685e11b7a15ac4d489010fd2229c193839907361f8c3f088cf0a123b8430e83690106444614086e70f89339607a863b12fa06ac4b3801b018a044c42e885b17a2312459c8c5319920c1419390590ad615b42eb85d906ea06125bdc00b0012001c888898901ea1ff45bd80c5222a346c1828ce50bbe226449988630b52044c0ce864699cb0314842830511222264629886319c923ce06288f3199144462c9889b130a0314085863b05fe44541829111132a1ff488bc7b30f5e1b3419f511586d6444e3fe87c8a223164c44d898505fe225c5b8810b0c761ff43d987af067e1b5c4c0842321c9349e66485f51a4d18ee31d8381134a443e3ff87c8985b0314616510d822a33ac194510b8436114c740510986522ce4485510790121b443dc5105845e1aba1dac3b501e20c9a881c02b004e4406299855e9167206c4594ea18a723a82225c44b165940ae003800b001225342d0902aa1fb163444dc53111352dee0058009000e25342cf902a8c772dec87e863b0012001c00587ef0fc20ef41df83c112f2022430990f6a1ff1ab44cc50fd8c761fbc3ef50fb9986240a87cc4590d1942ae59c83288c7718ec85550f78f7e233287ac7ef0fc518ee0058009000e18ec4a350b187821fe430587e28c770f040058009000e1fd43f185df0c32065c0c689892162242469588fd12022d0c45380f50fea1cb4012800b0012001c0148329042218ec4b88c0d0672098c48186d70d1a114c4c0463b843618ea858c027004a0cec09550aba16242aa879c38106c13d561cf8f54995f1fbc6574c738e6a31ca878c3e302be0f7a877c7ed0fbd135626984d50a91057687783e102c205742a550ef82ce058c2a550ed8b321602875c35304fd43a616c8e850ee9439e2ff87e2a1c717846a950cb8eba0222860c8050f9142ee37683649c4b07bc71250ad856e0a4c420509b84f61be27b3c2111c130e9c1924d2d834e18da186c00b0012001c1868946993706640c9836498f7426484d81bc93c71d3c3a68088869b202c625430d869a25d418689e305e631ec5bdd0a513510c361a6897505e625e46968e09130a1e840058009000e0cd4199832f1212239c4be839b061a165c2c987ad130226445bd89950846326c00c82e10a32407c7a58bb11185326e696830d0b2e260470489850f421eb45bd89950846002c0048007069a25d419988e7066a242402085930f560bcc4bc832f12fa0e6c03180651b42266464d85291ece1e6c35482bf05d53d9e3a390ac9df71aac3a5822e9b43086c192889f114630fc60b8c9d1686199c12184890d1e1c04169850d1b410c3677d87a9069a25d418687c89df71ebc3fe8d2d1c1226143d08b7b132a1ebc1a6897505e625e4197897d0736002c00480070666239c19a89090ff626440058009000e006486082e11302407c28c8041084622fc5f9c8dd09110d36696834d0ff61ffc3fe8bf312da166c79f87a921823bec4c04f3f80c2009c0128133025e04040de4efb9a5a38244c280070012002c1a687fd13221fec00c851908f6) (q (ReplayFast.packedGroup 6 0x86c07a8999129e2e7c44d8981130a112c5da88cd00c225d4186802700520c7c1c390c8889701044618913117e237442f800b0012001c4c881ab0232112c00c85191e96150e2a3863688971fec6284025864e03ac03089750c7625f41868027004a002c004800700520c7c1b583e1033a04b448480f50356253c4c8838712f2002c0048007176a43da044c06112ea18ec4be830d004e002c004800700520c7418f833306d6239c1ef821b05c226644d08065900e3142030c63b12fa02244d483a708960184032895d104e4452032c44b16f625b401280270c7e262431d897d011226a41d38061064e03ac096819d224e44642a189910bd6259c4b0800b0012006c00387d50f763a1488a88cd117e230c8818895191a244c4c289a509de18c419e8b2b11ce389c7a040618896019431f89890a86264404489a90bd618ec4be83a716f625b40308027004a22944508871117e15ac07588790259112e31f89890a86264404489a90bd618ec4be83a716f625b44b38961004e009400d8595134a169c2d789851302112c44f88a511422f446248871122622fc4ab815d0ad64494796911f0faa03ac07d883502562cac0ce8c188897150c5bd896d0c7625f42ca8089135201941d38061004e009419380eb025606740de8187089625744138f3e889718ec2a180610b2a009c5bd896d004a18fc4c4897d011226a41d3832701d604ac0de8187033a03e41929127132226942d7898100ca17ac186896712c2002c004801b000e1ef43ea88cf1d0a0d8c79f836b117e22546468303224a159c0e2844a90f3067485081bc8b2b002c0048007128e165431f89890a86264404489a90bd618ec4be83a716f625b4015800b0012001c01485a70b5e0cf43d689851302239c43c8325043626646538995084607b44b8872d0faa255c4cec91d0cd525c63548657133921e645288a110e2255c66185670faa2664224872d0d59165631f89890a86264404489a90bd618ec4be83a716f625b40058009000e084419288a5114221c44ab87d50e5a26942b3893f067a1eb42248c97046101965bd896d004e00940058009000e21e40418195031604ac0328595045d019643c818b16f625b40128027032a04ac041863b00c6002c004800700ca0bac2cac33d128d019643c818b16f625b40128027032a04b40958177010a18ec4be85430c7e262404489a9074e26442f5896712c2002c004801b000e16544c091290b4e0cf43d5898511ce019439687d512ae256c44a88a1191a244c7138f51064a44947968217108121e631d85430c7e02245bd896d00c2009c0128007037a04241e78dcf025a04ac04382c1059644a43d580658b2a01944c0459596f625b40058009000e16bc4a340658c7e150c5bd896d0016019423d84710a5216544b8833d2251165631d897d011226a41d3863f13120bfc0058009000e08dc1a087ad0d5a1e6c481801908a6086c3978d8a811318fc4c4854313222dec4b6863b12fa009c012800b0012001c76788cf225231ec43c88a3114a3744438859507860f140448109025a04ac2d7833d0f561eb44c088e7045e432c3ef85df0a0a330c87f50cb80160024003872d13c60064859c2e11fd116562ca863b0a86001c00580091d9e233c8948c7b16f625b40138025219604b4859812aa197001c31f8eb9219542ce3d587e122221f8a2cac879114a21c431d8543000e002c004912918f618fc4c48b7b12da009c0128109025a04ac2d787ab13021f843f185950bbe43ea43cc63b0a8644a463d8b7b12da009c012912b025a04ac3d587c90c76150c003800b00123b3c467912918f6009c5bd896d004a44ac095812d0b5e0cf447389810b4e26143d687ab005600a41b590b3073221e419250b38fc21f8c28490b322230c3403180090106064c8888368a25744a4003863f02123ae40ca8b4e98f701843f48c7aa22b150c5bd896d0c7601840138025064e03ac88a812ca23f0dd4181828b07bd447611586aca2370dd41488302907302fc41c5115833a06f40c590a1830e3cfa767c63b05fe018c0308347072e428243cc21b1332329c6a589948c7f2dec4b6800b0012001c767863f16f625b40808025004e04b40c580610c76150c84c88791352432e3f1800b0012001c7b1c7e9128d3cfe31d897d061a002c004800707c233541b5911e90f318ec5bd896d0a8618fc0808007001600240308025004e04b484c887882fb163c0be463f96f625b40058009000e18fc7b1894c8c7f18ec4be863f13520e9c2a18061037a2dec4b6830d004e00940058009000e1eec466893f0a7244a42cd87a511023cfc0968657132a0cf4075890311ce0c9c0f6889f169230fc3978b99134224cc3fd8784a18b15ec254463f8c7e0dac850cb55134940ae80a80429ec7163c44d463f8c76150c03081bd00160024003863f223a251a31fc54316f625b431d8027004a002c00480070c7e0c9c075812d1d9f166c4a3463f92fa002c0048007114222fc1ef894712fa002c00480070b36154479f8019067a42822cac75b2195150e003800b0012150c4a7863f135216542fd90c48b2b001c00580090b2a39c63fe894690f339c42c045958c7625f431f89a9074e2dec4b68007001600242a1894f0b2a21e4075832711462d0c767857d08923d8c48189470016002400387b3067a33d44734f63861a) (ReplayFast.packedGroup 6 0x341c369805d00be1b3439586c100f201ec70d8235002e075432f81d30dfe00ac3d2509b88462042683c7010e5a1a3c4938d4d187e24ec33384231416112c683508f8132025413087ad04b9423616f8840a1170ffc2b350518f9a0dac1f24007800e4232822c007211540e6003908e9f27001c81c4f4f800e4142608c00718211c5e00387169dfb001c8224ca9800e32a2769c0071e9d38e60038e389d87001c77e470f800e1c3a715c0071c5501fe003807e9b13001c761407d800e01f201cc0070071020600380808077001c01d4ca5800e3b4a01ec0070079277e00389de8e3f001c38f4be5800e2f9261ec007187930e60038ca497c7001c5f14725800e1c925c3c007170d2d760038b5c80db001c0364b59800e2d6259ac00716692d7e0038b5e9807022c4b28bdb818a06ac4b081191f2620b40234b3b8816189403b807b0f461e84236861d0b9237e41aa835f0f921f5c6c4478f8f1e2cec2d189469677001c01d803d0f42426c35589030f1e24cc59d87c9128e3b3c2d3859f0ff61ffc3f4894f1212252400c894b128a114c28c81ab0bd631b461c86349677001c3d18c0317b639c42af88cb02e62cea84dc78f17b6300c3d189470b46169c3d38e710f92157c0b9909a9ce313a4220478f800e300c4658b3b000e300c3d1855709d22f6c22084170ab623fc380803d006e036c0b989090f921e3c257878b0032199c4918827128e1ffc3f487fd0dae252c4a2894911ce0b841d3901e8f1f001c60180810f1e39c42964bdb97b6300a850c4e30999427661f8666a1370c440704ecf800e1e8c84d4c038f8a300c46689470fd23b3a7dac4e109953de614d90ea9ec70a841774c03800e1f143e6909d12963ed400c87a100fa3de42ef8f63134a18e44a28ffd18320e9c8528c030fa93d8e003807d0f9a3de43e2909d1f6a3d8c85050a586d602e418883051229428600387a300fa02044068623213716347694fb58f8a1fec4a34f798f4617145bf8f3f82da054a767c7bb1289362e14c827e9833001c60c4ccf871a1f3449f8b7b96f6251a64bc6570ea21aba60cc72d0e5e277c4814b7b800e232c59a839516aa2dea603c31b063e0ccc1054b7b800e232c59a83950e1a1c6438d87130e0201f403f8945180e0f3c4a583a71832325c18d816b183a2dea64bc007072a006401e803701020cd4199890911ce082c170831f01be11143e487fd0f56252429684a9203e24cc85e88c098f717ac6de4c19928a0bcc5bd4c07872a443c4a34995800e26525edc713127d2dee3de88ce96772cd449f49e38bf20eac3ea49a98bd618ba4d2c7ed0f892626212841d167513c62b684f10ad5255633489551311268610c8f790d1d2666079856b02f6044a31fc56b0c7e044a4cac8051df926460f5898983c62cf24c2c1e7060d260607a811292c71b444b1497d8b523c224b3c0c512cd25e636987b892eb195c3aa909a92e31fac3f0496d8f0619224b3c42317b633324b1c5a90f5d25861ba81ef0615230e229889b8bc2159a43cc6110b01201e239858685b70b6c0f5823e8ee330fc5cc463b883219aa2cac1ab0225150e1b58eaa8897167c3f987b2865717842b5430d8fea1ec216ac7ff0f6102263ab86130fcd018e3f387870fc50186492877a805716ec265400b856a002a00dc1c50605002e15683de801319447da400780160024003801b128d00a631b80278ee20f9200dc06112ea18ec4be800b0012001c00d839b0112233a00dc00b0012001c015801900c225d4186802700520c7419a89090666239c18f836b003618ec4be8063129e43f42c98597130a26444c081ab008214641f088bf1186217c46e89130232150c24440638c7625f40058009000e01844ba830d004e00a418e833311ce00ac00c82e1066a242418f836b01ea258c193402b805626a40308975061a009c014831f070e4292015c01b061a009c014806112ea0c743d5863b12fa018c0058009000e00ac1cc839b119e1f8472587e313c61d04140819306d100ae0058007001200ac2a8894e8057002c00380090056240c0308975061a009c014831d066a242419988e7003618ec4be82d5132216a484a898085ab002c00380090056240c0308975061a009c014831d0666239c10d8335121203d419588a1089500ae0058007001201844ba830d004e00a418e833512120ccc473801b0f5a1eac0158ca70e8e26542a8898901ea0b542ca89910b3e16a44c289810846201c19582110d5a11c430487de900f010445188a5193a218c4388f4b022e15ac286863f833a333a2cac01b061a009c014806112ea0c742a889890016001c0048335121203d43d582d51c0a112e45f831f06d618ec755897c85ab0e646034089861a009c0148024803701844ba863b12fa0c34013800b0012001c014801b0736233c012c387063d006e03089750c7625f41868027001600240038029004a227c45188a1187e2f445a188bf134a0c7418f8333066a0dac473890907c20f7c16a82e105b6067c0d581a513422644044880718a2240c2ca89950d22006c225894c8037259c4b0801b0d221a3c2798b2b106a109433384dd0a91165636287ae8897002c003800918a2240c87e898908a61ebc3688932804b002c0048007128e00941928211064e03ac03089750c7625f41868027001600240038029063a0ccc19a88e71212))) (q (ReplayFast.packedGroup 6 0x326620b8c989bf319bc2e287a505e637e28adc2f9119537fe6ff87fd1455453626485c29bff37fc515504b85c235d66ba83dea0530b841f24e0d8cde1b0484786a7042211247404dffa052167c5058593141e16b44f985a9140e1f14380809b012e19242ef8dbf1436349621186671a4a24626fec6af0d4e093c3704dfb874e2db26eccb3916d919be3378a2a834306843184d458b9a3c1269dc40f08e534de37485c29a6b02b42e24d1f851e0f7a685c3a7145d33ee380876d0f9a0dac1ef4cc58e1a33ea63fc3991d551e7680d880e8f2f05441b346e3846a0972337d15b144631fc51386e30cde1e9c04d80991a3e31fc51386e30cde1e9c3bf87c48dc731fc513809b0132288c371870d0f2d1b8e63f8a270136026437187fb0f3931fe66289fb0ed2198c03c807700ba017c5d18c7f0f8a1f2439586e3070e342c51783c70fc1342e66289fb18fe1f241c38e0298ff31fc5078dfb143e198c337809b012a017c3d387fd0fd2285c5178dff0bd635144ab8d4d18da31a42248a070b4637ac2554c7f9bfa19bc2cb8a070b26285c28c858d1416166c4f98cc513f634d449089131a16412c8b2872d0e5e31dc5178a030fbe06ac63f4d358cde339c66289fb0cce342e38087c50f9a1fa41c38e0c998b198c3378099012a017417f8cc51446195c32f8d0b041a339c333866b0e0207b44fb87c50f561e9c1334d0b941e287c66282ff0cba342c50384531a6e017402d87c50f9a1ff43f487ff142e28bc1cb8dff18da17ac6a78d349a6f197c02e82ff0cc6083433780790e0235ac69d89f69a17198c33785a31a6e1b5c3d389f71df235aa662c6630cde26ac045896500be24844918be117d233146858a0b1bb2281c2cb85af0b5227cc50b8cc9018a17642a68a230cae197c32e88cb1a6e02743d389890f920dac1854dd980be19bc3318cc51a16282c4908bb1084637644f9859b0b5a283c50b851908fe114c6fe4dd980be19bc3318cc51a16282c211892117c2335a69dc235211d342e3cf85a322c6157a662c92117622f8448c8b9b05fe198c337805d00b6288c32b865f143e08346628a071a1616342d3859f141e27cc50b84530a321a4424382110082423c4fb4d0b80b60bfc6628a0701723df45054cc58b5e168c074466f9bf6017c3cf8d0b1416155c2048d3b0882286c8a68a270ab6105c337809b012a01e403b807b143e288c32f88cb01ae3ec43f48a2f198a35144ab891d1a9a19ac63681ed089237628a6c7fb0cdd366631085809a1719bc68587fb144d342e69d8a1b0cde342c6cc8a071bfa412e82587fd142d412e8b2872f2095366602f85451a7637ac3378d9920971fa45174d99998a36645a189591a8937ae20484449b33026c04a84b109521a5c2248dea9a8b37fc51187bd1a6a27fa662c79f0136025c03c807700f6017c2ef914d0c8a283c50b857d0b021794662840f1e0a13342e2865f015a232a685cd3b0a8a19bc3cf807900ee01ec02f870114461ffc3fe87e90f9a195c32f865d1406285c517836b143e232c2228dff1a1631b45a189590f7a27fc69a85df0bca2dd47824d358cbe197446587a10f3e01e403b807b0faa1eec1cc8f0502a238042e44d0b8f3e11246cc8a0f0afa160c2ef80ff13e60e9c0d58d0b0fa933163cf8cc4981f05442e4466f9a7619bc51787b30f5e1e7c03c807700ba01ec02f8a1b1a8a289c6ff87c90f8a0dac380872b0cae19748b08fb1181e282c2ab855b2096110405c89230dae2fa469a89f6981f286c03d807900ee1ebc3d98d45144e1f14380866f145e37fc02e805f0e56195c8b08fb1143e19748148a17013602542a2844522ca281c36b84a913ee11246b58c0f18d9459628c84230ee641bc333466f8f5e1e7c02f866f144e314436286d1143e286c50391630aae282c21187c50aa21c043bf8a0f0cce1f7c48c85df229d458e2048440a2c3287c3b4832f0666280c4fb86dd1a3a24946ab515b9446194450d466f8ed21ebc03c807700ba017c3e487c50cde1cac37187e116fa1f243d987c500ba1da402f87af0cde1cac37187e107ce280c1cc8a1b0e020dac8148a170f3e01e403b807b1f6243344fb833d0dae27cc8ae8f5b22b5457e61f88f8a2bb1024738515b8aae282a6a2cd450f894566736822e816302c40845157812e025403b9150a24b314c892515586ae1f328a9c5351f3d45460988133014a04228a7cc53198545362f58a17012e177c04d8644a29701e403b807b0a6645263dd8f04a28f03742ad5145895e420c258514387222cd265dc1ed19763bca72ec3871cb9405e5949016a28309f437e4935863a0c640b98934a27f0bcc18c838587060e14036513d85ea195418e83190d021a0c0b984e9126b0aa4036481d903a24d289dc6c1179d44e6199833500950dfe1bf9137829205d2899c531226544d62a08611029a1712899c58d0aad44c61799096a25f05a40aa512b8f921f141c58c3ca2532cd41ca87c88d7b1af488cc22b0d5144563f791118eba0efc3f051038fea303287fcd9b177643f60cb8104a1f7008c010866ca1ef035c06f8154a14714cc8518beaa1d7031c85e8c2f985e152a865c9f3001e00440068908a193145c2eb89a8a17b06a42ec8630a12712c484984aca14b05cc0704d07949e29ec53f8a6d135a29aa015c2110d9a286c3608a1f0dae281c3698a270f5a) (q (ReplayFast.packedGroup 6 0x1ec5d191031f6227dc02081ed1812304a6becd451415358e1a98a2f14561fc46b14b3b842219bc6c386a916761ae45154d099356022c4b280f101da2cb259dcb3b145520760e286688e7b207439e4b3b944e35f449d8dff142e34245038519042219bc6c386af08921aa436089f70082121c46d8c3f14462cec1a98a2f1acb1c046744b3b86a628bc108866f0d521b044fb8dff142e281c28c86af0cc601ec3be8e130472280c7b887f5141635943ef847116763afa6becdff142e34245038519042219bc6c386af08921aa446e8487008235f45154d8786a6367c5174c1383da0d4c517830306d6304a6abc44908ce15b45074d09842219bc1a98a2f14561afc6cf86a88f0b0e043e6437d839e08321a9ca2b0f0a342450583531406198c02d805f06fa273c4768d571b0d23b62b0855b0a6a11021bec35314062e8c6848a0b0b1a283c2d389f306fa1e145038353140619bc04c809700f201dc03d8fb111da11246ab8c0d13ee07b402080f517e2084435587ad07f20fec1cc836b1bb222441814bf197e20ca2476c35314061ffc6848a0b0b1a283c6ff8a170bd6169c4f9837d0f0a281c1a98a03181a27dc0208a2311da289c28c84871fda3b8a476c09b01321ae439f879a86fb1e146848a0b06a6280c331866f00be355c6f0837d002a14dc220916f0abd0df61be914b11d90df63e88099012e01e403b832f07f20df41fd48ed8b4e359450f8a0f1bfe285c2f58a0708a627cc02e805b00be03842af8441002e083450f8079046a3a0484788ec9bc31e143318353140634245058d571aca37fc3e8807b00ee188c03c805b00be273c6f084410a6a10142e191489bc315846c3cf01189603824e7c0150a6e273a6b2c05b00be38ec2c69133111a312c220801501c1355e1a987ff1405340e44681048f0b342450583531406168c6b28a1f0f0a289c39787ff1a06355c79b8e3b22661ecc6c3848d1749355e50f85a31bfe285c5078de10bd6355c70bcd4f0fa91e1640487851c2d35966848a0b0b460d4c50187ff1e1134266b28a1f06a6280c3ff8c0d13ee01ec03c807717463ec46818099012e45f40f68dff142e0cec4f98c2d1ab2281c4488d5f167234245074d6586a6280c03c807700f635945d18fb122fe0ce419d89f713e6086c0f6917aa2ff0d4c50187ff0132025c8bec3fb1c070e04701517b9ab22e743475179808206ac17085190c6a243c488887f11ba37441228f4b0cca34128bbc28f052a0f928b6c4dd09ae18da7d3c5ef1f4d456641680449163083c0ee43b58396082a1a9c3b513ee0d4c6d68a1f116228aa6d7c705106536b610d868f125e229c70448b19b5a289c1a983b513ee0e9c6ff8a1705c222c446088bb1ba22f243bd87d50a3217ac5038d5f141d22c61da89f705c20d4c1d38dff142e26ac04590f107c60f7c0d1836b0f9a1c043ba893b126e1ef448e88a1179219a47048c7303d607b410b837b11622caa6b2c72f144e1fec6d74353a2da287c03b807900f61eec782872d0fa20f4c1e7866f1456288c1a987bd13fe3974179827d22f10d4e6b28a27076a27dc1d380790fa201dc1e983cf0cde01ec7d887bd03da27fc8bb91590df21f3413e835322f345a43d2515993ee359451382e11bfe285c33780790e021f0c3349159187e1aa449c86bf1a0a281a8bbc7c50f921c041b590cca2e71c343e6516d8e5e289c6d787fb145545a62a0853f1195455e04c809504ce072c1324ee5881611ca6cec53d0f490ed651583b5144e288c601c7fb13f71c343e243b594561da46ff8a170fa2198c3378099012e025403c805d00f636745059157076a27cc19e859b026645ac5e78c290d82281c50f87670e5e45943808a230df21f3418b83871f1a09721dad1570cc6367450583a71bfe285c4d5808b00f201dc4b2807b03560ed42ef85ef0be217947828c03117e243c1f083e3051a0b645958f410c6e14647728a0706ee27ea601c5391bfe285c085807711ba300c28c842308fe11242c38d350209300e44a885f1c1e37fc50b8237140e300c4fdc6d70b2e2f3c4fd43b59bfe285c0d583a722da255c4ad895d1142244c41390bd0c6a0f8c28b8511076a45a28b6c3a70cde01e403b807b0faa1ef43dd872d0e5e27fc7828a1f0a721b0435487a50d4e08a417d846d11952ff61d38901191a209c487895717f9455e6ff8a17141e17ac8ab8dbd13e5455e3318d9d1416283c11b83a702160cf48ab85af140e108c8b9916ca2eb3d0441651739bfe285c2f5866f1792314c3ea8cc30ace1cb450f84490d821a9a8b6cdff142e14642f589ab011623ac4858937117623640ae86352192122423f81a30086113c4159169107e1cdc3bd4d9d9bfe285c8b68a070a323674507917313e6169c19e9156a2e717ac1d381ab1bb245c648586349b3b026404a807900ba017c89985310b1a38ec22080170806160c6c38d9d0f6a0834371c6c10dc545b61d38dff142e19bc04d809500b6168c61486d7095e1ed4224833d13e645b450785311c7603848b7c0a90f4945b62f58b6d1a7a3b8a15bc2b7165545ae04b809500b604cc09880a501cd45a64d5808b12ca423616c908c9ac7026c04c87471ac5459e2298b5396a623628b0c3cf03a60da26a4c53f0f4917e6337805f0e5a288c6a486f9099226bc7fa40f381e617e42b54b758a822dd2643c041190d) (ReplayFast.packedGroup 6 0x30264d58680967714c43d2496592ca26ac5178e030f9925964d58bbe8cf30104122423d8cde01ec29b853508e2232c0e586aa8117022c0158a1b0cde26ac33f408b8056286c337808b141e28ac36286cd0d66289c4fb8a1f08a619e44d5868503fe25942b3802b143625942298dff142e146403c807700ba01ec47e8c8d18a632745a1890f090e08f46a98041144609fc4f982f3110236548b48d7c92cb37fc50b807900ee01ec2ef85e11e0a45a46fc46799456022c507802b143619bc4b2802b14361b344fb86b3143e114c3378679135e2cec5cd8a230df21cb47084b3b9bfe285c0158a1b0d66287c22986c5144e1b344fb807b00f201dc69f867900ba082400989af0a3219bc04b809500b62364243804113e608f449688710ace15b42f080eb1e0a1e9429980e702561eb4096423d9bfe285c229851911b2121c49b866f14461be4396823d0ef526ae0588a2292cb288c34280b180561c4c50d408b811602c2371c01301c102c60158a1b144e1b14515408b8056286c6ff8a170cde017428c8a2b0d9a1acc89989f7016222fc487893b01161b8c50182e11c261dec380872d16ba1a1451181cd0df11b8e50f821b0056286c6df807b00f201dc7d88a0b0056286c337805d16ba1a1400981df06261b8c4f94313808230246ac408b943e27dc6ff8a172266282c28c831313e6423c6ff8a171356022c4b282e10356384c3bd8cd90c6e45dc39887331f710c4e0158a1b0cde025c04a83350b3604cc5d18a031c261c0434281ff06262cea058ca2b0056286c36686b3226602c4450887f0056286c36689f71a5227cc0208d33211f2e8c5014d298056286c36689f70d66287c10d8097012a0cd42cd8815026102c64508a1f13ee11ec04b809500f201dc02d807b1f62086c058832913e603ac2cd812d1a52039c2c1801508e5412e40687c49dc71b145d44b3b96761e92371c33b00b6039c04b809500ee45ac371812a9c1b09948ab82349bc30374198831c9bb338ec0528b949b3f169c6c3c33d0f6935c617d87a49a1307541174ce7845e2fb60ea87a486fb072c117435384222fb20c2c6b30f6902c610d8dff142e1464020887f11422374121824106523d2c24382d703c20ffc2288d0880570d4c5178a2b0fd20d4c5178d7114560d4c51787c906d60df433787a519ce06144f98dff00f201dc03d8a2700563ec40588d291b0e14cc2988f010f661874501833d0fc627dc1cc90cc816301ec03c8077144e00ac7d88a2b06a628bc3e4836b19ce06144f98d9f13ee07b4058833b20d6280c45f893b209502c6515837d0cde1e940c289f3012e025403b80b09b3f28ac1be866f0f4a06144f98097012a01dc19e80b18f6604ac2cd80b080570df41a98a2f1456339c0c289f31bfe285c0458965066a36546418c47141616bc5018a0708461464015831d03be3dc44908c3f17c22ec449c85490912384c68285d70bb2010c16f9014805737fc50b8a2b030a27cc1a98a2f190616bc50385191b2a282c2118c4714060cd43e287c919ce02e418b854d005623c44fb8dd11c25339e3808ce70f890df61be8d9f062233dc1be8353145e28ac0c289f31bb21fa46414dd986fa367c05c818513e628ac6ca8a0b0b5e426c5034d9f830a27cc515837d066a0bdc04b809500ee04ac09986e38b3604221bec353145e28ac0c289f30cc601e403b805d00f63ec43f487c50f921c041b586e314063c0419d8a0b22d616bc503842321a227dc1be802a8dc728ac1a98a2f0fd21f241b587c50e0201ec03c80771f62198c02e805b07a60e5c17c820d0dc638fc4fb46e3945606144f98099012a01e419e86e304cd361e2a98d2891670734105437b91660dea627cc4f0951358e2d2855a9aaf09f437c4c1381ba0c7a5e2c5391789273e5e8854890df20ec437418599ce273c49188271bfe285c51587c906d6355c50181ab07c206141c38c12830b339c1a98a2f1bfe285c4e78a2b1246209c6ab8a0303561f241b583e107321f8c2ef83e5055e2fa403c807700f63ec418189cf12462fa482b891918a6061450f89ab011625940f383a5060a02e40628a0b1c76283c8488ee29aaf0d4c5178ce70f8a1f241b58701139e248c5f4807900ee01ec1c68fb1060638fc0ef89f7067200aa673c353145e1fa451549cf939e289c1a98d71145d273e1a98a2f14561fa43e289cf188e355c50149cf8e02042c1a98a2f00f201dc03d8fb11ad619a433389f703be00ac67386630132025402d805f04c2423c36b8a070846282c47689cf01c1339e20b8185143e026c04a807900f6084411a824f002e1ebc6738a0f08f203d4255882308a6281a015c099012a1ec43d9802b04b9355e6ff8a1703560d4c51787e90f8a1f241b5870100f201dc1c389ff16fa0e6c3f083e10e5a22fc46088a11ba22db468e8773141e27dc28c83331cca281a609c39b13fd2cee29e853b119506160c28a0716760d4c517866f14461d445158d5f0d7e283c35380f5065234f46ab42b98fd21eba0c2ca2b1676358c5138c13140606144fb86c10cc60d4c517866f00ba017c3f487af0f621f1439587510fbe1aa435385df0ae6091c7068a0e830b37fc50b81ab0a32022c4b2804105c245e41218883182e21fc4318bb1118224ec08c8f4b090e338480f877d0ef6058c210829505720612609c353145e28ac59d807900ee))))) (q (q (q (ReplayFast.packedGroup 6 0xac81c4f9380563e4a608c02b18211c5e01587169dfb00ac77e4ca9805632a27aec02b1eb9343e0158d0e9c7300ac71c4ec380563b0a387c02b0e1d38ae0158e2a801f00ac007400d80560032008c02b00213ba60158ee88e3f00ac38f4e2d805638b261ec02b187930e60158c3897c700ac5f1472580561c925c8c02b17212e1e0158b86809700ac025404d805601325c5c02b171501b6015806c96b300ac5ac4b3580562cd25afc02b16bd45fe015805b001a0044007803d0d5945f63d185350a6e0c740fb8038a2f703740b890970f46156a8b7c2a5041945ae153831e9e1b00ac0088f0c9c7b00ac30986151c7945a67138834a2bb00ac10290730d0613a449a515b963a0e9c55651578056181474387df078a2e2c2be8585229714f4082438580560e12253c02b0d7e12ac25385af009545060158b350df1443e2be85870b320412868c02b0a7e01b425e85c292db00ac1c5838906a201b426085c68f031e044b64fab805600447d5509b814a0412848c3c306c20b243f3471183321c42632cc650cd522be228850f090d0f5610d81ed0cd624644918b9b167222145f4868f0d220c9419489a1047e0c0c18384f303020a341ea8163107e22ba847c7a10d563adc82ec2cd045d4036806856c9a9f1f546a7868e9c2f1cbc70b8c66a0b700ac006801116f5407637e86f7059209fa7c6cc8314693de616f901c9e9f00ac007800d0022233a79ac6f70df6197c163827e9dcb2a5c3df8af09db700ac89487c49db300ac3ff8ec29da724b443885eb198525e619c880912f1384633f86870962195402482089c1b13fc20584ca9c071b043544ba78d862e9a6ffc75d0fcd2e8e0c78ba29bf317c45954ded833234826e5c6b50d5137060a483669b7f118c2be4db3975a36ca6d1c515084211fa6cac83321d220fa6c5c74d0fbd35f61e083bf1f61357e29586429a7f068c7f74d338b2e19ba685c22904c533ce2c9857c99171d6453e4c57899211c2604c4231c692ff62f0862e97ef2a440f68a50977306541e34ba3815a054a501c02b0fc6280c3ef4b7d8846372a5b4c02b001a3d3a26fc4f709be14b22cac0c50b292d360de81bf02de01240974a2f8c2e28ae3ab87de944f1d643f04a2388a6108c28c8a1fa01a330a50dc2cf0ec5285e07a80c503562db467581128c7f03d40628b6d114a218c438863e941f2da45b64a0b895a12bc2728444940f0b041324a03832a2e2a4ffc04904c927de166805b8056016a4c8c75916191d86015816b00d91d7e3af80870ec100860108990931300844c449f3806a42424f7c7a113dd26ae4cb8f348e97142476c46bd8e961af24b2c65b1db5232e32f91408ce70b147c6466f89fe3b922fcc67322b90f9e0ec8f78847b07346c540b1815a417204dc65720b50266015800f001a004448140978056003c0068011129502565fb808b80560034008800f13bd01de0158c5680b7003c769402b80b6281c0158a1b00ee1b2c5154077945600ac50d866f00ee077c604407b822601e643288f480ef37fc50b80990056286c03d807900ee022c7d8805b140e2ee4505866f0136025404b88bf07ce173478280b113e603140d58d5919aa22644ff8863022603d450785971be212c417d82f9085e232a058c099012e255c6ff8a170056286c6e08a2700b6281c5dc808b0b5e45ac19e89f7047a287c6af8bb3141e1fa451783a70bd61f5451180b10bf1025e03d807900ee022c7d8802b1436016c5038bb91416026404b8095112a228418183071ab20dac05c89f30b5e04b43e480eb0fd2342c19343e78056286c03d807900ee022c7d8805b140e2ee450583e7198227ca1f3c08b0056286c02d8a071772282c6ff8a17013602542d7916b096212bc19e8417089227dc11e8a1f1abe2ecc50787e90a92322c517423d8056286c6e08a2701320b8410d89ab047e33a443d8a2f1672382204cc07b00f201dc0458fb11456280c4b2833b13e602640158a1b00b6281c5dc8a0b0d961ffc73d89ff169a0dac1f3823d0fc61ebc2ef85971a36283a5a6ca2b221e280a4b2c02b1436016c5038a2b0d960b5450140999456280c19c80990ffe303204cc02b1436016c50386cf0132025403c8e0c847b3e14045c08b14062e8c515408b945600ac50d805b140e022c50789651ff208f24b2ca0f066a08f64f9802b143637fc50b807900ee3704513823d145e1fa43e4836b070e2df44ff87e30736177c47b423d81ea06ac2f58bfd1c99022e0158a1b00b6281c365866f0136025403c807700f6165c3d784b1085e33cc6f887e91b463c1202fc01303fe2f9202dc02b1436016c6e08a2a80bb101c298843e80b700ac50d808b00be10d469989ab12ca11ec6ff866f00ba016c3e687c5101a2d343598681047a1e946f681cf072e0bec465423d8a6208f25a6c05f1a6628bc6ff8a17144e14640458417143e1cbc5a6853111c2283a5a6ca271a6628bc50f872f00f611ec0458c811bfe25940158a1b1356017c3e2880d0f9a10d450b8519082e2384507858d169a38ea470c45311c211fa5a6c66f00ba016c2c187a51bda02948ad839686bf0be43d2405f944601dc03c807b1bfe285c0458417144e14646998a2f141626ac02f847b087e101469f8f05080e005c337805d0dfa09fc3d2835f169934fe2f285cd1e4a18ba699c9ab19d228aa694c7ff0f89) (q (ReplayFast.packedGroup 6 0x1b1c3b3526785f20b2c930c27703b9497e1e183c5001d1b567ef82f906ba005c2228cb9088601a4035849d094248940cc800f00ee09dc36a86d718fa496c45846d58332003c1e183b904ee01dc2ef88cb05f2004c63e80e724b6077410782570daa497c084812f16322abc5728dbd1495497e29c85fb0b9220341a887cea4b71e7c9164fdf802e004c92d879f0ce2111465c80691fbe170a92dc35d24b61234250849d082e497c33d86b50d9e10e436586c724c238cc931800f0332498c0078191032a16142e2926724d749041e452699f0a2a62933c7a324c6003c0c5819507320f0411981dd04e601b43e6903906d605cc683812d24cb486c5e88ad519ae292a931c2cf058e1be2930d25724c206640078077058e07743d1924f0b9149862e38143001e01dc16381dd0f46170a92fc35d24b6127400b844519724964034925700d6004c0078153059e171c37b925f0b9214e43118b170dae083c1a683c8a4bf004c0a985c724bb1f6c3e2525b802e110c21f86550cf601a42709257a4ae49660cc81910b8d495e009800f00ee054c16385c90f46077292ac7bd1529494e0b5815298d72b9c5898c6b158949460a9924f82da1f32925c49d0ab52fb65f686ae86bb0d74043808524960f42926ca6115262aa47f18a7aa4972efc1e35249825e04c40b780e6a48f3e1c5405245952e2ab453f8afd1f0e2922921cf85152949065f187cca4731274246857ca46b330c570522f8f9a0fa43e2521f8c26171a1aed23506ba021c042922f243e1c941e7521f8d8e184c3a69239243d48be1ae8017088a32e4221806b0d761b54916879f245e31f4107522f810e1f3417c834f24790d7691a835ca34b0ccc8d2522986660c62913d22f15b9483658e8ae30bd62bf21aed22724520be400b8399241a1954365867b0d6610fc1ae84e10bbe183446587cd069e07741088b15161a2c6439787d512ae35343498abf08a62b8291fc453157d48ee587845315814836913922905f2005c1cc84451972110c03584e51196123435f86d70ebe48ec2ef922d0f3e1f2c63e87cd041e0dac1a781dd0422483458a8e171619483658e8a691616483454190cd156148f611981dca477232c3af850a86bb48e433d865524520be400b843f243e138446585c70ebe0d7434e81dca473195417c8df0a46f2b942f58afea46b488c85152338cb61e92913d229244e17f4918c7cd0f8a0e04406522f8bd62bda916d2230b9148ae18c831f0662038a914c613244f489425c918ca44b171c911c3510f99488600b86d90886196c621521f8cf6195417c8017087e138427285c70a160d7423a921d8d3e077290dc89f14962db45725219871601b260ccc190e5e026c481521785e63ef2597cb2f064937061c28dc0a42b0b2c1e75213831e02b4084514d82663abc02743af8a7e45321d6c3ad075e2caa908c79f0c9e160c2c085051a75478e00791e2a41f1394326402585e60092906c70119721bdc58c520b8a66428c71985c8a41340b418f52078a661f243e28713182205b40b990a30b9238cc2af4d0b83ee342a7d0c59d1f4148163d282f505ee00f2901c7a10639480632786a70d5e1adc11751ff8a7a040c2c351fd8c9e1adc8fdc1f9172532666e88c9d0ee6326423f51f9835206ac81551f78b1e451a8fac0dd02f934fe69f83e28273193c35b86a8826f04dc09c51c988ce47228c7c619231d47ce6cd8bbb0c32185c5b451f18fd6468a8c7c61700b524c6327918e8e130164498870892e31d3c4b84dbf8b1636fa8f7c6390aad47b630490eea3d7076c74551e98b9a42fa8f3c46d00794796008893e977b11b435747238f8a1c8c5de51e3801a00444a24813834a204a8f0c53d0a7625128efc7550ea62da23c9c79b0f260a8c175487390e620da8eec4c92039476e3a8893ea3b311b4237800d0079475e008800d001e253a8ead17f01161a5c3cf8586a3a720fc4158046a3a30994131829f05dd473e3ab87e6a39b01b421e8556a397196c32c803897cb2f94071806704150bb614f82eca3931b0c35651c789f211c28e2c75b0eba2da28e1c1d5039e0982816c2f705ea251226ac4d52059470671d913302e613a403651bda37a17128dfc53317d646f62e18149098201b28ddc53f0a82240a8dccc21190616bc36e51b787be46d66268302a36716345ea4e8d87123a328d8c7ed1d0d41a632690690c8546be2d186d11c3146b62e684231e4a2ff28d5c6bf05a946a666c8feea34f07e4341501f85c2407a8d2c1f70631468e3e487c50e471c8c81c4f1d8d523c7435551a18eb22b8213cc279001d467e3ef87e1033218241df800ea33b1b0c238519b8f7a2a2a141c1d30506021c76e91998d5e1aa435a8470a32f1d743f051938f7a2b9a76fd19307260e5476f5193a32630443e6519586ce06440aa51938f46037c18f519186d60c0a8c7c6b5012946363e6918b871646261c4806ca30f1f243e2838b18211c863cf87209dbf1e7c0368c111dbd46163dd8ae6a3071fac8955181900244aa68fc79f0eb61f9c28286ae852b0a5468f41578426382205ac5a50ab602d406d8a6b02ae3b346548a810fd23e6a05ac0b5228703446b1402b8056450a89cc02b227124d60158934a27f00ac89f5129805644a2895c02b225544f6015913c995f00ac657499580562652003c02b000d41160159044a073) (ReplayFast.packedGroup 6 0x130480c87cd17c6127424d87c5016a203430090770b8902d61428fc11972406424e8ffd0172021471984c10f9a0dac5f19039208205dc1ae861525ba3a6c2e292bb029a3ef4396807d016a070c4d18a2915322c445728aaf060a225c4488b4316721a3c3468cfd254f088c47bc0f913e50a1614292ef25091a666958a4c850b0a1496786990db21274250848d11ee1f3421b8ffd0f8a405c1b59241207202e4929880d2146183c3eb92c515322a044a38aaf22860e6c1828c4924354886052803891ef111465c80690b8617249608ba30bbe4b9c30787cd177e0dac0de812d15322bfc5728aaf14960e6c47b49e787362a7a34cc285259e0d7475292d925c21b8480b849d091a4b6c96e8622850b4a9c14285fd1c6617249609221088a279c0348698a4434ad431c87c493cf1114221806900d6127425086c31bee054c5d180130f8a1f344028641072e04b41a289d2850b4a9c96782850db2127495a8445197201a42e486999ada054a142d26f254e4b3c1ae86130c1e38cc2e492c10d321f347fe87c5177e05b424e85b30fae37dc95484410dc248843d2822b00d63104142833105a2094c9014699a4e6111422189e700d201ac36191150eba37dc17889650d314b5e30092d6a5eb054c13c85090b8d4bce37b82c90df94bc63de8a90a5df17fc95685c30b8a127424d8cb90c8a061c80b52eda5d21cbc975c7bd152d4ba63de8a92a5cf111465c806900d617247e08ba31d9a004c2c18ec90c4609fe37d808704fd07d60fa81dca5cb020c3b392b884e31d6413886f8a5c7053403e52e18d863a9432b901908824ab437b85c900d21d540c992a8a5bb4b7442252df9eae01b296ec6571d4a42d430a87d7192e1be4162808aa5b7195c752857d177618445b491df0df21abc1388672a5b3195c7528445197201ac37e8fc104f2407296bc5c70c8a061c0a952d58eba08ac35752d384020c62968c5031c654b3e6869284a59b1e7c29989fb19723b02965c3a715094b263de8a98a58f160c0528ca4a58b197c13c86f8a587197c13986fca573050c0a692b900d94b062e192b30b914afe1cd8aaea57b2fdc33552bb8b8a405c3b080a725733d5c03e52b7950e2a2c6618a92a56b482c7fe92b38326494a958c4570acd436e09989d721b604ba953c5c3254e32e2957c231050a0b42956d0190b854aae30a8ff6a55300340a952a78b86405c0428e328d330a1416886990f494a962fe850aa547003c49f52a185f60be449f529f84ea1bf294ec7a505f60be4652522f8f42197c9174e9b8c1e3a6a3a5c2f30e954a6e93182750df21bf42638766a53306545b452979866407a94ac7a51d8a0bdc03e4c398ffe30e293acb0115ae2a0c55890bf149949ae0cc860d00ee004416786aea4bb0bd417b8ca4a4b72a2c07a8a34a4af0b3c3ef43ed87d60fb432552518f7a2b5a925c7ef187148be05b807c9fef0044007927487d31ffc44643d192422f842a48ad486bb0f441ae83e90ce20d3e74e838907160d3c03684e10df91d2e1c2831e87d30d741f485330f9a0e241c583511fee01b21f4c35d07a232e492d86fd069e1f321e6c6d10d7e1d9a1aec3d107d219c4931835d24ce10f41e6926317d648bc928435d87a20fa4338926306ba492c0cc874b002237ac21c83cd8f8a49041e6524b87a20fa4338926306ba0ebc6f586cb1e6a251c917c5411d3e003279ac19100fa15042e24deba50e495c21f43e987a20d746f592671e6a1f343e2901707d20f363ed83cca02f14cc2e185c52032494c9254f3586ba0f446f592670a660b3c9179017098212742ad925317d649749354deb99724964917929524f6170c3a585091bd601ac79a52959972279c00885c9088a1e7c92bc06b203948be1678eeb1e690f461ae83d1245e1f341a883890716482c03684390866495a949cb75252349dc2e1528f801a14046075257a50e24fc607c541181d48be9179256a51b2c343978b149ae70bdc6b9528b8b0e15f42cd80b0a5131d94045528789c2101421f5285a0162a6292bd25707914a0e424896aa4af497492b5281951634ac51a52799f0a2a6a92bc35d24ae14fc2a08fdf00fa0f1a92bc5c50b860644719924f810e0f1a1e8c3d1249e495a93bce33080a020292bc3d124ce14cc3e6920b0f8a494c1f48ffd093a406492b85c297ef2fdc5355273891a200a916ca91244b1ef45854803880611c23c2c33106350f4665c925907a248b491287c50fb61e143ff83ce8f0b0f4465c922d06ba200c3c292250f8a1f6c92c880d0bfa49da401c3d1197248943e287db245a496440183cea46b2afc91a8b0ca20b1b04882522d87a232e41ae8fdf24590f461ae9273197249641e88cb924fe279c93c527f8c2649f62e1927b8a7e15040405279a43e49da4f3c011001a279c2225277802249d6006893ea4e748bc65c835d1fbe170c92e83c8a4e305b45d1526fa4aa2c62929c0a724a5495e3ed83c89fbf14fc2a0807e8dab126c27284468d8f1234201844286bb0d743639267001e3f7c36a86c7249f488c90546d586ba1b1c933800f058e0b3c36a86550cf61be4719920b249e495a936c57308e1499e0cc819117d51b5636a8fdf8cbe498a36ac0830d8e14cc00b80132416054c929806924961102363c35d002e3f7c36a86550cf6497c933800f029e06642e38e33098209f421f86f90d6a))) (q (ReplayFast.packedGroup 6 0x92c12985bb088632e436b86c71196245447f802d119246ec1ea88e68d8f16ec29993210496110c36b825301120d1c20b8b0d160a29f451089e107aa298a35dca2d13da2c2c53483d5150516ee299824b04a6150429c879f01120d7420b86c50d9a1b2c94385bb11961bdc6fb89332376253c00c88e70e5a439c22989490a32086c66d45bb849614cc29c82530d961b1420b87c50fd21ff455f8b0d15c22c6457d8f27251a2382222cb1314d22b145738ab1212a2932129c6b30d7e110a125d32f04964b3458b424b81121f343e286bb0a664cbc65c85410f3e092c37b86fd1bee1f5c930424b8d764cbc36d80890a661b1c65c86d50a824c841ae893f088a48c43af9311254a4c7c00782bd04a6092c1684445882e4c843d18541265e1aec044893f0db61f341c0836b0a66111403480e70886127465c879f06ba269490185bb037a3a5c0ee82571a3d3a5e36d824f1a3f3a5c53e8ad5210a292a35dc533265e111403586c719721b54221854101124c8435d86c3041e1f3468f92312622481c75289751e19481e98885410f3e4cc490385fd2439347e299844500d64c8422186c3041e1b1c65c854101120d7496e8d1f127d4cc603f808100fa4a2203dc0f500f5487699887a30f3e171c285835724394cc63d1879f0d3a14240ee926186ae171a68fc7a30f3e16ec9988e6d1a3e4982998c7a30f3e480c1b481dd0b7a1a743f3531f8f461e7c98f532f8a82251c2998089265e4a1c4658b16a65f0224996c439231940a658a8aab2052298a995c27d06d14ca60588582a64f0e9c55553258ce21e92991c2f30cb607dc1149260a64331f4044531f801e089c93045bb829e18542dd531583a61aba988c14f0c02171a901c35704ee16ec90f9202a4c349840075207850a3a6c94452038c2a003a6fbc8cb010237ae37b92f30ecd022620b8089262a37ac3e287cd0ff61ffc1b58df71882110436b86bf1a0e3e14766c9bd13fa2a4452883d5152537de04487c50f4e1f3481c84e125ea37ac04487cd072a40e42708df707261f143d4931508861b5c76687a525824c449014ecd8f3e481c9374ec7810e3b1a13fc5c30b923f047648ecd0c46004c13f8d6ca5eb14cc960855aa4e71cbc6d652078d7e1b449798d830dee407437e8541079a021497a4deba62a022433886c50d661b346f58533240e1f3421e87a51a521e9c1b5855b263205cc0548b6f00da1e3c9398f570b8a4c7439685df0f7a29445498a850436359c1d38d519aa20c9298eca9b16262c7453489ad15614c6e6aa8a4ea63314cc960920b1c660214929531795562c344d68a629b074bcc5b78d829bd7022436586b30d8a19c498a8deb24dd4c566748088a6272c0c5308aa91de629ea988c1d113a54c3e18f8319066a038a6fbc7a30b923f046fb50e78fe6439a986c4730b094c2e10d8b4a811302249425309950e0e8454e53078b42451a982c5390bf6170a981cba30b894c060568038a5ff3e145474bef8a722fba97eca9307422aa297dd237163d4be60c78586a5ef1ef454452e58c02171c0c38648a5b705a46fb52b581b6156a5b7c4c716dd3db67b68aaca4e74b9492952659e9e403e3de91e29bd74a1c21f8deb0dee1bf4979806900264bd4042876690e705b46fb429b9532299c588887316350a0e05a860125ca171205ac4c70bfa170a044c0b50ce20d743e68d0d01120a6c141900f02da4ad2807c5c50b92184c719429b811202d43e6836b0f8a2694686924b0ce20d7420b8b3325b6177c30a860f0fae49cc3d292c50dee1be496e84e105360f9c81c806d00fe05cc0b880af24ca2c6c5618aff1622403c57252ef9eaa2caa932c417093a128421d86cf24c94b6e0448b33016a1f341b589a51a1a492c338835d082e171442285c302da13845d1806d207209c414d92a92282061c39692db08e62f145618aff16222b9458d851911c14b9e5cd8c68a5b7105c24e84a108761b3c91c8e7324cb341c0968a9924ca41dc95dca67162221ce4d68aae811334343e692db01122c5a33dcadf1a5629122ddc7e725a2171a044c53306d602d4925867b0ce20d7404488730d6a1b3c95d86f70b761f9a95dc5411d36003c7a78099012e4aec7d552db816a269429c85330a821f341b58d0d249619c41ae84170c2a0a0c03e87e7108a4b6c94386fd0b8e09a409a8a9915862bfc5888ae516362abc28c8453073611fc1a588a911b14b6e04187a30cf619c496d428f8ef60a3c3b952e1955240a453052db8d9e10e491e86f38de609cc2e3814300d9336e66d8692a5b331a454542838c2a020c042867b0ce238cc2e187a30a6614e42a087e700fa1d8c35a869d087e07740358282a5af00340a3827100d94b3e5a18cf4a57726b400c52b59bee1e92934cacf158e330c5594e9b8f463b747ef4bbf9e0e2852439d2871bd64bcc00740b5a59e02d43cf85330a821f143e6844508861b5465c8069093a3a6c042808325ae2c5c37b8873101a1d9c1c686c324d121ce74d8083016a1e7c2998cb9162e1bf411e854100fa074c1348445088612843e6836b0d8e14e4967835d0c2a4b745df85c70db631047b1813504ba0cc454c8ae5155e292c1cd834b16da228445541f190e607c283bc39b15593a6e05a8533088a01ac0348cb90a821e7c58b86f70dfa4bd480e4285811625944ef40b5a59e0a140428fc11c66) (q (ReplayFast.packedGroup 6 0x1b642cc85390db60e4406650c58e322cd40d981330262036c0b58c1521890e4619b80490f9a0e045f18391098217249608ba3025d4f6e22b8b72a18b14b42e485c5197243129ecc15101014f5e19b8049100a06dc2d59351204a18048a840cd819a2c5a9eac5a50aad033636487910db203349ea880d25922d7c3e253d5a7aa2d7c96453d581124f249e6d18b259103363c893cd0f9a2cd438d80cd2591313e4ab8959123a35346e88c4e819b06d40a4928f02ea17f430080cd1e1a09ec1b387a305f217249e9c4c900fd358e2998d62a7a313048c553cfa3164baa9e6c80d0f914f2e06d8ffc989f1dcc286872f2702313a82dcb350f990b9e38d829705ce450437e85030ecd0cb636487910db6416c58b832d071a4f340fb93cb0a7e150466753cb871a1f3438d8b350e323a44964505b962e1e4436486d91db620349e5905b25914f3618c87a3071a0c6419082f5071a1f3438c8b350e363a4406992c10992333a748c1491d223702127c3af00d24e4c1ca8319063e093c069816b16f6171c32f86ed03b9416e0349393072a019c17981492432370494782c704fa17f4300905aa7972cd404487cd1db640e43e193c98a4a4e129e2d3c50f994f1e179838718fa4f163c280d916694f0e1c387c88aff02c42bf53c185f605443cb8363058e0eec6fb53bf936646fa2edc059120e176a92ec27d03b9396672c925ca77b149432147918f222c7a9ddc5a5228d4e7e10581d1039a4e7a9d1c2f906cd1e363c693a3187938de71b866aa77305242e48501273a0d8a9dbc2c706c534662e18d190b8d4ed613783609c5b1f244fd87c5187a38b40b6920b2201418e00890628f231e4458b4d719a7235c23c8d2c90e1a02248b984c109d61e443e253b3871209d494f87a106cd4ec6049808f0c6d4ebe049808d141a114c24353ad8662292a9d5c2230d1d4ea62998556a74f0e0c10082f306314e9604084cca3bb005c32e91dca74705c432453a18982232a9cfcdc109821bf26e0c2f31b8201b287cc61104f60032715c65f05f238aa28ec059106a23a428e4d118e7243e228ecb2b0a3a34429cec3b907763c329abc65d09924d5a9cdc04504894e663de8a8ea72f023c04883e2a2e7462c8b953959f0a2a427d5c00d1f5548669c48e8d24314e4e81c87cca7130d8c1b08149271141963de9064a72303ac08949bb8cba26ea9c7c2190e761a3a9c6c4dd0ccd4e2e048808d0436090a9c4c27500d94e1e01a80330d214e1626084eaa70714cc2ce8556a703105c6b0808891670a64459537f9e824df60d486368e472004391537b818e0ddc185537982d206e29bbd1010b4a3ef2364c6c9163d4dd606b9100a6e34dc474e46c98d924b229b9c9f30d194dc615287130ca207fc81c84c120394dbe6e8936d962a2bec79387728d931b249b5c713162d15fe29c85fb0b2215fa9b4c0ef13e54d9e06c8320892b161c24a85809f6720bc7d953658a66037c2af5363828e17120bdc18302f53ffe10c8ffe93b71cb44ed417b82f6045a9b0c67701114a3e8de85c70f461bb41b3424b84962c7a6fbd28f16e9130e261927e9b17184c6c546c981122c5c328868518fa1f14364935b0f0e3a741c5806d0982303c6fb4787854a3a72364c6510d921e1c4d786f8a6bf0bec9aec5410f491e5e17d8796a6b714fc26484150dee141c6f55359859a1d9a9abc45f08294d5629f85c50b86052425e806c88bb1174040535381121a129a8c6490946191a786c00d1e194d3e3d18368a69b19bc2c3480780222da4403534b8aae157c06e85b2a46b314c5708afb0bd648d2261c4c301014d262618010a68f4d0c2c35345984a0d9c16382808627086c18953438ca6195401c5341865e274a99fc53f0022053c2e5533d958a2c047f48b1ca67706243235339876241ea99bd28d16314cd61c282f3261d4a8e10d8a5688eb1d7c23a850b25450d763a582f305320d72999c03d00721612223c6b30d7e111a997ca8714aa2af49858a9ca6570b2416286aea64b184c30a919700214c860d18b2a8113022400a853f080a1024930c7cd0b923f043d283551e7d48fe2848764a31348fc49550e795a62b8c68d8a489d2f2c1455f8a6314fa2b444b38a4699b71f34218918896df4b54370435d870a0d82125c3a7155d075e29f8fc116de4bcc0084089849602243e681d707123a5a0ebc7cd19b6439c125808926420d742ef8f47181e17247e0814906aa0d5c3e583890f8a1fa43d387a90ff61ff43d2932524c248cc0eb875f2656183400782d105a60bc436b835916323c9c58a8aab251a1dec4a9c9531acd4cae1c4806d06d60424995844301ce128409792cca65710dc5868b19157e2b8457d928d25bb3b4c63452cda59a29f2725c7f11c954b3656892a595c2346c5234cdb99b61f34873824b01120d74952838b07121f1403687e90f4e1ff42708c0f24c332946c443cd8ece0f343599018a1cf1f341ae8089162e439c952824b24c14a9646585bf240549869308e01181e251a700c7a10b7e3802731c2f91cc5498693084e1231549862e4921d86ae1bf2903c4392315480e17c932aa377185417d8151225a4a3a873ccdb162d425611382d09d2f170c2e284e1029201b268fc14f06d1336e1258089237a1b561c487cc8d8f141428486ae8b77196c1af425385f24cc2125c089068e4c8420b85330a82) (ReplayFast.packedGroup 6 0x14e4572879f27da2abc56a8aff16122a6458d8a2913d2268c540836d249e0cb409e83d1166a05641bf8919124630fc5cd8b3918a62fa44138939175a449c19b43d1865a1f347ab92c5188201b40bb815906fe24644918c3f17362ce46298be9104e24e45d68337a1d213ec88f8fb8827b070c2db87010e0a1c0c3e686f90dee3d5c9628c4104d212cc036817702b220dc4198867102e107409e432d81f202fc83e413d902e04f420040a18056170c26085c516660ebc91886db19520cdc1e88b350f86051c4a380a102d60bd40fb831e814300ac59985c5166a050c78682ab0e022abc54c923121de0e6c2e184b3026a0ebc9f38ad515fe2c4458486d9163628a44f489a30b6e2a041b68f8714960cb4572836d073613ec37488111c6e02fc0f780a08dd310742a38305112e36cc44844fb9f0202fca0443d1a5724b5c786432d90d6125419692c501d62e8c380832702b2227c61f8c490cce19a40bc8304866f2abc54c802b246243bc26084b3026a0ebc9f38ad515fe2c4458486d9163628a44f489a30b6e197c37487e71e6a251c3e693931e1a02740a3836b066e0e5c54082ab15ca0a1c050c39b014250242ec85d710660dfc48c8b9b1672314c5d69127107d071e1e8837e81430e6c38180a10bb220dc419888709f638dc0f381c7102e10061a58457080222b227dc547083a26241828817236e225c110876d183502861cd8f8109f6031c4c488330142221c0e340a186da0e6c1e885490cce23ac3818b39115220cc67e80a1069550267c080c706fe0f444c484fb8606388c44b84fb112136ce5a18b3918a636caa03c72903fa1a12a02ca9f14da356451b536d8e024db2a01c5030999500658793ff955a4c2c53253fd961a2aac9858a62a55f005c9579348a7f730443e68685054a0e5a9fccae116da291a9fbcafb0356291a435c86b1cad4fd674e85c5054a05b403650d395262a5c5288a8505c2434a9f9c6e513494fc62608d18a6ef4ddc9d453ef892a4fbc0818b68a7df4d5c01c8494a7db1fbc76153eba726130437b538d89b24e329f4c70106fd4f9e29985c50f220ebc2e1814309822cd495c53e58a0e140c20a8080a7c702140418762a49f021492753e188be443a869d0d314a13d361018f4ca483194492052d7a58a4b5c03f53df8316065409853dd8a7217140c78494a7af1d8c3f353cd810a493c3f353c980d234629e0d3af16214efe9858b10a773114c9d7d30b168e33d29cec71d1a194e0e0c583c6a6f34a8c1925329801e4792929cbeb22020644929528f8ca2498c920c6f9047a1a1291bc4c7277d48c601590c58fd627ec58b50bb962e1b263f586c8a09728749d78a04989f003c00888fe80c7183c0318c4ea013402455d5017954e2bdc56e89bb1485018e29c8591092a362c031874f253140265818cc315b9381e396874f0132003c006801123ae31a44994d63959e2b1c6348ab28eff1f7c3bf8d0c989f14e430785911b16018c3a7880710d7183c0ca819110d6172a4ddc1ab130121ae24a934c90630f0c715807e8f23405c3a0c5330b8a494c2af46c98e821f7a0ebc65d0992075a322c79f02a2381c3cb4259866204cc12c83208b23183c3ef457f8a7e26ea27dcb431672314c20e8db2894703fc01c432d8c1e166499980ff09290ab606d8d6284ff2d0c6e887330d1e0ab43ba41ad8e661dac8048b2a82f302fc4c4402b80562c7a079c1790359033629987c90f8a0e1c81c84e909c6028e9609100805700ac3648b0880572c5c588879116360334525832d150203cc57f827f166a1c6c251802b01462b549648533237e05249e093b90b920be4264878e81471cbc96480c502b21c0451489e9134616dc0a4928f0bbe13ec57288111a56028c47c44fb8a7230542e4939d2175128e40692c909432d7c3e4437f8cd2262433340f396221e4458d872f065a2a0406686c90db20dfc3808b350e36128c079859d1ffa4e0c7de80d5094210b45f58947189e177c3de87d515320e6490140f395ca2cd40ac87010c4a292c51489e9134616dc56a80f3132a2aba079c0c51022109439784fb11f2249c49c80f318ce1dd415682df1066344441f44fb818a2f446248cc912c2176a251c5390bf646f4964437f8f221b2436c808927920dfa141c55b05064ea2249c83111a90e467de855a85073ef4905427f81121b243c886d905060e44034806b09824f249c2851f1bd61e7c918827e87231b243c886d9011249041bf93c920950dfe9e687cc8507022406686c90f221b6429c8283248213049c285c90926128c99442838d921e4436c80cd0506412a19bc5390b8a12540568f3e8507022429c9357279217ec2c882830b8a4de432284930afd06ce13a8796819b2c5c588879116361cbc1968a81145227a44d186c90db61b6406693d715fe16dc1c8923715ca43143808b3502b206cc19b85a515aa24ac3de845708b22a641bf80b91022028c47c89270ad612a65b98c66814710943de8c3f0cd207bc4c4881b01f2028c4358e4d027e32340bf89570fa90cde0668b110722431459a81b30e3600ac3808ae50d921e4436d86d927ae48dc58d872f066e012409981310172036c0b587bd15aa24ac54c881108924a3c20b84a909f6065c31150c58d921e4436d86d927ae48c496443918d921e4436d86d9019a4f5c19b80490a72166486286c90f22)))) (q (q (ReplayFast.packedGroup 6 0x505e3998b2aa82b0b7c8fc5413a50e5046979823d0df9503e19e87b0a81b0cd47fc540b9fde18daa04c39b146d4ffe19e8ff8a7df1fcc3d753e781ea086c41153b98cca0c226d0cda1203d4056023836f20294d3613f88a2900f14e42cb8807032206549a685caa6b70a940365319814e05ac071531393e6159a90fcab120f629347c38a82892b2a241278ac6805700ac11885331a1e1e9c2ad8beb0aae05ac0448b35263108c60158231092a1b143f48cb30f921f8c70d8ca90f8a14fc3898c112806286c0b6921e9c432a2c5638adb15423e1c51e477f88a614647104495805608c470d87e90fc60b3c3bf84951eae49361e381910fd2386c3e286e50b8d31369268c4d26252e765ce8302a6a307b48db4bf594ca2a5c5878b0714fe2ab45fa93fea607152c0628a46a48b491456944958efe08c401587e90fc6386c7618a1b0a0612523bfc02b04621fa43bf44958fd21f8c3e28d230929353e15387c6846300ac1188d4f0ffa1f2465987c50e263044972c16d02e210442e384f70c91353e01582310d96018429c83d10f4e32a2030cc390d8a1b343658d4f20fa4ee493c872f1f0a01826a7c6c526c249bc178c71305e11e363e48cb3207108c601582311a9e1ff43e487c50f1a0aa49168c41072e1cac0b681710b8e192426393510a5548b63e48ca317c62e0427392e51a31353e0158d4f260648b2971cad322b64912916cd4f0a7200ac11892e30da2165c2e1857d081613fc916927926833e145288a85277249cc83e522d9a521ffc76190a0a3372a0c5628a69185a29326a7c02b1a9e1b5c3698db31ac741f491693dd26b5353e118802b25c61b449a093b924de3b646a74ba3954e2a4453c8b0b159a2bdc52183a11f0d23863978d63131e2e8c211851911c2466a9eec7ff1d8649ba4c7c98f142a2ae40508ada9ac72acc5638acb1da6358a9dccf8515254d0601592e30da241f2971c02b0dba1fec1188f8513f62a52118c02b277a4b8c11886d7268236cc9bbd37718ee4ee2118c2311b654f263de8b12a5c74b8c01553bd8ffa1f243e2903909c6139c97293c8a7734d6c5825377a5c63b6c76c87fd245a4d6e9ad8ae7158a2b5c5588b0120f6108c2298b7d11b623644718c3f1736209c3338cfb0d194d6e39787bd15162a1c96e8a8ea5c748c49718a96a68300ac981c6d721b54b8e9189238a5af4e149c952b98e5e2a7455092dd1549125692c8d18846300ac91886dd04622c5463b92b91a9e14e424a85970b8615f420584ff099a01a498152b98ffa16a43e493bd207131de3ff8c76846300ac91882311db63b643fe907d1a9f353c54d8a5124e62a126a7cd4f24972c0452e92731549353e1d892411a9e46a693982e1134e27b498e930b06de0dc445188a11ba209fc45f91a91c2549063de8a689a9f1c0468a89ac87632ac45508a531eda0ec42f5821b1a9d48e63de8b1ca4631fec8d1522b968e2db286dc5390b8a170c337928aa0fb4bac58e4fb9960e1cbc58548f395ae23cc526461f8caa187a7abc7e30fbe493c50d4e598a66167c2ab406195162a3c5288a87150a114c10d851905c20184349491b92361a3202fc2f500bd0bc6328868526b6081c0ff901d098e0bc47ef8dc300fd0bc63b3924085a335346348ac6853f108c56242318dba14e401585970afa117c2318e59092a48e476287a50b864fbc11892210dde1bd49a083c905a20bc414f82a1063d02862118c691c6a249c382870301413d4e68e8f4d924a3552627c00d189d36ce9748b129b4330cc9854c1b81ba0cd42d390da97471ef454348ad94b2352c53948ab839600ea1e8c53907a121ae02083b11b411dc61b68d4a81432f4405085488de71dc446d44fb952a298c9d78aaa88030ec454440a1814215321e8c57d0cde170a127ca9f15664ee452b41358a6632a2050c1650bb500ae58b80a126c22a649188b1b162200ac328871324961a14557937115020db409a89ad14cd04d632887130d0a3d340fc91dd128e40742a084c127e9028658b80a127da00aa050cb17155e028458492310db21b6c54c8b1b162200ac3ac83d10f3e1e8c29f85330a72150456a8ae5128e10040fb824f166a48ac044939306d63d8c1cd84c1270a1bf42e384a504d2074c09a825d06960cc44558a4b11422db2200c94703862b943ac87571e1a05dc557872d153228a44f489a315020db41cd8401065a27cc3468927125e30fc62488a706063d4c19281df06fe084438081dd0f9a310437943d1814200ac3ac87571e1a21ac27d80a100561d643ab8f0d16222c2491886d915322c6c1e88ae5155e2a041b687590eae3c340bb872d145227a44d185c50b861ba40a184c10dca070c0368089050e4ddc1cd840115aa0cb44f98e2f0d1a10742128927102e31247a9883689f7028401587590eae3c3427d886b9d8a1ba61d792e30b8913ee050802b0eb21d5c7868b1124621b6458d83d115ca2a645578a8106da2c2438080890e061c143ac87571e1a05dc3968a2913d2268c1d785c50b860534259894703860e6c9bb8ad5065a10044f9868d124e31241818f530cca20dc427881688030b6411183df0d1e2e6c45d43d1a4624f7436c433787363e1a050c0a1162d04f60638178814348c436d8b1100564f9c9f680a10f3e1e8c29f8541128e04f49f581f7049e2cd209ec7e7073214fc2a0894721de) (q (ReplayFast.packedGroup 6 0x338a0d7c5ab035e191a9a3c3af128e1504374417987422a6485d8178a68b3bdc42688351e823f3a470d3ed162d213638281ef0cd1125639993aa82f30e845888ae515320bfc4268ac308a616dc5578aff15aa27a451489a30462238458d8495268a108c5be877f11b62f442a680bf02ca05e29a2d0ad16110d3e389834e9dfb1ff477e425385f6094a8eac08f23a94b6e38d93b2a4d711b4935522f8cba48ba87dc76925b516463a885910cae42d463187df0c3243ea659c805218232cc5f153398ea21fcc3ef85ff0cae18243f0819921f701dc357808b058e1bfc93184e31c192cbe19380fb01f22cba6cad0fb1b291476783851c9747023c5d15337803a50524aad0fb12a9257e661895e9d233a4403653138a664d2a77ec59f1df9094e3d08252879b140c1e651f985e64d128eac01d23f12fb632d8beca29b2da48ea4ff99ff24532875c5d921d541d6179907488bb49ec22e435d80d60d72935c65924d53cd60cc8f34a45f1e7c91751fd802e47f28fbc53123ed423e00b908e97fb17345fe52f18c1e3242418c75910614b6e3449336a37746ec5ba52718a7e4d5a8d2c79f268d467e17a91a48ff31fe48cf51c1855247028a1c537228536fe2988dbe9b97193c6e5470f8cbe1c3a936c3472671491632a9406a1df17fc8774e9b8f3e3a6a439c50524d90d561aa8872830f061c96d512f830e44ba7dac4051f6942ee58b87bd27da2c7a10fc83510662cac10f880e9f231ef485d8b1e9ccf023c04883e49ac71c4c7c8484d91c20e840158ad515fe2a04557836d092a2134699c0c70bb23e025d1c1a30c564c4a4d0c5ed11cb068c318421f8e66087c347484d86da2b545728b111452268c2db884b0ca21c4c340867f03be105c21784390606225c44c8c49182e2d0c5f088bd0a9a3d5405f93f50a82251c0e181f9039a299c37c89a10e5a4dca425cb1b06da2b545728b11145227a44d18b0902f202fc1828897112222646248b711686314c5f088bd175a15347aa884b0cd21c140e38f76909707bc332827f1eed05e61b68179112e224444c8c4916e22d0c6298be1117a0dfc5d68ef71eaa1c14419883f038f1ccc005868e82f30db4182830303de079c0bc84b70e06175c0e344b786da20cc41a88e5101e115c42688bf1eaa12dc49686910d1a002c3988b2a896f21c442585670bd212da426c457191a35344268bad096d23861d088e115311cee1d4873b0fa923861d084950d92402a24acb17074300aca16941b1ac623841d0944321b614e42cb87b50b8644e426f8cb909610e86015942d2836358c4708539092a3b6473383d1215a166c5d1924507424bc45498a89151e2a1c39791650e02170c2e287cd24e234ca6fccf411bf14c269848ab9153a29bc7c38a38a5e31ef4922c495005650b4a0d8d6311c2399c76c83d10b36487e56b8a9b243e2c02733c5391ac6165c2c0857d0f6a170c22f84df0982399c65c8f5f02423fd605885c49ccf19443898ff51be202bc0e782fc9ac73b643fe93bd0f921f146208b3502da05c43d785c70c9216a4263852a91c350b4a0d84951ac6399c2db802b215a41f497488e125e142b632887130cfe504c3404e678056491473390aca48b358c24a941b1db250b401590ad28824d02856cd63092a506c76c87bd24990e861d08a969ac71254a0d942d00562b9c56b8b13134e27b45168b01163a358ca218b0b2862491456285d90bae114c511842316fa17a42f688db11b230fc5cd8b990cce31ac8568c68a86300aca0d8d63288611eca188e67866a399aa21c6510e264dc43405431892a2934a0d942d163a2c0456b8ae71db250665859015956206ac51689a7153641ec67f80f5113e22944508bd110c622fc77b811702ba0f8480f90149ac71254a0d8ed9285a00ac93c94312882358c32887132831358e24a942d0056506c76c9279286251046b18b12a8830cf4733543f8f3e14fc5c94d338b0234cc2c34e8394ee3a0c519543d95c629249068d2aa877138c3955439948a50de9ed868ea8632b5ca1a8a9aa48b2b5ca188b1c87432ab41d09244a86b2b9c4d389ed145a29345418ab116020e7c58e52e5a77a1f243e282a9245a31049728396a86729345418f87156123ce4798a82a8632c2c5738b1316021dfc562542f960e29fc5248ac1185a29928cdd19b161550b6601941aa8571fec48f541b892a49ba926ca8f15162a1454d8f5798f628d224ac7e91c361f8c16784951db24932753c9ad14b138867108a729a1b2b2c5638a9f14e228ec3c0cfc918662db224ac02b0fd212543d887e31d4e3d5a24ace1b0fd21f8c1678725078e12540c587811a19125639292310d92154401587e90f5e1ec43f18399123e1254a158ad114fa2aac1b6941b15c1125619e85af092a50b44fe8a93137a2a445358a5107aa108c543542d892a2aac53e836d1a972c1455f8d4b14c5125624a8acea8572a245478a8b150a29ac50b8a348e171c2c92148078fbe1f8c6c5874f100d50a6271867ea27b07fc89e42d18e5e0b42a0dca47141f0314507470ba8361c2aa13c5ad28451c2e328870b284b19fc34092871fa9508e19e87b8a8431c043b9439f86da06ac0628f87197e3e041cf839d112222646248c53122622f427783e516560b7c7a0541f975a50768938b2aa837194438594198cfe1a04943820303f24072a0ace132829) (ReplayFast.packedGroup 6 0x159c11089f29097002c56a8aff15322abc0bb85b7201643142ef90eb10952f8e3fe8f20967b0ce47294a279a3629320dbc1b70b5a45423cdcf4316151e660a38174801705dc00585ff1b6605dc00585ff0bfa18042ef879915163d3c39282ab15362a2417f8a850ffa1f143e482a9072e05640b8879b150e330c47e8b43144e308c54b4a278e1a2a523cdc7010ffa2a6c4fe8977137a16a43cd864d152e1434397926f0e262a443b9893b126e24746a68bc90cce213468889e31f311e660bb800b0bfe17f42ef93dd0ffa1f143e482a906d60bfc620839702e2289c9288b3d0a5619342d691930f7a2b148a78798967b1ff42d487010f7a49bc5588713161632ec5348a558dae1eba513c7fd0f8a2646386926e8f3716a48404799997e29323cac33b0f6108f63898d63047a1be20ddc79b0f321e52005c17700162a4c9e486130c2a02640dd87f5077e26443f041bb95264f2456f86150c2602645498aa906da2b3c57c85df03761fa45878a271e422c32513ca1d1526265c4ee8aa9073e291487587e901320db417f8b03161a1d643f0839b065a01dc1608c4d067a1edc55e8519084638dc0ef81e703de097401f848911b623645e88c531dee401c59e41bb959e007c1cc8a17148a50ac9168f9116063904530400b82ee06ec00547259db22a520ddd3dd0e4a184c30a8a550fea177c0dd8a2714bb475c1df8f02944f0cec3fa8c391c1616bc25b8a5d144e418a52ec33b1c1616bc76c87f5077e1f843969188944f0034008800f09f6288c47f43f9877e1f843ac8afa87ef0efc51341bb8fea185430985df05fe328c0dd83f714ba475a1fbcd291db230e43fa83bf0fc20b0c1fc83f706722f8c1c7820f09c63a6c5adc5c91ada3cfa52ecd0d219529563fa824f077e1f843ac8ad092e30cec2d7910691ef3324526424f801a00444b8401f8fe21d3c3f0400b82ee177c005801f15162a5c5478a85049e295454d872f13fa25dc1d38d6712ae22846469127064a0c9c2b38223044223da52aca970bbe16dc3e886130c2a1fa47a782ab15162a2452a8a911f0622b495b8a8714a223f422992ce94ab27f44de8a23150e1edc528821b170a3af439880fb0f831f04595424fa49a2a242ef8a351516071e3f48d0c803f05dc005824f0bbe0bfc00f8f85038e22bc8c987bd16022c745628b1914462c2c03090ac915f16bc02486d71dce188c0cb818d1cd1071e17f87bd2869007e0bb800b049e177c3098615003e071c5718aa10fd20db445788ad1d4d22be56e836d0fd2475c56d89ad14b20cf43db8ab50a32108c71b81df15c21d643f080770582097401f8489115e236a0e3c1c7154a2ab404b87e914aa3d943e24a55954e288c54e87b714a607b410d8aab0eb21f841cc8325113e228c61f8c17168635ac11f876d0d1d071e2db81c706da1fa47c188ad14ba2954229892b0e5a1f8498b8713078e19449314a55935a295252eca6524764eba4c7ccc3191a243c47e8c9d1ba2114c51185191a8228642eb87c5090e18d438093371a0913ee0068011001e24ca25bcb071582108c66188af11f1071e1b687e91c42071c4d68a5d21d60db41cd89ad065a27d44b789b51f56297c15584fb16b612da0e3c2370f6e071c57b8ab9131e0e6c2118cc311f2240461f882719f6199a0e3c39b038e402455d88f911fa240464684530a3235046248c9d104e243c24386350bae447c8ea41c787360db419690eb144625fc50289c5096e225c448889918922dc45a18b3918a62f8445e9345038e507a25bd07706da0c14181813d03ce07bc25b50778e063bdc5ec837e9c430db417f89e515fa2894583907717ea0cb487587b71582330c47c8c3f27d21f1200fc1770c2a184c005824f0bbe1fa43e4836b003e1fa479092a4803f1fa417f801f1c42475c1cc8f03a3421f8200fc7e9003e28dc686cc271a35007e1b690e7003e3c0c6868a429e070db468d4d0d948227c44d890cb28120aac27d892b0ace1cc447c8901187e2f444539345283913ee22c8457165e227c4508c3f17a222fc9a292ee849f2b4c9288ac70fd2343427d8f83049e22b619e8d8489f7177c68687e9159a13ec3e28701115925c6007894c915b2b1c5598453130628244f39269125623e44808731187e229c3338419165d13ee54f87b71e06295a005c17700162a2c5448a8f150a50ac45684fa915f30fc87248ad9522184c30a8f4f12e20e6450b8a351f2248b454384231d99002e00584fb980649ba005d42b02ee4b2417f93571f2248b40058aa115ba2ad41b688ac8017177c96487f100162a7422989fb09f5002e1b6936913b22bdc8048abb1326286452f90eb11f223f4480845317a2312464e8b43104e0c0c71384d50d223d54419800b047622bc41f53698fe24da29abc7f10bbe4d5c4fd8aaaa29f453c44853698f8a27ec3808cbb14c54d5e3f8836d13f64a92964cc0315a148b63fd86d3281d3e4636885af1c31343617f89e71a1920165b2837e8b57005400b82fc835f139c29641799fde18d20bbc17702f2201491687c482ef05e41d08a9902ee2c2458b8713134a402a0bbc17907422a64557836d0c4a2b9456a8b111452268c2db8f9116362c5c9648b1f21de1fb439687590eae02847868ac302ee4d1c0e181af1496031465f8897113231247c08b711686218c45e938d109a1a340e385db26d2))) (q (ReplayFast.packedGroup 6 0x3144198835107e20b416c80470ef604643138ca110b9060e3b987750c4e0b640c14d7d949a267e07a87398b2a41242b5470788f608dc48e8c8d18e232ec28e85eb1c9a1cbc6468d4d175a08dc34687071e0e24f481847079a9a263ca1c451d945a263c526429598b609fc4708b0f241a147453281ed052a330c8af8b98852b2bf490690eb144a267c58e8b0f0e7222fc487895722b61f546be82950e0e135c26e89a89afb07b46b58e3f12322484491837518a62f844428be90ace3bdc6ac868b106a4564819473983da28944cf891d114235343358d11083a268228ec8e104fe316c57e920d21d62c3c512899f163a08dc6be88bf121e255c28e923b1582159c2118f2d11f223f461f8bd1193a199c5cc8cd7090a0a4c815451d91c209fc9068b0f163a1cec4f2899f15fa11ec8ad87d50e7232ec52481ab1d563efc1ba851c9afb28944cf8d6d914232346a4c567142f116450b4c5b91c209fc5638acf1596316c56b4d0da0e235aa62dcad30e5e17ac54f8a091306359c4ab88a11a9a31b46888a1788ae26861d38b2e84ff01843f487c509422c1403087e90f8a128413f8a7c80f706ac4d08fef018601ec2a5427f80c21fa43e284a10e0223845558afb04fe2b820c1c1ab018a3284318885d0b2a04640c191d2931f383c42f889517b509fe56883471a9222fc487893b162a09fc586496f942e34341eac3991d1109fe3f4898f04fe0f546b6862d0f920dac81443d59ada024c63f89a118b60dd41bb83d51fde4d3487443d580460f544b74d6d9c26298a62dcd7505c2298a13fcc7f0fd209fc2eb85d90f920dac62d8abe931f1fa46b6898e98b71edc6ba82df05b2316a63fc035006200cc4114c5b9cce291c0d58eab18b620d47d692a484ff1dfc13f87b7157d09fe98188eb11e22e6c5b8827f270e31c44268a47035631fc31b4d6d8bbe30243968e1a9a932474707889511ba32347e887e91ad6199c81386691a92151c8704d4999922d944c4904b13ea1edc4f84c7f835626843188fef0bbe0ddc63f87e2906320c417d8151225932ee2d786d71b0d328e264933e90631d6413d88310cba322e26486fe92bf24ac22c890f1276255c864873b13c620fc7bc883291c3018446fc7fb2255212e4508c8d224e0c9419392a70acd1e3632e8d48869304f4181417782ee0d24535417782ee0d261d085ff0ffa3b6c9374177874217fc7cd406180c22a64805817700c223820bbc061153205dc8054231840a44f413141878e264dc49a9944282ef01840bb8a81030e1e3411887d7162e194438993ea846301840bb8a81030e08c4a218b1684c7099c13182bf0469061e030817715022b548f88aff15ca2c2458b81870bbe17a42f68231155e2c6c54c8b1113d228a44d1834914ce4efc4d6889f11460dc41b78bd116863bdc6aa8835282d0d265578a9907362c6c58889e91452268c1a48331149606ac67f80f50576227c45188a5114202f40618bd1168621c445f8ef70ada0f8c22b82df043d0d2658d8aaf15322c4442580b90576292c06c8b351916012456184530846237c5be42bb835633fc6758980830f018456a8b0915ca05dc5408a9923e22c6c57f8b1114462b0c58b8edb155e308c52582bb14ce0d2430986151c7a1f5c0c380cf01b22cd496281d7128d061e0248331030e4f1418e8395207207dc84c84c11fbe39bc90985c8830f1e8c17b82f51d72251c09584c9030e17221a4ca9915aa2abc6118a4b06622c441188ca285770e6c58889e914520b849df89ad12be086c45183490e660aea651ca99155e308c5258b1b14462b0c425804901b22cd4645c7cd062e322c13380831ec5212e42582f705ea0ebc4a34c8b872a4fc481c484b863a0c6c0fb839520724d1c9f843b18ca23f62030c1770762018225bca69149a1a6410d80f51d750ec663b8a6b1f360e8430986150fea35f47d88c8b0fc10a8e6118a4680c305dc0308a93279229ec3f48edb161901860bb806114d62a2c5478a8513fa25dc1d085df24622a5c1518a9b0e5e0e9c3ea8957191a3534726856708b250da151c7e91db62a52138c7e9146101860bb8271096e464c0bb8271096e3e540bb8271096e3e6c1518061288649ba151c2a302ee0e84138884b096e3e6c76485df244a48e451183b12482328c65d833523521c049f587a10cbe19744e980cf1b1132ee3de90151499328e58c90fb1b590a8e0bb8271109612dc7cd82a319463e52151c33307423b1c0308205227a08d412f8f6305de0c6415187a120e5328e0bb83a104e2212c25b8f9b24724ddc23d88af0f7a506452644b790960e842ef86130c2a1fa425b8a731db62b8225bc4b714ee3b6c57d4a31866639d225bcca31db61e3425b91b915562c5461189f1136228c486582ab12bd12de19987b10dae12dc5568a9d14462a9a25bc4b7131e2afa651c9f9137229b453f8fb10556257c5278c2314661edc4568a6f144629e2611cd2b1a7a33fa4afc2e12616228c45288a1182e2d0c43888bf175a257c66c8dde9097212c9188f9a90971fc491889fb14f909c60bb8a7124a21fa476d8ad082ef05dc0058a9904e217fc805427180162a6485d800b15ca2a645888a29134605dc2ef8aaf20160db430986151c7a0aac4258b170eb2194438992c504e247744a3809d0736308c448830303be31369a98d6298472ce46299127064a) (q (ReplayFast.packedGroup 6 0x35344508663224e350c15985d7000a153405f813f0432086c7048a2c827f29a44fa813e856732348138e0f17f635342a48b65055e0acc02a851709b608644a08a69122626a2184cd4d18d2009c01482350612383c5fd8d4d11ba350c9ff904b158a04fe2f583a7109500166a68d43055e151c214800511a203e441e8867027d0c2642f8309018a26ea1bcc047092610a2184ce0f17f632344508a4d13e217ac6a442dd88a63b2a168c41709090ace3318d4300090abe22b868c830300a411a8c8d1142383c0138bfb030109fe36283b0846b018407b80268433353480d88a10436449c3498325074627ca0c0d42b144a2c749068d4882bf18541e287e28053009c0308acf0052057c4ab8219153e2b2c70f818082bf009c014815f00c22b3c10cc72f030303dc56b417f839608d20afc02700c22b3c07b8ad711422a7c0af92a31c11057e0138061159e00a407b8ad705a22acc5388cbb153e2b2c51d81ab0bd6217c331815f043205fc0c08a0913061c220bfc17f1f7d08668bb88291175057e54f8a3b10be057c0c0c0f519c5057e56585eb153e28244c185b7147606ac0c0815f06ea016448385dd0c6205fe414890a82bf2b2c54f85eb147606ac0c082370cc605fc16f815e8303145c7df893d0ee505fe3ba8ddb07c9057e50489831036215441d8875191a228444a8303060a07cc7d482210196042c66e40f78fd2461a014d42b15a5009e470827f004e27e44dc897314f629cc5388a7714da29e453f8a831f2e17ac4958029121e42f44af402988ae11644b989f90051009e470827f004e2c2c5818aa7244e3ee407b89571acd03de56e8a19132635b4581402798b6238413f8061068e009c5548aa115622a944bd89c114022ab47b685eb07b2294c0f680f7121e24ec4ab90c90faa0abc382817f018e17647e8863111ea057c184417f83da17ac495845708b220d441d8833116a0de40bf8b2b271e08641598927125e211c6248f9d101d05fe0c0817f1c9a23f44808b4310721e72157cd6b0ee61dd448c8921055e0b746298be11c9a3f440c08fee81ef17ac495845708b224747078c8d1a9a213481193451fa239349c7901b106e2cac07b881687b3009c5508aa911c22ab462d8aa504fe2ac47b685eb1256115c22c92b9140225ec0308347046e0f64487893b12ae43243ea8cbb146e031438384a90eea1c1441d88b506f2346a254c2af09520b8a383c5d9034e18c2254c1ef109a0a34491830997d20c221ecca0112f600a66468d4d09523932013cc5b11c209fc0148987141a273456f8adb15ce2b8c39780270a32459438087030e0a0ea448e8ccd05290ea6487893b0ef60b6415b85f10bde2cac9bf908c856f255c49d890f07b218d214ac4230a322474707889511ba2e645be848903ce11342a485d91e821f34419882d06d6203c82b8042804f23840148ae315be09fc573872f18b6009c6d68a58830713049d082b6804f2b6c5738ab5052a255c38385ef046e24ec48788bf15c62b7c39789cd141a0ea40d485d906ee18dc65d8a3d004e060a1d4cadb15ce17bc2f88ae315be1cbc7a489cd141a261c846877b0eea18ac3828fef07520f8a383cae315be387457342b7981e253a14acae3141a261c48e887f112a213414a8a5903da0b84811824526f620d44168d5900890a5655a82370dae510456d8a0d130e263c51e402998b609fc14a8029132e277457c8b130bd643ac15b8a6105c21c1c4ce890f12761f048648d050e6e1cd44cf499d884607b44ce470794c20b840f68b130bd643ac50e89dd132e1c1c45f890f21921f0439b8735133e19a448c89211246314c5f08863110a2fa41228a17008a03144cc89611eed285e50e89dd132e20ac416883f106a068c1ba92e0933f1c143b589ab116f068c31a47c192ae24ec17085eb13c61f543bd8d1d07521c147f7470785c207b448e887f112a408c6f38245018a01148b4882c856f2be458985eb21d627744cb8237056e1464383890f1276255c864863503460f6439b873513560b7c3828d0487b31f541ec877a8e0f108c48e8e0f11ba323466b854d0912401c05f80431056203c0f38b98856f2be458985eb157a32ec4cf8a44805301841ac829518b609fc0308c7f005222dc15b85eb0e5e43ac3e0890f177e257a15bc2b708f61c1a45bcbfb17b231c23e0c91d10fe31c43e0886fa05e27d23e0c8a10bd61cbc50b892a8e0f31fc1a385b7134e28b453482e10e0e22fc49d886f0bd217b445b87330f8125ae9be8834916f0b84686877b0e0218ac828486f85c21c1c48781ed18fe43ac43787330e6222dc6b59023109a1dac41a93210c6922de48c892318a622142b3868b047d21be87582e10e0e24ec6868f490e0a21ba383c1ed123a383c43f88951bce4d1412280c522b100a662d829518fe09fc01488b7121e0adc2f5872f21d6288c5df897f12bd0ade63f89a7145a2b1451187070bd217b446d88d9187e2f445cd934518d60adc63448b7923a23746468d4d18e2412c5d68707158a393463693db18cd1c1e2298b7c8053316c14a8c7f04fe11ec38388bf121e24ec65d80290bd61cbc8758bbf12be22dc39c896a805308dc63f89a7145a293406281ab1afa17a42f680290e662cac41f882b008e046442e8c3f17a24d12014c5e9035631fc7a481830e0a32842ec8377005132862f685e90356) (ReplayFast.packedGroup 6 0x165c1ed42bd8f42136c0a882bd182a0d9c87c864489b7197c32e89eb11ce136c4a243d989aa14e43d28475285e466c1ec82fb05f2239c26dc94b120630646d644d58b3614e41ed8df10f1a197c65280ff02a20af42c08c1521f21e5a249c0050926097225bc59714a9097612e82e789421f1212ec00503d214e417387a10cba197c12e8597194a054415e87970c8a0d8c13d8611079d0af68c584c1181d097600281e905ce197c32e8539009a110c12e87ab194a054460a852f1a7613542c1857d0f2e065c13d8b6884bb197c32e87a10a7212dc0a88c150a5e13543cb864506c60af414b8611242a097226ad18b0f864e1225bcca5007601fc3d391d085cf14e43d282f907b61e9c3d58597009a098c15e820d00ce1c6c94f82e72282131c9ac82648953108c28c91650e061c141d48e0f11ba122402191750a91124e19e859b0a721ed436b83db1be21e3432f8ca501fe05442c18c1508e50f6e29c82f905f632941ecc4c903ae421c59a41e983d20ece389918c86f33ab4459430990121b4c60542458fea39ea002c0051cfe01820f4c2450ca21c5426081e924f637aa122c71527410016002824506120f645704309848a2b84122800500c248c401383b306f2197418443b3804e48c432f83da8613253c2a081b2848b00149188061000a09141c38b54848b09141d98061000a0e1c8cf8c7d06121c045898ab1163a29a41d8d0fb1ea50c261848245000a01841c3919f08ea0ecc582801305e631f43808d23261e077c0e68e5d073231d4254424587660c24030800505e60e1c1228d3909260ec2254c5eb08a9124e1d98309048a19840308005070e0bcc19992290636077c10091f918fa4d5498c87010bbe3b1c4578ead1632397494683990faa48d44ab8919191a19a4804424580c20014179935d00c200141c383b306120bcc12283b187620524987820b054e31f223acaf924962bf222ad28d0fa90ec617991f906ce01ac03388b326690916030838705e60ccc914831b040209148fc8c7d09d2138c0a7931909ce11542e183b11b111156030814f0a7e3f7c2de8cbb08e90ece0029231076510a66d68a56876700141d983d98fd23b6a1d9c061000a0f643cf865d0cbe06ce1798387085206cc746807f076510a663e87191d210f661848061000a0f641edc27d00260bcc1c38e5d233e0d9c0a48b35261e4a6c9cf43d980c20de400243b19daa188a1bcc2f3070e0ec40128319066a4c643d2878d06f230721d9c07d079d0ec617983b104160a9c94d8e8c87630e1c179833304020c6c9e38c7d26321c647488c1d0a7e0de67ef8f35079d0c26030802900090ace855887a848b0e14036814923f10876607894483d3194438a84c11b05060e366833322b900a607b8027070e31f460887270e5205246e08c1d20ea09dc1e78199010a1042013c71318f9006e34280890d010016002802700c22b843898e9d03ae060c8c54005804e0184014800514f603dc55480611626006c396942b251a194438986f70982463200dcaf9162650ac58785eb21d628744ee89971c3e0e9c4ab895912b625747078895114232346e88913104e449c19283270ace432488f80f9106e006c10e82d9102e07a41ff8548803728744cb88370ace27744d58fef08aa13bc317881703d20f6c00d41e987be0f8c1b5862d0ef21f32002c061004e07a40024219993a3ecc42141e98e5a50ac07b8219163a4a34328871303d1086607b872d0cc61cbc87d879b0ca207a60f486f70df24a1c13a827d16b900160138061000a2a9407b8ab10bd62aac0f48da9153907a638986510d9603be996867e800b00140f4407ba0f20a02002c061004e03dc01380ef000a255c49d807b0432146496e877b05c229a203dc0ef000a255c014802700c208644ab8e1f14d20b844f689a7158a24ec48788bf1a3a1dec1228a4d096e06ac313823522ee01ea122c93b05c21dec2868d1d0e021b2c2d7932d1c2219fc34384b1054a0a6492286530f2e00da077c02700c203dc077423587460b641f140ef81de00144ab8e1f15050866a158b1d241a456c3ea40ef804e00a4002893b01de018407b8218830314640c0421984324b9c47542199fa24b74229847b18d224b44978bb110e2229c26a8cc3224e17a4a1581f3945a27b44d38b1d211a4cf2077c061004e00a4002893b12ae03bc07b8e1f27fe2b120c0d08d0ef503be11b80f7030203140d581f311d623d45cd8c5310ca2fa415790271092165408c80ef008e20ac407868f038a35620f9c1810356031411b866303e623f44808b4310ca0abc12241f397f608dc3318181018a06ac6648cd70bae50ac0f9892d10c60464046804706f220b48458f410c4e0a3c90641f38356031411b8663055e0de4214811911aa217443b8c491a8632fc6ac837503e5060670f8a4c800b009c03088a1191a35340028aa5140225ec07b8ab10bd63934661856708920604529901b01f6086c07c8325076627ca0c0ca9d0d9603ac07a8a3728560862002c027030208d40028a830ed2353498d8c8d14ee17ac6618a6f0d96159c2248e4d01d6086474142459992335c08c85d706f1086619e80490b5e39a482a84af169a10e4042852c800b00140f4c35900c100166a68029030208d40138061068e16dc1848c69000904fe4158833008a07a41224005991a409c7078bfb1fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5646f80288c3f32940828e5e88eb14e494585ca83e70dac71b418785f23f1a072c0c5023100a601480e5030e11d40f98a9b20f62c4c5588b1d14d2368452641f381ca061c01483a10bbe19844ab895d1142209c25481f30e5e1ef41784499895e12b4272852c83e72be455492fd14c2407c522418781ca00a400285390b36061c0f98a9b24f22c4c5588b1d14d24c7458c8335281a4c2c170821b06d63b143da8b0b113e228c61f8c1716864e04348823f24e211240ef92c7241107ce0c380050b36039401483a10bbe19844ab88a103e64d0419a87b5093212a6a008a96893319844ae882712ae3534450891d0a72126439782f127fa14e476284a889332aa497e8a6115260b8478f83e301d606742c18499026112a629c872f05e2187c2548c6c8c3f2a9c9858a5e85e32a146d68a5083e700a40c380e5000a1b2ca0692550ca2358c6f881cf0f0e08220c3c0050b36039401481f324f22c6419a87b50dba19440c341f381ca00a41d085df000a07cc36e82f108030cd47f542f18cc2255c450932f123a10049ca84231f0a4af20f9c02901ca0e842ef866112ae228499789591ba2013c76880050b360f24308853903e60cd43da93610c3e0bc458a875f251a2bec28c87730ef61c0416987cd27260e541c984eb037a4abc0999221026107ce01480e50742177c330895711424cbc4ad8913009e0014306907d25fe490c2cd81f30e2642b43d487c488032b3c200937883e7146429c8635033a04cc09892c101fe4d0c0738df100d205cc17e8e9d1995039601483a10bbe001429c81f30b2e30a431692e3243e19844ab895d112a22846a688270ef21c540728c6d0892160c075878d864e3c7c9654779951e2b2c5528a4114ee0db465f471588022a7c51d8a711f922a22330d2ed0f7a4b2c3ea462d8dae096619e8fea83e700a412c81f324dd08c6366833304610dc69848a8684b33e5454741f3805209640f983a1046e177c3168a9b20f62c4c56b8ab1134e27b45168b1d149a2b1458581ab0846146431a890f122e247445088dd104e199c1938b7d07c20f8c38180f108a20dc48464295953641eca198ad681cb039455442598d9a42b20f9c02907423b4411b85df000a14e42cd833d1fd6437475781f3163211549468957161a35340ed84490b0603ac5688afb15562c5422a895711423c7c14a41f3821608dc29c81f31d8a198456b8b01163a2b145858259121e247446e938116fa11242c1857f01fe251212cc5190c6a067438a8b350f86036412c471581124b5a330d3990c5b198497492f725d61ef414a44a98892160c07f8039270215fa14ac72f150e2a4421185191ace0adc8b2895b11ba1c0c38289130c5a12220f9c4a9153641ec5898ad715622c044d389ed145a2c745628a83161607cc398829511422374192868b16f90a561b688bf121e3d541ef8f2d217a42320f9c36d158a108c71b81ef163a2c0428c8a2d13da269c8b287010e060a5445f890f127633547aa90bd03e64754228891a8953419425486618f7a2a12254d2f725d24bac3de84a88c5b475431a44a98e5e25dc4de89fd150e12a454844db950e42cc52841e980b64742072d2fd148a29ec7c38a92805307a40028539005235c40728b19000a165c2cd84db0bbe11544ad89130b2b2aac57d93f71e4e18d226dc62d000903960f480050a72039426d85df0c2204142c18449163215d622a89571a9a4a340ed44db8a723fd42c04409895a1024505442995562c14207cafb162a2afc523917914c503960f480e516320d46555928d161a36b453141db8d1a2c32072c1e9000a14e419e8feb0dae2c640ed82f3070e3ad43c29229194a036410090d118fa177c07241db83d200a4002833d1fd61b5c58c928d0a7210a40ed84130812103c2be85df1da211544ac8dd126da096e3e684eb2315076e3d08b19251a1d7c29c866103b60f442ef860d0c2211540078d3b12b2160c6e880eb09b617247398149037a04cc12d909506a24db43e644db8bbe11544ab88a10b7e369c1b44429800a0cf47f586d70a721e9417c8ca507a2177c27780e58e024a3422a936f12b100a60f4802908522b42014c0e50caa194c3d0802903d200142cd893f02a214e45ba8c0f0c1a15d426680b700d203a2214c0e50caa194c01481e9000a14e465284290bbe136c2ca833f136e4844075854715062c4c5348ac5149a086c0208707818a4432322cdd71555165632985390caa32940a884290c1a1e8407f9211016e356c3658129181e38cc26f8f5e89b700140f480e50ca614e432a8ca5085218342ef87a100521b34757833d181e42840a88c0f0f9a38cc1b5838b0d0e03a40ef80b701d6136c5418ab1160229341818c590b29136e22a8957112a22846eb940488ab4c9c22a44298a7234d42c040e5800a14e43d282fb005207a426d859b01ca18b430881bf254210a4277462d8b2e436a26dc0050a721e9417d82f903d2136c2ef85390f4a0bec17c8ca50cc613bc60881490b92102c2c180eb0f36151e9468aab1ace0e9c702895689df49843e684bd2315136e29c8ca50afa135620585c2885330441c5913684bb19fc3e68433231507a6002853903d20bcc762878d036507a600281e9159e2a7c5698ad70e5e135412e842889270a9410743d9854e083a15ec2c304c907a60f48005092614e415e87a507b2) (q (ReplayFast.packedGroup 6 0x1aa2137c475004e002c9af835b002e0be46f888550a4a12e436086b30d7e013c23882850d5e053c0ca818b03a60d9c1c583872316039c2e3826f170112e6013800b06b6215429286a900ee0eec0a784b88a4b0b3c3b244b98016009c1ad82f910aa0e64108822903a60d9c1b58525163a2ac425c8a6890ab0be44b6827d0f9a0d9c0a48b3486b74d7c1ad853f1fbe4cc403e8ed9079d0d6e3d2835b0b89009e46f8026900f00ec01e86aa8d3b170c2e2814f08ba102c01e40279cfe009a0facafb162a22d458240278016009c29c8b750b8a07d4129c6590cb61c520fac7a505f2479c9454027801607d401386590cb62dd4040402783ea002c0438085004e1afc04a875301de08442328b7504a602047368b8d06d62c64292caab162a4c9c53184b985c225a2013c1f5004e094e04380850a7e4d242e14027801607d44038b75004e094c04084430972471c27f825b0b8e14941c3919f10b914960428d23037a39cc29286c10d3e013c45887c90f4e1ea40998e968a4b03bc1148e6d06d620f225ccb7503ea0204013800b171a14940fa808516ea002c40382530102042442a8b8d009e009c25c869d0a06171c0a48e73037a22c413787c891630e241ab88b0897307d40428b750016201c040810910aa2e3402780270d5e39b48c5838b097206f4073850b09ce09bc3e248af95ae2b145418a69149a259c585485580162dd40fa8081171a009c40380ef1cda0dac1c3883c900f2dd43a983af1c560202314c6ab0d4e0b343b245c18d8208ac35541f583ea11d6481800a87431184847426f8f4e04b474b41f583ea009c0058b75120e0e8435f84750f4614fc99883d90eca09bc74d83610712397410743d98d5208b40e98d1f22fd0e86005890716ea07d4013852f07421e8c29f847108864cc428e876510aa09bc74d85c104b639741ec451d8d5e0a140e98d1e8743013c5ba800b0f4a32a42e2847505e61e9c0a492130f52039c0978e9683eb002c36088af03ea1e7c32c865b0cae2dd42e19293007a00dc26f84aa83eb002c457847b0d8208dc0138b75120e11d43d1853f26622e3411484490d521cb43b2808310aa09bc74d82c3264605241b081f503be0e84036836b09a2201c48489150c52147447988e114e6330451e4909953e2a845528ab114da28dc2f58d1a8a3b242428e8915958e2b2c4708ad68a3b14743144807a41a439c53f462996022b6c53b8a41074e283a28ec51d15ce29cc51e83a71eb514762ec88e1134e27b45168807150617b42f486290a3a423445f83e491c317ac470490995ba2c2c9138dbd148511d63d285c30b8a11d41294907920e1e8c90c871909821f3490e85c6920f1e948de8b7f0e361f32457c00b115e240e5ba809a915f22bc00548e19756387a45acb7d157d22be3608b7502ee14fc2e185c508eb102c0a7845d8d5627dc35341778d8211c45c68176804f002c32786b3004e14e41af87a505f61c548f386ab0d4e11d4847822b0a0613243b2425d8a7e005c1d79292804f002c359864f004e021404380ef10ee0974232893109fa22bc2538b75087211748c58e6c915f08a493e48778a0613fc353425d96ea170c29f88ab287d03be35485070d55009e00586b30c9e009c12e86b30c9e10440a48c1101dd09763898e9d240e19fa013c00b0d66193c43b825d004e22ba12ec64f16ea10440a48c110d0219fc12e880311561aaa208c5c708221384a1448af8e26509243bc00b0d66193c8fe8b7502ee4d54394825c82ef11c401d86aa8017002c00285ff02ed21d619a8b9687431b5c19e89fe8017001400585fb02ef0c241d0400b800a002c0028177101639ea1a8c18b0c9505de00281770b520d443688ba086a300141a887fd278514961c3885c86a305dc00283510a49206e6dc8dfa86a3206c00281770ffa1f243e282e70f6e0dac380835116162a0c71f8a688a4b16a43fe87c90716462c292906890d7219c03f445d88ba10bc040486785f631e20bbc005001605dc8c0800490bb0bcc612836102920544459930e849f432c7d58c4f09f6093c4b38fb090ab09bc9a785c4908f005c795480795ae2b9c5138a8284df2dd413b826f26aa01fa0bbc005100e002e0058176836f0cec0db4807900e177c423881b000a1ff43e4836b070e4b34425c5ad21ba212636e87ae908f20ec002483d95a2352c53e483b8ffa0b9a40dc005102f1ff48c34807861200123e0c06b09c62d72385c683054e19fa324c083010a328a1c7c33d1d5d0c263fe87c90f8a39ec1c5918b09ce2e043248643262216b40dc40638fd2280a002c0050612183c1c787f100c6201c3d74413877a1f8a1c7c0050612183c1d0860f0fd2386c17387e302be286c5c5850308e90c2601480050612165c20987c10ffe31dc59e924286131f04002841300520e3c4048309111a1c2c58c8ad1161a2c145238abf08462a544358a628e1700a41c7830908261b14771870a871f1f040028413074218440148539102e1ffc69487c9071e50ec5ad4817987200a23e0ced900511e764cd89e1144221023c3c99313b228644204715807a00e42c344cd929a239c49988ff129224246168914882739fc014c0292462001438a83a10c1a00a43fd87870a721f243e28c41187a05b42e484cd002a005c20982fd1be11e5e36982588f0f300c014435f8caa0d7a3afd3b706cd) (ReplayFast.packedGroup 6 0x61c41882fb13fe277c5018ca28077253c4998533089600ec32786b30f4a03dc074843502be29042e28803121202cc355808302ee34220afc6130c2a2422074c5330d060c3c0e7855f01520bf201dc0e90a664ab422580e9107a00ec80c894f1266184c30a880308ba458c90592f500d21eac954875d0e8d00ee0748533255a112c074883d02be14cc4a785bb2032184c30a8803181e00ea41ec7a9000d00ee3d7845d0fae196401d86ac82bf253c074901908961eac3d6894902be303c401809b08b903a69d480e908961eac687474792921f7c3f08615078e0b2c513835a81d3253c07487f11b161ae43a3815f107903a642a80e92751285e0d483e081d3253c29985bb08961eac3d6815f16ea03a242ac44b275218543098533129e16ec72c89330b4e1eac3d6883d0eba1f745c8800d08ba1e8450b807b06663e2241ece4922fd0e0e179874b07060a641b3444b929e14cc41e844b0c9e1acc21a87a5241602cc40381d501de200c355444b90aa14cc41e9019129e287452c8fc10b4e013422589330b764a4c93f8a371006295a52cc7e90f65295e299894f0b7640644998c0f142e1d741e1807f264a1e9c75b4a539a421f9a520c75b2799288e32c8470943b1fc4787483d907a21563f48d0e907b253c49985330b7620f432786b3030a1e946e487b10b4e0bec7958a070fe21f5c02681390986185411581e8907b253c51186130c2a20f47258354907b28745118933129e01343098615146e112c30a8613129e215441e4a3d8fd21f8241ec533129e16ec499883d142f185430985df1406313c865809720c63eac50b84fa946f1b0467287b10fe21f5c0f4822b1c06289e356865910e5288e3f4894f08d625240af87e324be2dd48f24a1d8b4e4ea250bd1790031284e8418498940f14cc8094a038c261854008494f8fd2253a4ffc5330c261d5c26392370b9619749ec416f837a05bc2ad43918a660e445f549d39f5626b47a749b7802a005c17e8ebe857b07a44fb82bc933f493c1e38077140d2676068855c932f169c29991469327168c61449879b1a18d24a7c94f13070b9c687497ba0321bec2fcd0190bf21bfa4a7c94f0c2604d24b9c5a721b9259619993a692bf2bec59b8b14924b2494859494f929e38b43b192ab0fbd253e4a787e10786343a4a7c94f0b4e257600393a8929f0b24167894f12b714cc06687c9000e42942af494f90ce343a4a5c5a314a925263098c60927f1b2c5d7493d961a2afc5708a631236291a499c7f5048a38e21aac6b906a924c604c891b88a64f9a48ac75522312426238845c887f2e4c795820900d610fa481c7fd25c923de43b840b08b9111e0058447011123ce5f289d2916b1d5437f451d807a00ec03f88070d5a195c3b241f5804e07d43f4815e86ab1d1c8bf41f5804e002c1aa860f0c26147435f88b110aa07d2458c017001e11c43ae896483eb009c1aa860f0212002c28e86bf0d82013c359861311620f0c4188fdf00fe465c32c87a70f5237240fa48b1802221ae02d803d10bb325c49f451d804e0d54309800b07b2147442ac00d107b0f0c350c7e9232d16f619a89c687b3196c17c800f24be1d741ec451d804e0d54309800b0fd21474292c3c3232d1476008809b100d10a63ae807f08c23ada1aac027001611ac2148355001d10a6005851d01361474005802708d610a400891db01151476005802708d60d54006446b878637fa214c00b004e0d563ad8e1a83eb492474b40e98136201c074835b1bfe0042074c75b08d61a9a013c00b004e07d432c865b0cae03a40a7819906a903a646f80e88243193c3cf84670b2e10242c187b50242012a074ce7f001603a40fa851d0136054432b865b0f42009c2de8ec70ebe002c35f81f50c9e026c34b86c10cae1e7c01385df2316303c5c087a70b0603fc214451d804e17f400581f50f42026c0a8800d0ebe1ff48c583159702303a074c00b03ea193c32b865b0cb21e843cf80270a4a14743508505007a45fc311815108ce15ec2b9875f016e1ed41b5831502e603a419e883c8a3b002c0fa86570cb619643d080270a3a021c04081510b7b0f3c03d4525801607d432b865b0cb2009c2fd85fd09de11c428ec51d00ee1494356451d8a3a45fc356807f058a219a28ed23f059221aa277c5a9097b1ff43d74355810601f417d807a83eb39fc0fa4309845e1b1a0fac8df03e90b0e28285090d4d07d6013800b06124d7c0fa801705f248cc6f885bd10aa020c0cc92030eca0f64857851c83eb002c9af802703ea14fc29c9331107636220fac00b26be0c2401385df0586020c3008611029e01f460f876506aa441435986bf089207d21aac3090586002c9af807d0c52102c7e041f595c22d4c0fa8ad08587002c3d2935f004e0b0c1aa883b05ce188c3d383da86ab002c013935f0f4a0b0c998928906aa188c8f3926b265613bc1b284bd231513be005935f0b7e13bc20a844789d2111a1aac7fd0f92462c1aa84bd897a1722161c807058611743fe840b0f920d542e44855801e09dc1b4835b059e1afc23889648587188c8f3845c80f701ec1b442bf85860afc3544309804e002c04386c70a0a142435386c119ce021c04287a324f616f48b040278612009a25ccae716da2932137c8f715ad009e46f8e7f004e09bc0438085079d11d65588a1314d10d6e22e80771716))) (q (ReplayFast.packedGroup 6 0xbdc06b800d0eb2450c08380b70b7e051c0368eeb05520a9c6b9414381ae01dc9f693932072450c0df8799166904d601d807703f610dc21681770a664e4c7628b7a807707540a1807702ee00ec29985c5026a46ec8a180a71ffa162c0b641d582ee184c0a18615001a20c4307807700764fb48a1816d95fe2a0454c8ae514962abc1cd8780828705dc1ab81430a663a7a0a1c03b00ee07ec21d8357050a10dc216841702ee14cc2e2813502da053c0a1807d031e00ac0368b350cbe1f341b582a1054a1e940ea829b0686097c5fa8d0725763b3214dc02b0a6616942c08a1300920a6a0b6c53306ae04d42e281fb00ee10dc21d841702ee00ec0a98149055a05b41c887cd0e02162c54c8b09257e1d020a9c06d0986054a142c077086e10b421d81770a66211432b87511666499c1ad904105090d5e01d860f00ee05dc0fd842d091a10ec30a86130a664fb41ab84d9093a0d0c36a855b093e1e443eb8759057a1f2404c809717ea0dac4e94791885a10ec20b8a991612251c55792c507361c043a0d09d2435127601d860f03f613640bb835727da01dc24e8ffd0dab02e43c844d980ee05dc216848d0c2a184c30785a5055a2cd43e280890fae284c9628036891b185430986570ea20a1441e89df091a13620fdc7f702ee01dc2998b33075e170c2e284c109be1b549b29375200a01b449989490e82494c03e88450cbe0bd40fd8273005611e491e81dd0956093449a9392929300ec0a78f0c9267020c41881528dab1fdc36a807692131b3c8d348b580663a044e647f78c1e05dc03b803b275244042d2835701724fb43c8caff15322abc572878b8576292a38bc0a90f1d0d5e1ab82e68ab317fc2ac470b8d6a193c38546d58a664f54503469d982231f234ac3c32769076e22481da8bf3193c3d244d9829a32d2269d393207245aa225c4d909a618ba214c6c3045610a432d86a887b3118420a41fd98821f320a6c6590cb601fa03bc17707b21b2434e803b0bf201dc1ec802b02ee14cc2258695075e170c2e284c102860534036871703fa251a34ac07700762c44584844b010a2b0c58d8aff0a320f640bb85330b861a549568ae52696114c54086d50e5a1b9459b8c69124e24b46248bb122021f3423f80b906d64ee236ac3d90a66294a225c0770bf20f64015844b02ed1af696c8a868d3b0f642ac45cb829a172a34ac3af0b8a11cc0c78bc48bf305dc1ec857fa37e130e38d86d488ef136423f444b8a661d04956843d27ea358a1ecc8730076183c2ff80770c2611dc2ef8177158638f457f8b1115ca2c6c418875908a614648b3847f082e14cc88093a90afe4b042d984c101a2036c03f8b3525bd0d7e0b9825286af1f5c3ed86150a6620c46fb818714061e3c3d292191c021c6437d91550b910d066298db085fb4efc67f93ad14cd07f632a81fd0d01094e608806d0f9a0a94340416986ae2e1c3e641358fde04d20afc1a3211903a617c800f04ee497c1b040b39a46410a051c2a9287501de03b80a30166183c07488450cae14cc59985c524a606449b0835a81d3028c03b860f016614cc0af40b38ea2195c307846b246e12ec8a640a381d201dc30781690146193c29987a50b861714968893301661d048f392f88147193c29987a50c1e0d7c17d8715086a028c261416981d201dc0b48e570c9e14cc3d2860f0b8617144849253032202cc8a69361089505a6051816881d303a403b860f0a66170c2e290190e8244d40c7825317de1604236803d0b1e14cc3d282f5140d03a603b80e90c1e14cc0b4875b16ea094c2e2869d029e0f620b4c60f08d614cc25d85f922fd03a603b860f0a66170c2e29019014603a434d92f90f2103a63078340814714cc30785c50b8611ac5ba814f26921a5203bc53302ee028c2ff8beb16660ebc422819108e201dc64b40a3814605dc0748169108a0ebc3a886570a662ccc929847126c21a9a0b4c1770a662d9c3a8865701d2184c30a82fd164211c4142936101524402051c17701d214cc051815fa55a494c422408b8782022a051c1770ea2195c074803b0c26185441e80a30fee1af43c5816902bd1e2e3a88657116a13242388c9700ee0b1485a878b0df122d632b88b51d820b1c85a40a38c2618540bb86570ea220f4074803b01462dbc22e40a388e2100c05193a89267005c0e7940309c61a12484c5330b86021c0418e330e8115663f681348683494c3f34169809e14cc00a865911ee3adc96085c9080615640a9921326960d042d9816902551fde3fb911090e71fac71648558eba08ac3548a230d590bf630986151162193c17e843502bd028e29988730806102c05140e981d205da41ec6130c2a022a3a3c0d707051a5634187a50cb61a549d287e709c6488a341c2f90f1d17e62e18b750895130e299864f06be1c2c3d2935505f6201a225c8770cb6130a17ec5ff0c2a184c01d864f0e161a0c0af845d262608245018b91045604e20bbc03b162d018e1708063127634145614063923a19a40f68a80807700ec2d1894f0d7e0ae201dc03b0c1e2e5403191b28077253c49985330076195c3a881770896184c30a82fd0116200c9958f1b0bf21be2225c7510cae211452083af08e2325c3538bed0596441217ec03b02ee253c2998b670ea2195c30986151162022c2af92c101524f4a0bbc94f01d314cc5b387510cae) (q (ReplayFast.packedGroup 6 0x4ce4481408b962e007c2ff808b14562c5c045801f0bfe0cb43f18429078e265404b43c787a6007c2ff832d0fc610441e38429803e43bc9f99258882312844b687ce86df331c54843378d6e41ca196c01f0bfe43bc16787e2832b495c74340b78eba1f7a051c64f2409022e3f6801e80c7225418140618d82344a015c40b08e1007e01d802b0016007c3f48e1b0fc631843a8806303220184359864f08210186031803b0056002c00f8e1b0ea21fa403087e280c700ec015800b003e386c3a887e918c2018c7fb40619bca1f143e480a324b100ae05b801f162e0dbc58b80b715fe0184031801f1e1a2a6401d8ad500562f149788101032a13245258e5727da0cb45578337150100ae54c808b00563c3401d8ad50a7232bc557839b0852510c8568a81047a3e1c5254429953232bc557839b0892022c5888f0d0d922c6c01d8ad50a722c24214872d0d1a24b45d88b7d158608f422f8a4b065a491a214cf0d0a7237b472b441f917e02e4867408b9e1a14e404543d1924a35521d7c64f0d621a9a1a5c36d06950b1e4f382c6865b14e494a8ec50dde172c38a423d820243b2045cded1089018600f8b17016e0dbc58b80b7003e00ec0308aff00c6195c0458aaf108a3c340c8818b075e0e643a88a9915ca00ec56a86c924b22c6c25984c1047a0f441968a8087a340e49f58b3502ea02e406c878a865b2abc32b8ae506da34cc1e8832d083d08f611e8b08883f0db46248303060a2f4432b8a2913d2268c77b8ef314ce07bc0f3813d10664d1c40782291912213a1e8c89f117a2d2c7f1821114ce1aa48ce86ae86932f4462483490a91022e422875101150e460e9822e86df1d5c9f693cc858f2b2c54f8a711f9228ea11ec713251e4d8411e429b97ee434a05bcb1700c6007c14d8f0d0c920f1416380b685371d5c14d42c7829e480c483807d0de2219a14dc4c7171e49fa0bbd0f11a7d05b611183a3064905768ea8488824b196c11480ee8247107c420411d9586108c5844063803e00ec031800b0eba386a031c01f053605745728b170eb2395c03186510e26498a031c15d15ca2c5c00f817715322abc1cd853900762b5457f808300c60474648857d221e13042cc836f149634dc7c3939315010476031801f02da2bfc0ae8ae5163605dc5578a9907362c5c214802b0a7200ec224811d0b0203ac2e184df197212c401f93c114ce012452581ab19d904760318177003e2bfc0ae8ae502da2c6c5578a9907362c5c214802b0eb2395c1d782c705820b2c29c803b15aa16645258f8715023b144a3836f1a6e1bec260839114ce4a5c9df40639612007c57f815d15ca05b458d8177155e2c5c214802b00761d6472b83af0fbe020c04383d108e616d45e2812301fe04740928039133e4b1453387010e361f0c759806288532c2401d87591cae0b2c56a8657192e498c22484670e022b0c2118b7d213a236a1cfc01527c10e462cc849704ca4e4c1a1436f8eb21f9c163839085532a245478a9116fa2a1a14dc3bf21e905760ae8563007601840bbc831162d05b63a78b7882bb4454557875d003e37fc165846b02ee0aa41638de515fe05b454c8b1b02ba2c5c2a0839e82bb17a42f682ab13d228a4421882f1656021c2b1875d05960a6c58489a3058e0e64041814d00fe22c423d842914ce0b840ae88bd12720f8c878862b20420d5a0aec2e113d2268c5e88c491dee3bcc0ae8a81117e0bd443f88a103ba33fc0ef939a82bb05741abd397211a20d41b783de82ef19641ab86ae82db2bfc154801f1bfe0b2c0b68449192e2c5a0b6c46b15321d746f28b1b0556159c47e8901191a374464e8827121e42f458b865702ee05b4533439f8cae0e469b1914086af14fc26a42a980762b5214dc64f2331007e01d86130c2a007c501805b001a003c01e829b10ba002a151c6b30c9e117214dc01f1c79097e64b8ff682bf0034007886a803f007c0af803b0016097c3f490b4850b195c360891484bf00ec00586570eb21854309860f05960b1c1ad8c970dfe1afc62b415f803e4fb40af41fb8e2631320afc01f1062183c01d8061003e057c0eac7eb13f5057e58d801f155e2bfc01d8ad50c1e20c454c86570eb2177c0af890b126e22ec46c90bd03aa299c96a844902ed07564188a990eb20aac0b641778cae245411581390d862c245be8ac282db0e6c4f489a305c23f8c4df8cd915020dbc9f58fef1c29057e6298b3915ca159c1cd8449188a325a0a3ca5117ee435a00fc03b003e2c5c00587f52221007e309803b028e1d3c58b800b003e1fc435c82cb0582314435681bb092232aa0a3cb1702be2c540b6803b162e07d4005860f0bbe2bec5708aab160a2a540a381770b7a0a8a0bbcafb15c22a545558a2113c2266c53e81d514c60e7c65d8a46828f183c570803b03ea2a5451089e11336002c15586130bbe2afc0a38a6305c20e6c0bb8d651a090756170836d03da46dc1cc86a082ef24ec4a188a1191a209c1938325200e159c66c80f90426113c596416d80762b420afc03b0016185430986b30c9e0d6c35041478d8221520a1c519089e34140af8634826b077c13140b38f9202cc3e2410795f22ae46618ada807721cc01d40b7878a1f9a03bc86f13f100ee2ac817700ee07ec21b803b016e04d400985330dd2050a05bc03b00ee07ec21b81770a66183c3098615026a) (ReplayFast.packedGroup 6 0x16343da87fd0196040c0268bcf0ffe1e042989133087a10d471d8125172a160c2828139040607e403680d5194904e621a864f0a62358c3408f4718221ca43ec80d50bf2188465291c301060bba092d221213607e409282290106358c3b281388197076c12c80cb226610ec3c840cb819644ca1edc36d1eb23352065c1db04b216345e781fd0fae1fa43fe8781085a10dc2478ba5172a112423183db0c420f2c0c980cb0cc249ba065c1fd174a118c3f48b950ffa11241ed862103260f2c21b842d0ffe032c330d18b0d060d8a065cb950bbe07f45d284490cc22e540c98531163a2ac45808a83153641ec065836d0daa48bc41088be87b7177c0fe84370ffa1ffc3f4858d0a623ff43ec861101723ef47a383db0cc22c745588b0115062a6c83d836d1eb21b52330c66112ae35343de8a9718da2a4a1edc3db23164e243af83ce891f076c12c858d179e07f421687d70ffe1e0429886452366123c3c580671c76376485292212136020c17791c30f9a1e9432f8d228f1719146ec858d0a6203842ad46458b1a14c42a3c1970f15115658e8ab116022a0c54d907b19fa30cc36a41fd8b1a1e443b741db8fae1e0436686d70d821fac8fb87ff0fd216342988547226638ec3cc80db01a203ac03684e9086232940fe81db163107f60c381fc83b7191494688a311422d0c4ab84550bbe076c8d945478fd21ff43ff858d0a6220f42c1857d01d603fc08085df0fee151c58c47f780ce2cd43fb884f81124ea23fbc067166a3b84310850125b61fda41ec06b208244ca418cb19103b1eec57747f78a6226dc9618ca48fd744cc36086d70f231e443cc47d99f863ff23ccc58d0a621e623ebc58d0a62252c79b89730d821dbc3c88799a09e2e523c8c58d0a621e2c0428197190246ca3c5d09b0ab51e0636987fb1e6d1dbe2988556820743fc5dd8d9b014a040c7fe86211dce142412691c88e9f169c29b899c8e2b1c5458f47418e0636ba38ac47b00762b5c5858e0f0e2a1d3c0f6874114d11d3e5858ad7123a2e623a0c54d018a48b4526471588f600ec5858b1d0e821c545804741923a2b5c46e851909122e6448e81ed03de199c44a8e0f145a269c38085491e821f34416836b197e010a38ac91d161611ec01d87fd21c91bee3fe90dd138629a2378c36b1c1e24742a6830119ee3dc2377cc8d1b611ba64618af486e7236462988c2821b167c25e40cb885a1e948168a83153610ec585841708f615142d186e90dae1afc5348b1303da086c3358c65021a35bc4918045113e2fa4416832906060c1c428809f06e6032a374c5a3085a1e948168a8315361ebc25e87ff0ff62c04558907b163a0db436a88bf112a0c1405c8ffd1dfd1b56558836d1f9211d465d8a4c8d070bec34146c9912a32fc56b46b18a8a169c83f8c9e8d1f03c4076868f090e11342288b2c8d1f1dbc347410d9232248c59c888517d20ca4120810d060d1a864048c36847319a43ba881d051608e40f8464ba0ce2ba2324cacd15d6173457b462b8f4614ec45583188c3b29e457591e915ed18565b68ceb1375184e36087b08957153456b442f88c210bc255460f80da304472345ff8f421e8c20a45e98c3a007c31145bf802a04222dac4fd0a12192a2acc0df0ab216fc2da831f03fe17a22e5c5350b9517a62b0855b086a172e29b89448b6b01a481c4007a6ca037c0348007207216d22dfc55901be01a481c87c90b6b1eac18d455981be1e8c81684350abd141e6c6856a89b3037c19a85a722f604ca26ac21b170512e63128ae71dda3502259c8f117a23274486848923aa18da250c38d0ffe1f1a24bcad70076128424b8af489430f4c31280291d4a14bc0eb844325ad127e478849d8a922b5a24bca69158a2c2c58e84970b9a14642a491ad11e22f4458f8ae71ba2327448690b316fa3d2c6a9872d089229342ef859b080215f436e879f23c24c5437c449796022c7c23ec7fd0f890de619e8ce486af0a54672800a852b0ce41ab802720f62ac41998a8315ae0cf45268a9b06da283c14a8ae686af0ccc19e833915ea0d5c25e8b0086af05a43d7429595062ac45268ad7004e2a6c1b68cbf11222ce467e80eb176a487a0b4ca831562293456b89ed134e18940d585cd1e2249d466088f517a21fec2f38be9104e243458e8f51046a0a44a054113852a1ffc61c8d0f00162b5c8d58c0d2335033654d8a830ac60db41cd8428808f2ac452681ab01ea18942b18a2d13da269c9188b1d02d2033454d8cff0576308c44f88a5114202e42f485ed187e218c4388913117e045c2b68235203e0f844218b2b14d20dac0b1882f06660d5c023832122da11f40ef82050cda2c2a066d231163a29340d58387004e03343e6837909220ccc3d58a691ffa407c05c88bf10be044a248c2f3063644fc06f82a700d90de61c387cd0e322c620b4d231073241ec1798e5d183a0e1c013814902a214cc34e895b02d21f342e18b35053a3b1c395837909d20c643d58556891b173469744298972293445088bf1d5510463288713215a1044283869b0ece19bc97944118ca21bdc37c840b0cde4a1c35b8685039a26bc8f3853d24090f1e00f8a8c83371f5c3ec819a807315f42c186170c3202bc01c8b690eb227ba196c7570ea211ca14fd121134a05cc608408b803e49ba01dcad7053e2c2a00fc01f011617fc01d800b03ea)))) (q (q (ReplayFast.packedGroup 6 0x34433894d0272006404c800b1a8a1d220a9c0e70f5a164c2cd8597001a003c008886706720cbc266843f0ca24ca2073c0e714b2054a073c1530fd2003c008800d007a2da42c281530c0a418c0db8097194a14e47828867129a17342ef80e721ba0ccc86590bf1f61039e0078011001a00f45b4858502a618148318139003206dc04b8ca50a723c14433894d0b9a177c3d180371f560b841278fb1067e039c096819d118a05c2073c0e702e61f220b8c19d037a44bc66a83e302e24224467424f836e025c007800d002204e400c82e1007a2da42c281530c0a418c65285391e0a219c4a685cd0bbe35a486581ab0c62245c4138c2707c906de008800d001e329429c8f0510ce253401e8b690b0a054c30290630b9a177c09c80190fea22346258e0b0f5e432c7d883391e2233047d58bd103da243462786cb1aa613ea0a9c00f001a00448f18ca50a72452209cc011001e003409c886706a904e60078011001a00f401b824f09f6149c36885e90272168c2568437036e233429992910a6600345f5855b02d6054a0dbc139049e13ec8d7885c8273475c0078011001a00f401b824f09f6149c0db809720c6253409c85af219631ec8f1801f1e0a0bae2e685508273003c008800d007a00dc12784fb0da2282c09c800b1c320baa1aac24f09f61b440078011001a00f401b852716d2016c5cf85970016161470c8620849f0d548f1824f0ff638b48a44355849e0044007800d06aa1fc4433809923ae114c3e491a306d63ec434888ff0d42432c4b98fab19ea07b45ce46a188f6337c07a88fd12022d0c4538e071af20c9a348c7f1123d15462f08d2e849f1a44008800f001a093c35c80990da63eac0db80970aa2475c22993af11be233a348c24f0d72002c175c85d1e09093e3fd800f0022003412782eb1e0a1a848f1869108f6158c3df88cf230248b42d887ae8d434524175c00f0022003401e801f0016009c7a2926e849f0044007800d285623fc4a681b7012e3eac12788cd003e009c91888cf0ee23ec2127c011001e0034a1588ff1f562534211847b036e093c83182eb0b9a1cb42a488eb17361eec8f183551aaa0262127c00f002200347d59181119e093c3918fb0849f06dc04b8011001e0034a1588ff0ee225320dbc24f036e1a462a891d6836f093c0db8ba91f62007c782800f0022003401e80370d2213ec29391af12e2418c4a690cb0b9a17845a24691849e06dc1aa809900b60044007800d006e1a847d5880912361e5486541b780b60044007800d006e1a847d5824f06aa026410d801f1e0a1b4427d886b23ae114c3488823125a03d443890cb118606dc831486b8aa2093e02d8011001e003401b86a1049e333c7d846a18da62f9a127c2ff23c6003c00892650d42009c782887310d6475c2fa824f189e1b147fb8651087d093e8eb84fb001e0044006894d05fe00f401b8663049e06dc83185cd16c621ba458c6b91e8921ae43984fb001e004400691e30d42253493280271f560bfc01b8b6910d623fc4b390cb0676166c924486b801e0044006803d0d8a10fc602886a90e749948f186a1004e3c140078011001a253401e80370a4e25c483186212196173469391d70b2e4cca350cfab10120044007800d10ce3c048eb90cb0d4213ec43990630b3e314449848738d4213ec4048f0121960034007801110ce475c7d5803d0bd6442c437c86f01311a862d186a090df1ae47a28ff690cf1634433486b8c424692293c5a90a4d219e2988ca48a4f1b44293485d8f76478a42ac06704ea4502428c9951fed1e4e8ef8c8a851b3e9c1d383e107c60a3411a85190c6a37e431b440988a63b4c636417f82fe099a166c4671416102400b84071d6e1aac59882cd1f2512be24c84fd095d0bae0dd82eb0f2515ee2bd819708b90dc65628a6f153a15143128a3906e2009c55b85cd0bca42fa070c06101c21eec58540e18b9a35a4428842301c215245268bd10bca3dca428cf6f0f762b12070c5cd084614642a488f117a232744868f4b01c229a241ec64f1e36208682e86aa900f1e841c2874b0ec20d9c3af86eb23d51fde02584b08fd73d5c545420d949a0834558479195ea2c045738eed130e230a10ec1d704391e2e508801f14591e061b982dc8e930b8428c8041035618dc487891110fe23746e88d31090e1a2c7f445298b3e3ff2175c52900d60baa36ac7bb15d51a8e9fb8aaa88b7383437b43ff8f3e14fc2a0880704523c720abc865022d03b602081ab10be228446e811702ae121c7a5845b01da0ffc46b45478f7628fa279ce6115ad123e8328b0088e30d9c1b081911b9d0ebe83d926d259509865588ae7149a08366118a9a83b70e9c5514125824a07fc7e541258ff6049432786b91a261ec40ed8403081a329c18787a4830749b419241258c9e1ae440382f7030604943fd87af03b608342458f16841b471c238820d045e03ba106c2bf1955076e3278efb075d04e61d787490545049635c864f100e14f46e1407980f20462081c8d111aa20fc02c84f3051d03862f28d52819704940ed82590fae1fa42c687b50ffa032c081804d179e1ffc3c08531226638ec80c87d902720834201846f088201a403580e11bb202a4310808305de1a8c130420d8a62160c2a3857c8273091c09c844122c63a6209cc06900d60384009820c824b076c12c87d70fd2) (q (ReplayFast.packedGroup 6 0x14ec2039093088a041c5228adf18f62be2083ceed020e07463ea87bb0e5e2bc2083c95712b22474707885f11ba32346e890172506412ca1e810724d2385c77b872f047107361798387054e22cc1058e5d06ce11c40f0801703a206440348d23079e1bfc04384ca82bf31f4389814d03ea4f0c3f48830829b31f49e18387029a304439380df092200943d5867d0ac105360a68c7d27861fec179838706aa0734140829702be01b439580df04fa301a0afd3c3053213a427393a902be012c0f487a909610a5e9e18c7d0e021fec3f487fd052e1cac27491332752155c0af879f0a6a07a43d48f1d16322c349468ae112be2afa14bcb350e32037c476428185e60e1c16281d31d16301c06f8b34839b4f0c3fd87ff052e0a6417983870f561e9c2d18319092201340e688b30e320a04162826486ab4f0c0a68c7d0ff61fa43ff87fd05e60e1c72e836703220d5418d849121ee138c27485330b8644cc76383ce86ab0bcc1b3819122721ea43d58471079e485404381af05461e7c29a85310a661aa48a290f71ce21582151c5570ab613a43b0414d98fa1c049e187fb0fd21ffc3fe829905e60e1c03580670e360a743948965092239741b381e1000e012c3d487ab029e02c429993a9079e1e948b18087029a284c24c8b950892177c2ba8b1d14d20ec45894299870e1f241798387066a0c6c06c913103ea033c0f08319039a0a643ff87e90546020c12f828085470bcc0aa875f079e309213bc08100fe01f400641e185e60e1c0f0425f966a31f20a9c5192359001e3ff87e91562001c0a941e985e60e1c18c831b13ae22cc06f81e1a32a39720afc2f3070e0ccc8cf92d30636124406b80df0e3241d40aa808303220a0472e40078ffe1fa4558815f18fa0bcc0f080071eb9078663e87ff1ffa037c7ae41b78b1a119c35f8d9b02e33b9c24c415f83ea054e3dd8aa28273173486140e99e3a103435540e7947e1efc51a40998fea0fdc517800d0782227204bc6791eea3d2a01ec01105f200f4074405b8c0a065201ec01f04ee0f0c1c5815506d100de38986511fad00b635b864f0d5500460068f0c801f1734660400d805a478c0739063001e003400891e50f7a20ec467402d81ce418c3f980970b3e16b42d490cb005a003c008800d129a031427d8ff717c623fc21190851af62042016c0e720c6025c2d484fb0b5a432c0078011001a167c4a6802d23ae1fcc01e805b1f6200dc7d5891b04be026201bc02d23ae03d4007800d002204e400c803700c208c404c88ff08a6108c66f900d11f223f461f8b430cce1dac634409781ce418c3f98011001e003404b88e702a63ec419987b282a70044007800d006e2da417f815321960cf44b9924882a700b48eb87af0dae1b0427d809901ea114c2b688fd12022d0c4538c691aee0c9a04bc00f001a004409c801902a6026401691d702be025c17080e720c61fcc46488b9043605c407a80f901f6432c6418fb1036e0c941cc83a30fc21f8c39685df03d227cc0f084d483d3378c34941b7805a475c10d87f31146305c5a1823f03da313c7b48e2909f505c60a980990436057c04b800f001a004409c8019005a475c17080e720c61fcc0b888710ad6177c19488a31142374445f87e30fbe0e6439683e30ef6067481b417184362294194415f81ce214483140e782be039c0a9809881cf00b48eb815f003e3c142f080e709f6189409c800f0022003401e803702e212642d785a3036e432c4a680970b9a1fd45fc8b451f6106de0af801f1e0a003c008800d01ce13ec2d1894d0b9a16bc865802d0aa2475a0b8c011001e003407384fb0d9623fc36b8fab0d12057c01686250bd204e43f48e1b0fc61d8c1cc800f001a004409c80190f8a1f2476d8ec30e020dac7d890cd012d057e006800f002204e407384fb02e2057c04c41718d7e14720afc02d23c618942f486890022003c00687bb0f7a23347fb88cf0afe002a073c02d23ae003c006801102720064073809902be10248f1415f801e003400881390032039c04c8519005a18942f491d7003e3c1446188fd1ba21fa470d87c50e5a5082073c15301ce478a0a9c01102bd039e0078011001a039c4a6809b0f761e3c62188cc81cf003c00680110272006401e82a311fe146401691d70a8a46b4466801f004e06da016c00f001a004401e805b10ce039c2cb859b0b26054c0b8802d05461b0426688f31fee0bcc64b81b7a01e233a016c0e702e21e9c2c99063001e003400881390032165c27d85190b36432c433894d00163c142e6802d11ce1b3447f8423197a152438087050e0623d42598be90f8e025c1b5838d197e3ec2016c0e70b26418c0078011001a219c4a6800b1e0a173404c859b2196165c27d81390032232445c802d00821d2410d8097199e3ec40628f111982443447588f103c22e6c59c8c17193a0c941218fff0d1d05c60a980e70b26418c2cd90cb0b2e13ec0078011001a219c4a68139003206dc04c800b1e0a17340b88fab0e920b5404b4171801e00440068153027200dc16a81e882a7039c2c99063001e003400881390032165c27d85190b36432c433894d0f5a1eac0a98097035606dc00581711e0a239c2e68d130c6e3ec4127c90f1c1e3c420dbc00d001e004409c803d00b614743568751265105c60a9809701ce164c831859b2196165c27d800f0022) (ReplayFast.packedGroup 6 0x99c15f82ee812f0b847098701012d098613084b9808e3bb20bccb1d160200a45628b1302f22b5c22ac00b097209be2e68af482f32b9c0148ac51626114c58e8b010a320cf451689ed134e169c3da838f161605e49d48af51dda1e4446181a3035224ac47c88fd0e661cc461f8c9d165621346d1883482f32c4c229841708fe236c46c8c3f18a64e0444d8af48227360c2708253203100a636b811315ae168c3da80291506044c56b86d70b461ebc3ff8ab10ff62c740658ae709de2c0419e8a4d01ea11540bc93a91ffa10dc21680b91f7a18541cc866082f32c040d58ae701ea27b44d38af51dda369469788f9120232342e88c49114e209c4879059224e446c0bc41138dae00a454184ef16021514089833d06720a545268ab10b2e0314573861501ea0ebc39c81f51dd9044e2a286d7005213bc580826f0016009c4e3811284df151472a86d700522a0c2778b0115ea3bb42e6869d15621ffc3db826e80531b5c1998007153600a430987b90b461eb2014c02913262b5a014c7fd16021ffc1998e5515ce15143ca8eed0052271c023479586661ffc0038a9b0f2a15143d6c00b1dfd1a762a283d30f5a002c57a8e5515ce1b5c54184ef160217343f887b70ff611e4075856b11f2240464688a7121e2c64193863107ae1a7223cc5af00921b5c9248e69002a2d34042847909311fc657a8b010b9a151493a47ad8a8a184c4e387fd16021e5493a85cd15ea009c0894795938e3954003826083831eac14a40e78d821b4c36687a71db62c142cf800b0b5a1e9c003879524de269462387c90e02348c81c80e70382139c85485df1a4a2b423cacab7000e1efc543478f85f636723b8ce5500991d863978519084645943828703096615223a3c70309651c8e28e8a748da32bc4356c7bb16390f3e1b3836103220f3a350c7bb15611a7651689ed17a2152c624834906062c2c0ef86cd1ac51a667908b188d233c84577454f8c3a153c1b8461d94861874553454f8a9e29fc09c8a748a9f108c348854f154604e45564691a18629222a7c0c50356207c2a746798f6e437c348833d0d3228144e2897f157a2b0455b8a9d156a1eec56290eb115a2aec33c889f121a449c5fe86310a2e144484688bd124e24e4339849507ae3fbc3828d748d33361434c84230a9223ac5e88c53121a1a746618aed21c62c3a34ecd5315c51a6656e8b071a822c0a348caf915b62ae45b18af71e422bea347c6730cf32f44314854b0e0236dc1a44673913e23e49588b2e8c5330fc5e888048af72dac64d457598c615042a3c3c5078600422a0cc630fc6465c30c80108a7f29fc5198a7714da37a4537452796022ac46f48b1c8a3b1eec54144fb8b3e47342ad8f9f09a7035403e44cd96262ac4534930b1535123613e93a2888b0f041df8010881b14dc29a807d0f3e10ec48443cb8b0615ec2be42078d0219fc103843d00d90eee3218edb0f8a139c3954309861200421d8c2c308b9097e32b875104be325a1aecb0b15ee179457543558776004218cc6a727ca18a2153c5410a7e01f214ec657002223dc76b40818d8201fe3ff8bf880fb01f4040807f002105fe36985a7009a05fc13242978e021f2a137cae704de2cfc34c42898f7a1efc573801f15b10a0629991331c761e9480c8163a582485c2e4400383ce000c4c2830302c60a2213bc7bd0f7e2ac400f8aa284bf19cc37f42398c32185c00841e9806200cc19441e18d9e31ba0e6d0b10fe60fdc0cac0110c1228aa0afd187236218140ca8cb3029b4e0c323414b982e32746988e950909034e4f889f514521edc50240ab815626543fe87c906d60b9c65f889917c2224459c80c505fe18947be8a87153a034c67f8cad0979038e2c984bc81a72ce408585451efa33fc65687b3067e1b0400580ad8f7e2ada055c7fd0b52265452a810b05fe0cfc3d940a78f7629d2052d24f0fc214243f14007870e0bcc9e187fd0ffe1fa43fd80e3002600540698689029a029c003853701ae02b418d8c0722721ea43d5806b0aba1d1c220814b1426021c1e74007829a029c9e1800701a61a240af80e30fd21ffc3fe829905e60e1c0e69319015602943af87a503c20f3c042871123fe16042cb8d3a829b038c009838703d23a740a641e981c6051434e414d85e60e1c1b381e923f1034e0af80e327861fa4179814d0a7a1e94069864f16261eec57640d3829a0bcc071801305320e1c05681cd2632034c1b381e904be47e20f4c29d18f90736071801305e60e1c60381b380d6134a056c0a701c614f40af93c30fd21ffc3fe82f3070e35cc2c680cb079622cc1e78367010e02b46cc414d82be4f0c3f481e927861ff43f4815f1dda038c14c82f3070e001c0a68b0115ea29340d9848d15ad06ce29b80d706361eac2ad415f81c6005400993c30fd21ffc013853316ea303c9ba81b31e8d029e071801305e60e1c60e80a706ba301a0a6c1cd0f762ba2083cd2f148d038e9e187fb0fd21ff414c82f3070e31f40a6815f000e041c18d80e32632348c1b386eb04fa09dc0fa87a50a7607860f081e9a30a2b620f0ceed0c96073456b8af5091a29320e6cc7b0a8d041e9e1815f000e05340fa8c7d0e021fec3f487ff0ffa0a64179838705fe0ccc89c87a90f56073418f930f01724c64034815900ce348c1b3875f184a201c373827d045e0e643d286a904ee))) (q (ReplayFast.packedGroup 6 0x3b7412b833e8867125c13c84ae88231d5c3ac801086e31fa41b843f988de04142c243718b2215d420843138fea15041fc87f50a6214e424b87a30f3e0dc421985710c32185c705801106720fdc1df87e11dba077c1898ad1148e003c53e4313947e2bb45648ab714ea0c4c52d44338fea1f8c1e083bf002228bc20984118a7222721fcc7f50a7a125c858905f0b2618143fc8d030fe10dc63fa837107f208e21b8c7f50fc611145178afa84df017429c8830815f09bc56b405f86e22aca02ec1c10ff6194438982c70d6602bc005805f1e421fa43ff87a70ffa0f3418784970a7614f401b9287001226bc2b986f909961d9c0348083059e055490193fa806f125c3898037119601746208e9c879b1c4c328866f006e413437b430f8afa160c0cb861b0c42140437b405f815e0b1c3fd80071db61fa43d487a70822017c24b88810afa160c17b90fc815f0b1c38987fb0a623c8444087e922661acc32884350f3202bc76781d9020a1bf437c808307990b1e38981c11ac60b1c202858d0a621ed4440830f039e1c5c3418ffd0d39101632887130cfe358c8569287000e3f52163c6510809070636682590382194c25b82c7080b1c4c6b1867f086610143a244b78a76005c00a859708be15f42c181970c3d0b1e0658ad101961b3407182590f7205a4005804d0462081212ac65523f5070636682590f7205a425b81c1058e032c00580e304aa42b4102425582d212dc16380cb0ff6002c3dc86cd04b2038c72a85970a7e19443898d630cfe0954a0884391c1a05c229fc0cb0016081225bc6cd04b208c41998770858f1b3412c80cb0f72038c16381df100d070606581690f721b3412c80e30382194456880cb0016001c1024247896e1fa401442058ff62aac3518afb148e2bbc53e85cd1e2242fc5e885e5121a2c6431b87e9096e3c9a0e0c0cb02d2002c366878f00fa07e46b18b93096e39543f4881d038105a6065864f02d21e3c102807d23fa08a45d3420582d213ac00380cb0d9a193c12c87fb002e14ec2368eb707961aac2e08247040913ae3f48574848f193c3a18713086632dc3e084ea840b23343b2808512a105a632787b90d9a096407180cb0ac61fec10286ab1e3617045c68211092e0f2c02690ad057e2aac466857d0b0e377403e8b9323fe02bc12391c51be2184c1d7816917a231243bc88d5119d081636684670196038c8568afb01961b34071825908ce193c2368b9303be08144378dd5058e42b429f9405113228cc6698a349133356453e453f9556119c44c88632506312445e891317c21fec163853f152e27f44de8a87146a23440d5801f051a2a6a29fc8991226119c3fd82c711ae2e443f486190fc60e6400f88df0a7e173453a48df989222f47e48a468837178c20d48d7875e1ef4a1942c7953e29c4544836d236a0b1a437c4670196193c366846d172647f403e86a5048e184c43787e90f1e49ba46ac7bd11a32a345448a351e2229aa467cc9f28662a6a0b4c89f1c122bd40b48b00919b463c91f48c985ee479c41048c5a16a37cc0cc80a50bd122e63fd859f1dfa1eca459c7bb14b522b63df8aec911b1eec5758ab714b629d451f896715911fee44687fb225626443fd912b111a1c3400f889c8c3b1f840cc87de86bb0d7430e8acc913b32c454a488d8ff61f121e5c5970d7e119c7f38509079521ce0348d5e8a834444631854107820042410c8210d4d1ca60d587288f230bd43c8415f8fd2164c0af486f9d1e1d0a435c7fd284d219e19d82d489331fa47c142bf8c9e0afa04bc87f11ba374404b417182e212642be8585010a452a42ec5970d9635742338fbb09fa12623a4ca8f150a28d45288749150d2146a0888771f690cde3278205066e30443e19366908f0cbc8d548238caa082240fc2f505ee01f2403cd6315a1201617084d48c171824305414da362164c302805b0aea0532401c5090bd11fc65c585848f731ffc75847ad90162fe23cacd3d1b491e4617982f7203a101403e47458ca20ecca0847438d660ecc85647398d820962394d0111bd1182e30580108de70bec03e465b802e196c78e46758cea157a1afc6630f361bcc32882ff0cfe10f434e8ffd06be3a72379c6f30ca23d0c33f8681087a10d410181f901ab01b403e80d50ab51bce54d85331dfd1a76328867f0d0250444d785039f6a140c37c45cb85fe2c2c34e86610a66172c3cd827d0ca219fc2b98fb511951a7658586510d3a061c44082fb00fa10d43cd867e8d3b172c0fc8d628cc319440c388811e560bec21a807c8c2b03bc3558f1d1006211a308c7430e8a0042306c2f306cd15ce3cf86f90a061bf2271c7531d5112be3cf853b0a72127e37c86ff09c6132a24bc53d0a7601f2177c5a7066a037409742bd86762f7a130d0b31561028e2e68af50a8a2a0c13085390ed21b041998bcf00522b140268519057a17149459319089211b4816831d03be028c5628545161600ec379847e857b18343088573057a4474008426195ce001c312826082432a0c2a287690c4a0bbc56280290d7e16f42cb84670096048425786a685df2a0c2a28769156211ec28c82ef08021b043598a690076127c6e88e1316321c0424b42ef8a3211ec2a28ab1009a29346f4890f121a244443f88dd1ba20bbc01d89ce85df2a0c55887690d66193c04b8a69057f0cdc19982050e52) (q (ReplayFast.packedGroup 6 0x20c43f4803d016e06e48cb860b0ff62c541228aab000e29f41ac87e10e5a3d841028a6301ee016c582893b03da225484f4205867a184a0dcc89d10621fa401e80b709d61fec58a8245000e0e641e283c30fba0044305850506b23c6c5778a7d15562b8458281b91ec22afc79391ad15a225cc53182e103da46dc1b587c70e02093c70941b995c2291c3ca93f8816f1f8c63080b7078a004209ecdab0c69041e3f4896e807b20c444e87e9230e20c458687fb113a1fa409e8ad1048a2aac0038a7d162a2c140af8a63020e11f41198d23007a291c1cc83c5078606e400891ed0b6a13f42c9863f15c1041e4188b0d113a1fa409e8ad1048a2aac5778007020e2b8486f8204827b22740038a7d106209145558aef0ff62c543f4813d06b2461c582815f14c625cc3eb894b148e2b8455f86ef0bc2243c2ca415f85c2086c107413d913a001c53e88310fd21f2445c881708fa0dac4b98b050e02390a09bc59315b100f6380889d000e29f43fd88310fd22c3451089e1026e1f8c3f085090e5a4f8c008803d059201f48c387c9160a348c1b5918b02aa2e0427483690f4617fc224868d1c5e249c61f8c490cd20c1409e8fa2826f20c444e824515de2aac44e88310fd204dc1228b0d15a2057c8c38d39160a1e3c570822d0e5a041c23e870118122afc36b84ee846732ec4254107913a001c53e87fb10621fa41ac85cd0bc219e4083422d913a001c53e899b1442278441887e90c3a386c3f085df07320f0c305801106b213b42e690eb0d1d057e44e800714fa1fec58a88310fd2298c10d82e102be2c14107c1ed170a08fc396887b0fc22ce41cc8b5682bf227407b8830826f14dc8c38d7081df1fec58a40a7927637444508815026d016e55f90b314c500de29885390fd213cc29c810f00b60fa43f4879f092e14ec29e85310ed203bc0af80a7041e1eec5348b1324f22c64170803704fa4a1c39080090e5a077c26a420f95ea2bb452d81db0e5e2d220afc6a1154504e61658232826f23c4488854b0c6e02e489140ef838604dc3598b93080a22ac6ea80ef0d561cb43b28449055604e458e8a83015e29a456b8af5158a269c4f68a2d15620b8428c8c9911e2225c46089111fa22d947138cd90836354a09cc6b3080a207209bc1371cc2029e09b80a7153a2a8c5568139154d029e09b8625014e17343248af1156e29d452d81db084607b417091b706d61bc43e6893b1e71029e36a88b3014e42e43dd8ab6826f2a0c0578a6915ae00ec85b8b0a821f016c2cd810f026e1e5c86e87fd15f904de087805f0d12016c2cd87fb15fa1ff4082c1051629043e02d859b0a72043c86e87fd0c95043e3b4805f0d12016c2cd85390c961ff44258105230e2272082c7af1e421b7202fc05b0b36017c86e87390ffa2be202fc53900be04143fd8137021e1b420a6c7bb15e1048e1738b14821f04dc3fe810f14d21ef452882e714c5043e08781370ffa038c2988123153e2a7486c8f3c826f1ff407187fb029a057c36e4123821e038c3fe8123230e1acc6d9412385c2048c58581ed184e46dc1d782e71631048e1d387bd184e0b848db81ed17ee0b9c582410f8ffa14e453a8a7b029a1472082c5390c95025e1d391b680bf0fa402dc105041e016c298822d15ae125c29d85390ff61c8c57a8a4d1e222f444868ac5163a1464057805f0c5e18dc2f185e704ae025c12a8b12812f069c56b8f1111e232746e888f5158a2c7428c8a2d13da269c0e18fe90ee60a3c0918a69012e2c2c01d82971e922df43a0848915361134407810f026e20e2091c2d702463d2a12bc05b045a293429c8531015e2b5c3fd872315ea3c445e8890d158a2c7428c8637034e18bc2f385e3145a27b44d38257162643ec399883f04de0174585426f8e8232f212bc05b045a095658c822d00be016c29887ff00ba3034457424fa0de19a2116c53900be1eec113c7ff1319025e366825480bf1fec082805b0a6214e43cf805f14da29fc5198a7514ee29c45378a830a32173412b8de90382243c4888097149d017e3fd810500b614c429c822700be093c116835d1cc2095c2118af1131627445088aa3147e06ac062854d11ea2f44413890d0519093e56b8af5149a02bc127852684af17342f2854e8273179409c422d80b609ba113c105041f016c24741b196022b5c57a800f149904163fd81050b26202c3d98339180a14f465986dd041e06c430183f8836306c424b87a30f3e004411681dd265615dc32383ef2181083e10784931a9d06c60d886070c8d041607181050c06181c0088593092e1e8c3cf85410d9a1b4c11387fd0f66095c0ee931f04f202ca082c5710b2614f429d87fd0626161499d81048ae3038c02d85310a721acc360888d115d15062c9833f17b90fe604283f886e30dc429fc4fd0c8512de1b884af8316191a1b8c64710e606e2189c47309f2190a02dc53b06260dc425787e9096e164c02d860522ae2ee4927930c896f0c4c29c8497095e1fa425b925f145e14fc10287fb06260dc43f484b7067e1ec48c386dc8a7f14c456844b78a620c4c29c84af0fd20e6492787c50e0214fc72284b704ee1efc51f8ae91f0e29d229fc7fb06260dc425787e900ba445c50d85710fbd12de5468a8f15222a1c2e68cbc895f12bc30b8b4e895f2d3c18984970f461e7c2b8861900221fa43f087af0f66) (ReplayFast.packedGroup 6 0xaae29c83fe853314ec1cf42979b2e03ba139c5332775097e41d800e84bb1d446a341559db2003a06bc53502a901f606b807c828b051403e40d181a201f2067c0cf00f905460a8807c815302a403e41558a6e01f204ec09d00f9005600a81548027004c0aa41098026042212bc5cd11c903fe2e580fe8033006452442019dd215f20ecc7f507ee1f7c3f18757078200320caccc3156d062633d856b198603d451c41138fe604141e283c3032904163f987e30fc21d64305402787f6009c1fa4095922a025207fc35f150503de44080ef85f21bca04ac0110ea6025201ec6571366097a013c2c105d9006600c803d158203bc2d6859b004e002c5788b0f0f762c743f48ad315fa2b8c57885cd0bc22d8c5838f21001d03be013801900162bc43568027007a1fa486e81048033169c077801915e214cc95a80f701122cd400740f78b4e00645788533256a007c077803d004e3ff40078b3501a227ac089403989c2094a00cc0190b4e1eec15c8b1c8033169c3dd8b1d00321fa486e40198f762c742db80ef0b4e00f45608027161e299436e843d086a19dc338801915fa2c5407b88a510e2230c571853101fe329459d803903b20cb437c40f7961e086c560832901d61e6457185e11b2100663f980ef086a10f42d387b30b6e03bc01e80f7024e06d42ad806d0a6e006458a82730ae63ed496140f78c8e1934304852a81df03bc3ff8ec3162903be0c485a7007a009c07b889f189203ba07bca65161e086c254832522b61fa48c3884881df169c07b8a7f01de158405c80db060a0dac82d41898b4e43742d393a9052d03de2d3803d01ba05340c482010aba1e8c29a80f70031080601e814d0312169c10087a3228d080606e85a71bc203dc100807d080e10c495a806c8313169c29b9146829b037419a85a7009e13646c082ef03120534642810918360bdc21e909726b60c720a6c2ef066a169c6c081890e9e47d408440ff81fe1e643a7403d807a0534578801f004e002c1568b1d0f7a003c54b8b350f95053601e833b0b5e382c356403d807a2b8c0a68a7f1ad20a6412e414d84ae1fa483e82570fd22c74013814d0b5e002c9d48279086e462a12bc03d15c618b417f80271f062fd417380ee8247389c44982da807b009c12b8a7f007a002c57882ab0f6e1eec58e849902450aae013825714fe00f4005829795e21fa435642578532095c12eca970fd248e212bc5af190500f62b1803d05fe009c12b87b70247048c5fa42578b5e1fa458e87bb15e24ea413c8437279d00f62d78027161e1b2c1c78ffb093212f4532915b163a483410d8d5103a1009e013803d0a8a095c12e8b06807b29fc19a85bd007a169c1278185009e306a141d0ad001d095e17f8257163a093c14186b30f762bc400785330cc10a0e12b907c84bb095c569824f14ca169c58e825d06d6053413cc5a7001e09be7fe80db20b509760f68303112e2dc43dd8af11cb64ea2013c257163a4bac01386d084af007c12b8e7f1dc9095e01e87e9040a2c540e9c6570ea242d499c8df3118a18741e183090bd214045c7409b8b4e1eca01ec03d0fd2074a02fc6bf1efe08b407f91ca807b00f42cd8b1d00be1ce43da87b30ffa4bac2dd809b0f1e4a748f3857d0b06065c18480872656003c3c986208137026c34b80ff0b0500f601e81318cae003a01ec33d00be166c0988b1d25d600f40a641318f5204c20c6c2c7001d04c658e92eb0f4a4a74236908e81b3005c236883c80bf166c29c873915e2036419a805f1b8e1ab202fcb070262063402f41d38b222c520c6c7e91edd04c629c86d081b31ce424b853d0f461e7c2cd89c7030a2c1c06c81010af204c435781cb03a6017c315831d02e62d6458a405f958214c4569842314ca14e4578868900be29fc2e690b68263477c58a40d9938e14c42cd8739009e1ecc3da853915e214f4924812f0262036412b818d0b0a11bc34d825d27be1f9c356425d88662c520c6c5390f3e19040c690990d8e418431042578a7a1a7c315858507e2190484c419983320d6a12ac00b048a003c7508285002106ee369833912f2202417485a302fe021c0dd424f8b4e0de2122c5390b36040443c422d8796317a107c2f5119106f65588b0114d23c6456241b9946a2a3c0b1cc7b151502162978ed1010a346207bc333164901ee2368eb680b705cc1528317072d003e007801f24de1fec0fa8e7f007a1ff41ac8aab00f616342d385a300b62c5458c8ae1161a2afc793928d0bd624a415b407b801e007c9378e7f1556001c53e803d0ffa0d640fa85330ff6155c7fe8417241602e40a48151029e3ef40de807b01ee032c19e8ce502f22c545708b0d08122afc0848e6881ef29f45828bcd14c501ee21e8c112319016e007801f24de07d429980070506003c00f926f03ea14cc2dd803d0ffa1fec2c687a700b601f432c87a500f6100c93b825d1f820ec203dc07d0cb214cc00f91010632102c0b1405b8a66007c0a882fb16ea428c76386231bda01ea01ec1f512ba1f242d3918b062a256a007caef113a20c43f4803d016e06e48cb860b06b2177c27587fb048a001c53e8aab15c2016c52393f7001e1b043d78107027a2b442d18f26801f22740038a7d10620914555805b148e1fa401e80b70372465c30583590bbe1fec53180f7160a07b4207800f1e12168c568405b913a))))) (q (q (q (ReplayFast.packedGroup 6 0x26c54880bd021616f465d8a6b17ee2944170809706d60dd43e688350e0220b4022c669008a03c66bf8922817b007c54d8005001e195c053862502aa06e454240a78d7e14e4116409b800a1afc0aa8a85001e195c3fd801f15362a5c74e81fb28860dac04d8169197606e204dca6b03be2a1400f8a9b14a20b8404b40218082193c60b814b1e46321a002c00506be2a240058a8d0042173454787fd06dd0086053835f00162a3404d832d151e00844878c8d017a165c54585e1250102f61af800b1de22a6c00280a70d960ae2010c35f00162a3405e832d151e2a147788a9b000a029c3658021057102f600280a720760f4c04d8a3507621da400280a70d960d7c0058a9313fa26f454780bd065e0ce44688a51009623ac10d8b9b16720ca41788b5701e2165c0b883b708921a4a05ec35f000a029c365800b151a0c3405e409b814e0ec43b48005013608c4a068a6a8463029c00286cb06be002c17f8a950e261a72053c3b102aa2a14118832d151e2a1c1af8a8900162a342e68a93000a1da428c83e715160f2c46885490136166c20b8a51009e2a5410d82e10e26194405389db0ef50f2e1af8a8900162a34543832d151e3bc454d876902aa2a142e688f117a237444868de91aa628d42ef809b1c361cb426d4231865a2a3c543835f1512002c5468a9307962a6c3fd8a9704620f9c54587e91ad10f562a580b907a90f9e2e68dc487ab0cd47fc812f033a03ac884863684631fec54b8155065a2a3c1af8a8900162a342e6800515260134118874887970d7c0058eee87631fec54b439f8d8a2e821bcc43b035e14b4637868700d6208a1afca9306be29443fd8a9706f22a6c939835886f31fa4002836f9e422a521afc35f01962a2a1afc35f067a28d419c8a85000a1fec54b82bd18f606ac54d801f151a178409e8519150e1fa449f435f8ff600143668c0115160af41af87e915360554542809b1ead0d7e6c2800486b3055454243178ca601f20e3cd8d118500163fd81c70fd2001214dcde9150d001614d8005019600140e3829b12962a1c04d8a3515262a2c92d84530ada23f44808b43114e1af439690c70fc10bc610d925b06510a6e14d82bd865a2a3a14dc7fb14a2071c00f8a8d000a2a4c54b829b150e1b743f487af1e6e169c545878114690a6e15e80050b460bc451a8317190629ac5fb829b10fa1f246249190862f1fa40e342f1838e1fa415e80050b461ecc54a810b1db60cfa15ec215038d0a8620b876e84cf2a1410ad3ed1529071e3fd8a9b15262a5c39780bd151a001468787fd151e05545428a9305e2099c0a9c0cb0fd502f63dd8a9a800b002c0028358804316bc2cb8a35151606ac6494005952a2a440a9802114d6001404c81d91516177c05e8a350b5e0af205ec1c7151100165358a8900162a341968a8f0b9a1fec54b87e912ee27f44de8a850f8a00143808b35146a23440ac80c5035642fc70788110bce0c5c150842521190086544800b151a2a4c5488153065a2a3c2e687fb152e1fa44bb89fd137a3b6451891b9150a294451a81ab05c20a8448e8e0f10fe3bdc2a58549018602f420e802112aa435c3828215214d0a8645f890f07c60f54318415380162a345448a9115262a1c3fd8a970fd2054c51a82a10b9a1f145478a95225202ac53542a1946a2a242118cbd0a921c045e88a95121a11f454782a11bd22a2c04c8a8482a71fec54b8a8700162a345448a9115260d7454782a102a62a2a1aec7f310950a862e6877e82a72a243fd8a91150e108c04d86dd08023b34535409b865a2a3c1338a8d067a2a5c15087e91976437c04d8d85150e2a2c544815315210a8654d8ef104cf002c1ab87250113169c9e5833d001e09e49d48ffd25ea2cd402d839701120a846b18267009240621abc9970015001654b8625152600141ab83599de22a6a1abc7e909322a443db815f14a10cb6196808b81162272196c32d08fa2a62196c99515322a1459a871315221c3454b87010ffa1f2476d836b02e629ac196810515360ebc77890cd0a522944544800b0156081451a432d950a0e641e48a910f920dac54b8edb14d643345288a99267208cc51a88b901562a2218cc83f120a177218bc5ef0bc60c4e1e38a9a83df108c38282df139e24e46824085951a2a545438a91084615140428a6b1532002c18b8ef514a21b0414282ab062607bc54743138ffa02d465486011e9d07be5488a6b150e0c5c7b881ef12ee27f42eb8312862f2a444bb89fd0e021c0c382847d151e0c4e7a0882d06250c5628a8488810b2a3454a85450ed23b6c18a870103ae110c04287fd15310c561b78a8686272a1c54884231ac205545438a951522108c3e6866b06d629ac2a2800b0cae2a145438519003e2a6c548842312ee27f44de8bf703da1b0414282ab0f4a0f9c1d786f91eb61cb40218bf3075102169c992d700d2130404242fb903e0c7a0f5c70503d63dc2166c5971852012c7b78d5d0d7e119c2568171059a18f42988cf285ef3b7c0ff80d684db09b40e441a18be2068217ac60b0fc50bbe38287030eda3364878884085db0b8466c90f102ee20fc3a08e1285b7065c8ef42d78a5613e43018bd480f301e42a5421fa70e087a0bcc7fb02f106262b18188853b005c14e421d803e0872164c0d709f5080629d8200807b1d4401e42c1803e0d5a156c5330fb1) (q (ReplayFast.packedGroup 6 0x356c42e83390095017e5428039146a009c544808500be2a2c0768a8f097a1ff42d48a95215a2a440558edb14d5017e02f80390ff60014071809b0b2e119c0b8804b049a04c45d3409b807200140718a8f00be026c081c7e90b222a5204dca850ff62a5c51a8085150e37a448b8827121e383c0138a89075e407c54a8a5100ba0ccc5488f6b14d5017e01c8a35150a1fec54b80850f6a1ec43fe87e9151e2a6c1d781ab0372165c543804d1bd2243c48b88a1104e407c1f18a5105a63d9c13240398ff62a5c0138a89010a001401c8a6b0802308419a85bd15161ed454385ad151e14643f48a9b1352495448790ad1c1e2d84548403990ce00e4002859b0f5e1fa454d809b00be14e4778409b800a166c3d787e915361ce408682ff0ff62a5c0138a89010a2a1c9218657058e2a4421187bb151a0914750845d08922f4c1544039821a2a3c3fd8a97004e2a240428a8b013616bc54381030a322a448d68423151a152400f8bd100722a6a04dc027151200140868a8b150a2a3c17f87b50f5e0cf43f48a9b0bd643ac00786570286026c6b18fd30e5a1d54470837d1d25026e0138a89010a1fa454d8a8f0f762a3417f8a9117ee388c212809a82871ed419e87af05fe1fec0818142821b16b425e4103804e0a0a01cc90d1351009e3fd800502061acc013810d151d009e54b803902a6012c528800502061acc3928a85146a009c0428625028e2a1c6f480211221054e0a980048207001408181538d821c945428039146a02140658a8b021a03b454741038072009c3928a8514a2012c5fb833f0ff6054c54b891702c22f7408141618e4a2a1401c8a35010a167c2d1829b151d054e4428039146a1c9454280050ff62a5c6438a870d7e168c0fd84bd0fd2058c54d41478d66168c21d84ad096211941bc4143950e2a5c5458a51010a001454282e10ffa1fa45478a9b0a3217ac92a862f0cae243c488887f1ba2051c26d8d0504221cb4380903f0d5d00e60aa8005049e00e454d87e9152a16440e94039950a169c002824f004e2a5432b81430d66358c389869d282219fc9e58038828700141278a510ff62a5c170802714d62fdc12a8096804f0014013824f0b7a0532013c32d004e0cbc542833322720ec4081ca35151e06ac5288085000a1da417080ed151606dc54380411bd2243c48b885f10fe209c08b83231a6103b663d85510625009e51a8085000a33bc4e58a97150e040c54781430f66184c2c68a511516496c0138a8501da15441e34027800a272c543861314a201043d9858d15162a3c6778153003e2a346d2890110ca045c08a819d01720e34013832082a72a6c7619254828700140818a8f146a050c528913b0b1a2a2c0b081530ffe2a120b0c085000a007c8818a8d0aa22a120a1c103146a1fa400289cb150e33bc54b87ff01db2a6c5478519000a1a244bb89bd150a0ebc63d901f028603b445f41038b3e2f72059c4e505ad021619683b1151e02cc54d81610206173c54680851512343c10a87c304f228d40078713000a195c0aa8a8502a631ec5288a8b02c60a0210ac0851512001454780b31536058408185cf151a14cc007865702aa2a1426e84d10f9a4e4c1b58a6b075e054c52882e1219a25a454882110d663f6c0b3c2c70c29054e54d8a8f000a093c0a94161810a2a2400281590ba205840b38165151a14cc0aa800f150a195c59a87a503ae207c1d78a6b1eb20f82059ca8f010a2a24002801f151a1fa43e287c923822a2c2f081fb150e02cc2d38a3504ce14640d5813c816700140428a89151e007c54687e903f62a1c3e287c923822a2c2f0876917661ebc54886c114a2085454288c522f23e3405941fb8b463c22081c359151e02145448103150e07ec51a816304de29420b1ca8f146a1da40028237009606dc0b141fb800a021454483d30fa2093c52883af05c207ec11885110e6a374c6394231800a0214544824f14a20b844fe89bd04620f7c12ac36b04f23bc2118c8bf114238243dd8217063107ee1e9800519b222fc4508e090f1a449c10880eb173e2a2a081ca8f010a2a24002851902860954081824f0b4e08c40fd800508f6136c54a86570a32294470987010e6e1cb44bb89fd137a052c5958a91106a1acc0c28dd50d020a1c19a820983960822118c005010a2a24081824f14a20b8448b88270461040e12a80851512050c5478a35020609be06581628207146423d897713fa26f452884db1c26010439b826f122e238c0fd84870296040c215426f80820b840d58865110a209c08c8c8719c245dc180837a84ab02145448143151e14644bb89fd137a24ec4a0894311ba244c41381fb211a08c451a81ab0c6a177c2f58a8b226646cc20b844908fd08c60428a890b4e0f4c3e883af0f762a541ef8a8d06d609ba0a1c47b151e1cd40a184db126e1cd42f78828845b1cd42f7847b12a6136a0a1ca8f0bde1464002824f019628d454581ab224a45c2042c00512ee27f44de8545057a17342eb85d9151a1fec00f800f02aa2a5c54d8a8501362a1c28c80bd1522021448c8921187e2474489893902862a2c0fd814b1f4e1cd40d584db04aa28d20fdc5f1116d052e28c908d03021df439b814a8287314c28c85eb224a159c15b863502861cdc0d1814b907e1d0205ec6b32159026e0aa8a85000a18943fd801f15362a5c4bb89fd08f6) (ReplayFast.packedGroup 6 0x3fe76c8b18815b02b43fd8b1c815b2c640568be3161503ce5418b0b0d6603fa056c769163208b45628a69009e18944d389ed0ffa20ec4ca87c91db60014558836b15060b840f68ef3112e22446248b71182e2ce445488bd0c76321c11f8a4d0b5a02b41d78ae719fa084c10b83dd01d603e40ce812d101e20640b9886d11120e5c079828702b609ac1a5425f882e198c562827b12f61cb43aa8e35162508b63fe8b19007216a4107822c84ab3bfc00242458d9613ba11dc83b163108c658c809d045b3bfc41d832c844b1cb4007845b0d4d08561b08471079e0b2c354420f92ba002a0ecc3331d5d04a6365843b180204a40be4087882e063a041c087010617a423541d39c36066451e41cd808206ac28c8863176204647a580b919f106e65738eed027906de2828e1a836b0db48db41ad8b3e0d3206cc6b301b1063e3598f128313149c56241638cae37c440f820f099211b422385fe82c305843af85c50b9214040084161829e2dda0afc7730efa0a2c15882e282a710ec36585a3096212b427c8378828f03bc2fc41438caa0c5a093c2f305ee31f4608872701be1d2c33a87a4823f1f7c3f083c30471044e7c281f5000904161598d3081671ff429880ad0b2602cc67985830c0e426c71d40b38b261ecc79b80ad0166100c8208e7100d2483c272906907de1f3a059c5930edd02b605685930ffa320a056c593015a1ff43d980b3020a097c087c7bd000904162c987fd21be02745858ac5150629a40f68ad7020a3dc44918be9184e1bea082c70108f902ce3fe85930b12049c32680b3226502b607187fd0d66164c312810f015a16042c192110c0632042398017020a19340da8c110d0a2d7415287ce820b14ac273806b16b902b62c987b3023e205c04e8593000a409477f409d801e02743f98143015a1ecc19d8113020a1c4c32880a524c6054a0a1c143028e07343f980ad013a1ecc5d9839f0fbe1f8c50d83eb0b69051e056809d028607343f993ef0d9a1b2c5d986050c1242c45868abf14c6291c48d8a5c8287027405693ef0d961fcc1cf8143022604143898651249e498c30584b68287027405693ef0d961fcc5d9839f028618140a3816327c60dc20a3c0ad0fe6455a0a1c7f3015a02749f786cd0d962ecc49e409d813a02b43f981430eba1d6c0a381538c1612bc0084143813a02b43f993ef02a61f8c16781430e9a1e241a8801082871fcc05687b327de050c04e835d0dba0ce429f84b682a7054c04e4143813a050c0a9c60b0eb2003a0a1c09d015a1fcc0a181d90f66258c78487e307da148450d4143813a05841678189015a1fcc00f89631e12050c0a9818f000a2fd43df827715da296c0af8a74831f044c00741618fe61f8a084c2cf2531027604e87f3016f3b6c007409d813a1fcc05687b327de02dc08483390dba063c0b04109813a1fcc05693ef016e06b408486d30466058c2ef8605000a09dc144801f0f7e308c51f41638fca493c25b4109813a02b49f780b70ff61b7204ec00f0fe602b43d98143147a18748f68011077e0cfc3ef860507324fbc0d680050312007c3e489a506d61c0459a8159036a05cc326849b094a15840968b2301d616fc084809d036e007c71f816314e906de52789f5136a0c9c647837e835b1f843ef83c30c15063e1df83c10022182c056852307da382a0c4c01f15d6058e00787bf02260cb20a9c0070fe602b41a680a508fa1fec43a860b0fbe12dc1dd80390e361d8a056c0ad016f4ce400740ad816e00142c980ad0511040e0ec800e815b02dc002801f115a02b40b083990b5216b43f98f2102a6209452340ad816e00142d485ad003e02b455d8b031486114c66f8901113a229c67f81cd154d02b62d685a9016e02b400f8103113a2e242ef8188815b02dc002801f115a007c2d685a90b3e02dc0028ee50fe6189408181890bbe02b461f8c710f7e1f7c5088ab715921cb405040ad816e001400f87f30b5a16a408181890bbe249c0568d1718d1040e48088a7016e00142d6801f113a1efc0e68a3f19fe2a8a05bc113016e164c2d485ad020624b44388ae102a62c32081c59302262b8405b816107861fcc30587df02261cb408185a902262afa0b0c105001d054e55f8db1148d051e3f9919705e902de3f980b70a4a182a0a1c5a90dae4fba098c00f162d040e6348b0c8137031403c40858b0600563cf8b27092d004e00a818f00250056980818f002901fe398876b12d606b202fc44504721f8a01cc7fd12f9009e3fe8eda800b001401c86bf150e1fec54b832d151e14643598a91004e2a2402f8a9b003e2a348d681031515017e3928a85000a00e435f8a87004e2a243fd8a970d662a44042832d151e07bc3608a5112ee27f44de822d00be0e9c45f893b21661cdc176405f800a00e435f802715122a1c3598a9108460214477403980be01fc0138a89007228d404d8a8b24b60214002868913fa26f453580c5199223ac47a8b3918a621945f4832920b213c408a89991ab20714421823b0449026e02f80390ff6001404d85971ede119c405817100960ce4672409b81362a4402f8039146a009c5448a8700fe29ac4b38a5101db0ce416a409b80be00e43fd8a97000a3014547809b150e146403f87b901b2001432780271726077c01c8a35150e29440208a8914d610fc6ac81cb112e1aac64e8fb68137))) (q (ReplayFast.packedGroup 6 0x2c0d8417f8ac62c4c5268047067211ec22985b10682224446c830706060dac106880905d206ec0bf83f2841b02e45808b1d0a3211fc2438417022244040dc417f859e05fa0f5d3010b0d006e328801a83bb27a44d18b2c83330b0c0cc41bd8bd628320c9c01f13a105be28885e30c5d04fe2f3825682470a940b9806c815314cc3d281cf01523ff2056c2a702a217249e88160809f1b2c02780ad001e044e3288d630e2626bc33f85030df902b6089804f808e001c0874047809e011c3658b190ca202b43408123000e4dc412a412394d21fec58e804f008e1b2c58c8f210ffe2ac41708651015a1a040ef867f08722a0c1d9816e815b3d0c023c7fb02aa2ac402780ad0b462c2c09f8b1314d2011c5418b1d16320b840918923125e35ac3808193000a3554116872d0f3e355c06b4193808e3e12091ca691616011c541813f162605545588b1d03da221486a40ad827e002c0568b01015e2b5c58980470ff62c7477f92791cfe2ac453482e116162a0c0f68a2d134e27b435d821b170a109411f812310fa220c61f891300fe35aa09fc7fb027d05de07787a4827f013c35f80471632195c09f87a51f0a00140c380ef08c2208209fc13f01ae1e8c0278b190cae29a4056804702aa2c740f586bf1f0a001413e82150f86462c24988cb0df210dc0ee84df0d4a129a09fcb190cae2c740238a8314d20554558804f0d7e2c2c0f680ad027e119c2cb8c5f014e1aac4108753036208444fb90d7020221f42c28c490332064c7799203000904fe56b8155015a2c740238a8314d22ac458581ed009e11ec5808a2d134e27b457381bd021649e40fa8af51dda02bc875813f1c1e21fc44a8b650a92435c7138213214d04fe55890eb14d20b840f689a713da22fc4878cd90c622ff428b8511027e0dd41eb8177042e081e61d90d6827f29a455882e1145a269c4f68f8108ea0d241d1887d107e04fa0decb1d15622a0c0de8b0083d72ac45418b011ede07ec7b081bd949a06f40fa800506da1b2445f8f28837b2c0477680af24e902f623080ee808f013c05e81bd108e011a0dec5bd0ff60b32023c0bd015a013c2de80791602011c57341218742207a05ec0ff1562013c0568b0114d202f45268007099a0ebc45088bf0ff6407c58e40bd817a001c12a40bd84e6002a03ccae71dda001c1064063801602ba027c155156201e45418063149a02b45808ac5009e2b9c53487fb163a02f458584b922f102f63fd8b19015a2c7403c8a83000e2ac40318a4d009e2b145808a690ca21c4c04f855905ee081c0e686b3114a133204fc7fb16322c7456280bd024101e65348ac500c6293402080ad16020bfc04f8ad7115e031461c8ab1035601e405781f5001602f4007409f963229a40318a4d158a01040568b01013e1fec76c8713163a2ac40de81ab11c6219444288270232321c1808f28837b018c52680ad16022b140278ae714d206f458e851905ba07ac7a541bd94d22b140318a4d0082013c57381bd05a209fa0f5c0871625027e5628a6900c629340568b0b03da027a0dec44908a622c4589409f96021fec76c8b1d1562321c8bc88831fe60732031c7fb015a027c0a68a8314d2169c0278b01158a2b9c58e8b190a3203fc55882e100c62c4c10d8453037a2c2c328871303d61a1400d84171dda287a0f5ca6915620b840ef89af047e1be443f872d127609820dec21b045a3fcc6c8406381fe2c6458e80ad013e05345418a690b4e2b14580865701e6198c0f68f85000a06d407787a501ae09f4031897b1e2a4502031c72d08e209841b58063127506d629a855b0aae036c064cb3519b5027e56b804f021602b45808ac515ce29a451689a702aa2ac43fd8b1d16321464090805d161600ec8d68af503ea00141d7927905fe05ec2eb85d9036a30fc5e881eb095620dc42980c9013e33f445188a11ba222fc0de8cfb216506d65628a6915622c0451689a713da227c45e88db1272060c5be81bd2166085c22782ee82f7152447588f117a22ce464e890d19fa2df42b28d528243048456b41339626002c374412188aa2c4a02ec6b30809013e027805d02422b5c6428a830a62166c0568a690ff60fa458e8b1915620b840998b13036a0b9c1168b0b0f360b1c427817a845b086c0f68f331f1506d6558800506da4c72099ca6907d22ac43fd8b1d05c22c646428a830b3602b407981ed026605be00283af036904ce32b83e90a62166c173929d030e11b48d98bd71042065c3d4816f061204cc4ba812d81b62cd2090c545015a2c0458c8121025a02ba090c05d07d229a4056854516022b143fd8b1d0a322c642cd804f02423c8416386b31626002c10d817b000e0f546dc84cc82f70b1c35986510e261fec1e68037061d04862a2803b02421522096c1f50016058c93c41218ff62c740568b0100ba0fa45588ac5161607bc2a2803b14d228b44d389ed11e22f446e8890d04c206f4381807f162642dc090405d82aa04b40568a690ff629345588b0103562b5c5628041145a269c4f68b1d1632146402e8b0b007645e47a588db11c6237461f8bd110ca2214413893b03d6204c798811902f634c4643901f04c2027c15a81e309ea3e3a0adcb0117822c72096c5310b1a04b48d986450b0504b65348a4d158a0104056844916022b1452691331c76105c05c848511c6219408c81ab1562) (q (ReplayFast.packedGroup 6 0x1bc038805300e6014402a801b271626aa00dc07300e201bc02a805100a6006c3ce40779bb60f8a03ac42d0aad017641383a7272d00a63de89fc803700a450c8f21003628043ff8a28803700a450c865700361c4c1e9805d18fa358c389867f282213849c9405d846e006c0148a19008e3c8432b87130cfe358c08989af0b6e007c75286f90dfa1e2c39f875509c21ef4406801113fa180414b834f2431011e79087131ac6195c3f48075022626bc0238b410152013c02e40758cae1c4c33f8d63000e510c42840478e26358c32b89af0df21d541be86570e2619fc355848b02cd00a65148155140200a45128075008e399c1b58076808f006c32b8091011a22fc460887f1ba2011a03bc00713fa024404780930f9a1c043be8943104e0e6c1f14075945205545008029144a198c11b8091012601dc60b887f118224ec7338fc50ef9011e8188353048500a63fd8a28803728a435c8a2500a60154037807100e6014400d8787046e0244047802913f201dc43e8883182e21fc6248913118224ec76c8a011de627f4173883b0fd2011a014ca290d722894048808d005208441218883182e21fc48988c1127602440478ed91db628043f487fd008f0f8c8188bbf0fa60032014ca290d7e281435c8a250cae02340498029110621fc5d8893b090e1124357872d206100a651486bf0d722894029805500de01c4039805100361e1c11b8f7b008e00a40ef8075063d00a635f87a3103e021c64e8911222628543e487e90f4e2efc00680290379021e17989fd140a023404984870892325c03cc7bd0019011e35f8a050cae023404980790f460bcc40f831113fa011c7d28487082e108c2248a090d5e10542ae86e50f4e1f12023c36b11c6209c0238091011e0e6c1ee40798d7e077c35c8a2500ea0c743d48eda80eb281432b8091011a023c04980b900ea3e9424384230cca112450486af029a1cb44f88777178e046203ac0b9011a023c46d88e317a2219408c89f101ba3df45044047871a280201dc42d0ab900a632b846d0d5e15f416d858280371acc5144019986a01b2006c0470052003400c87fd0d3100360068ad70032011c01d801b06660cf419c8a83149a2ac4842836d04762a6a00dc04700361b0400c80638ffa1ec200dc00d001608c400c400d803208c40068b0b1e86011c00c806300362c62031c1f904060b22006c0191cb214cc2cf8663001e406405a92f51f824c140068ae704be1c04465821c8033011c58080190ff62c7458c806300ea093c672913b01e6293406583390cc62ac40d58029158a14640dc93a920320ab203ac06316320064023807516161b3438986510d0219fc0fc8203086a10f406b80d480eb01d458980630ff62c6400c8047046e198c0148ed9158a01e429993a92032170c2e492f51d9205245c780c902a101e65738453163a2c0428c8ab113da28b457a8eed0146230c49581a3035623f43998731043101d603180cb008d018e3fd8b1d00322c04023823715ae01d40578063067a0e3c585802917be2b1401d8ab10a322d8465e81ef0e8d018e0318a4c80eb002c36082c080c72c0402380790d82018c03a40798032011c14a87b480eb01d43fd8019008e1b3436b8ac50e2a243c0c4833917bd01d65808ad70ff600640238a8322760ccc61481d9001600ec057854917be2f44486818880331fec58080190b4e293407f8ab10356168c562858d163a2c6428c80750f56260c0dc407580ea011c58c82850032168c5628b01163a14642d38a4d01fe2ac403c81ab0d8201342a28c9f0b1a474410880f503720ca406688a5098646fc489808680f303fc02380750d8200642d185a7009a16341998d0b1632035c1428657000e1e94106807880eb03fc00c85a7013e01d454140a381462c0204fcb010032169c5268ab103562c4c2d18ac50a8a327c2c687fb013e028e57a8eed118636340ad409f80322c6476d87a70b46169c0268545193e2c042998ec51632001ca218b0b1536011c1998ab1149a098c15d8cff03be02e444f9101187e396a043c5df02b50066023802901fe2c040438019121e383c04f85b115ae011c0e087fb00762c7424e80af0146002a04fc0870032243c6468e0f008e2a0c1998ac515ae2c042cd8ae7042a04cc0578549040a0cdc01d408782fe166c04388bf121e2b9c17f8ab1158a2b5c5808047046e269c4f68a2d0ff605e458e8b190d82146432b8bfd15ea07d41558a9b013e1e941b6926d161600ec2d58f1d19aa08447aa83df1a6605ec0c182df0bae228c8ea908d193a3eba043cae7158a2b5c5808e0f191a1c54099809f163207d438980af010e15220bfcac5008e16c40bf890f03821c5200cca83158a2c040dd810b0b362b9c10a8af5015e438c3fd8018842b011c00581f50d822c641558657122a1e94106c81f09923f0414e41bb95062b1456b8b01008e29340dd800b24622c74051818883772c0405787fb0a4d05fe5268ad7018a2c0455881ab07b62a6c3fd81f5015e062203acb13149a2c042a2858d0b461ac464f8ac50682242c45d885b11b201d40bf8ab10356335454d87fb1632056c2ef857f1dd901d62298a4d1602011c11b89a713da28b407f8ab1035626ec671829118ba0c0421483e507460e9403a8b2b111e20d4172851308ee37a20d8c4c901dd05fe0d885450b46327c0bf8ac48363) (ReplayFast.packedGroup 6 0x2724032802100df1fec4f2402180e2277401089b10d6601bc08689d480df01c44ee8053139a272401780350a3201bc2408417031e1c4c4f0406f8062236464e8c53122239345fe8055832627b2010c053139a272423d802f006a00844e0805500cb01944ec40558216272402989cd00e22774359805513720cbc3d685b10309008623d810b009a014c4e689c900e227741e9806f13b21acc02a89b9024a0afc4f289b5004223f48134055805e00c4062811500aa216a037c053139a2724017803500cb108c24288d900ab314c813405380e22774019802f006200d402a89d900a63dbc4e28089136201bc4e0808d136a023c4e48423090a238c43288851e6234c44ea89e50b260192047c06f138202244d8808d136a01c44ee80531ede271402a8033005e16342988c5113ca02cc69889d5039a220a046c089136201c44ee8053006600bc01880610d8226e479b8707139101be03889dd00a6303404489b100e227740298f6f138a01544ec89b500de164c2c689d5139230b44dc832f19de27944f0859102c603844e8406f80a6312c4dc8055206a01bc43d408980e22774029805513b200cc01780310b3635a44dc808d011226d2046c6c1284502260f68bf080a701c44ee8033005e00c43fd87ff13ca27040298739020a26d2029c7fb13ca01c44ee805313a2003c32b80a70ffe27043fe89d5005e00c44d881ab1e16055c471405580e22774359864f006600bc3fd816901c627944da80d913aa01547b78f371726077c7858bb70481015602a807113ba1acc32780a7031901ce64e8f0a80e34e1c49788a703d101be59c81e880bb17d42f0800d013a275202ac9d100a71fa43dd89ec80a30f141b1814120b500a625f806c804f2bc43fd8af2803b1b043a886570d4e06dc0e9401b801600740178840801700a4514801b13ea002c0138a1102aa003c4c1805113e20d5c13c85a70112462c3e18ffd036a4e84068405180ba283451480271422002c00789830ffa28540aa8a0118f61e2a013c00b00ba2834037807100a601cc0288055005226ac514801b13ea1eec516809d0fd228544a58a05038e02ba005ca290ff6289402e8a0d00de01c4029807300a2015401489ab003628240058a11004e28043ff808d01a60f9c0548a14811b28a4014800b14220174506808f012602340748a14811b02345144027945201bc038805300e6014402a809b13f202440138a148123282402e8a0d012228a4014800b05d62842048ca29013627e400380290016284450487fb144a0174506806f00e2014c039805100aa26ac00d8091142a0f9c77880b501a5026e1e98a290052002c5088a090ff62894037807100a601cc028805513560174506801b13ea024c17f809b018a27c4048833d142a027c5fe83e7121e28146468d8f08f1026e51480290016284402e8a09141a024c0488a150b9a30bc5fe4091945200a40058a11011b027406a405d80de01c4029807300a201540148a29003627d4047805d14020234199833d13f227c40658a090016031450883db013627f450a883b0f390236514801b13ea032c0488a1500ba28040148a29003627d4504800b14220394502808d03822862072ca29003639544fa409181221ff4514409180ba2804514806f00e2014c039805100aa00a400d89f51cca36145ff8a050f0e28240058a11011a39f450a408d8846014c02a801b012617342598b6080bb0554514402981e628a402e89f9000e00a202eca290122006c4fa86c100c60b54046805d141102365008a1501e6006c4fa8a29049e032c4f88c7b1419017600d89f51452024436082d51402018c50a80f3011e024c0468a0d013e18d402e8916811b006c4fa8a29011a01cc038806f00aa023c02880530382395439c8787140a27c421180c51f4a218408c409181e6006c4fa8a29012202340478333067a0ce44fc89f114020e9c1f188bf10be22846fd8a0d0196039450440f3803627d451486c1011e024c516878b013a28543f482051a2627c44fc809b1e6e2834074c09f027903563dd8a2c819b1e7c07440c98abe10f421a903905f502be50a85e1177d027e2f085eb0f15021e6f081f701ad006e514801b013e28240058a11019228b404e8a150b9a4ec4487887f010d028e0038ef0813f027c50a809d019228b204fc09f01921e2a04fc0a3015e2814037807100a601cc0288055003626ac04f8a0d06e6412a04fc5a7015e2814037807100a601cc0288055003626ac3fd8a25011a024c29883e91402027c7d28487082e11240be858302361ecc93980b58fd228b2051c0af140a01bc038805300e6014402a801b13561fec512808d011e27c43c08a0d0b1a1dbc051879911c603ac0ab409b811a023c50485cd013502be0648a2d0fd21e2c0578a150ff62894048808f012602d43968e1b0bbe033450485cd1df218ca066c0c9145a02d43968a3d0732003c3f4809100e601c4037805500a2014c49f93ed1db61f243c38a0113f20dac9a840b580de01c4029807300a2015400d89ab0ff602d451240c980de01c4029807300a2015400d89ab0ff6289439780b59e9a40c2013c0270f3902be2d4809d145a1ff400d820f0f762842054c06f00e2014c039805100aa26ac229808d01260274516872f20621eec49d8a1111ba002c72c84170905028e7d282a12095027e4718885010f)))) (q (q (ReplayFast.packedGroup 6 0x2bc428c81fd15b20d0400d8919126e224442d88d9109a4e346e68417083201cc05c80bb0182157c01d80d7038601c2039c981060e069c332807e803706ac28c810b1bea0d0448c890b1176216c426938d18ba18d411a8ce3022e17b400d404f808e018c3608c0d1e6e2a8c0398ad8808f011c57680cb15b2018c027807398f60074006404781962b643fd8af1008e018c2048061067231ec551406395d21ff40974035806e00d45648063129625cc55b8a3f0ff62bc403986c115da0204574809d0b3e02cc00687b315b21cbc19c8c6903b648aa040c063010226345514081806a2b240318973147e252c55b80730d822bb43fd8af11bd206ac487885f01322b64204808100190266360894b02a502065788de9122e209c4878d4d18d21cb451e87c90732150a039c0351592018c4a58ab70ff62bc44b98a3f1e6e1ebc3d88ad90b3e0ce45748aa318f637a4006890f11421bbc5b68aed073242d457740638ff600d45648af10ffa032c3f487ff15d22b640068aa318f628fc19e824f00c210245764061956e38c4728403580c22ba401a8a3f006e2bac11b802719762adc21180630fd21ffc0068aa300e62bb439c85491dda30aa039c0370ec22baa031c035147e32ec55b802700c22ba401b8aeb040a437c576877f15b1018601a8a3f0b5a1ff486e4035806a29d4199806115d21ff40318a310f66039c09b4061806a29d40138333006e2bac039806119ca02043f48aa3001a01e455b8597012b31ec56c407988463c946f44073806a29d4003800500f200d453a8333012a2b6472a8ab700e6177c01382371c361cb40818519006e2bac2118aed13162a8c0d58de918aa459448780c30e0624746a68d4301d102560398aed0c4a009c01a8a75006e2bac2b1877f1dda09c455b407395da00d453a8007000a009c01b8aeb00e62b643bf8ab714621fa403c407395da01cc4878027006a29d41998e551fe101ce013803715d600d453a8007000a0ccc4c5891d1c1e237447d8ad91caa2adc2118b991bde2df433381df0172030c22887010e061c14190805309420dac04a87291545007600e8aee806b031401b8aeb00e62adc6f788f517a22fa448680351546009c6f48ae91fba444a01ac07315de0ce4085854517be26542d88181013200d2039c6d701da031401b8aeb1546332447588f517a22ce44328be9104e24344b0807315b203144c08b6d07ae32fa039caa3004e1b5c4c580e3048e2ba40d081ab03b608d431b814b00e500de3488037009f1ffc55140378d2200dc023c7e9001900de05180270fa2011c0e08a5b009e00dc9398aec809f0704094804e806f193c02381c10226296c53a86910ffa2ba40138ab7006e42cc3d28943104e3f9400280d901dd044e013800f0e5e2bb43598112808f0534576864f0d66011c396800f1d1e1c4c1124047829a2bb43e886910ffa3bb456c8ae9008e0f4c0ed8d6711c2255c22488a1188a00b2023c14d15da1acc023800e829b009c0a6927314b50536013872f0d121f4434887fd1dda2b645748c7b1ace28fc4ab93ff191a05320c0ce7f15e50296579812f014905fe4c38cc2825f003c04e82e704a90296579800f05ce2bcc5518ef1000a00341cd80a51df22bcc0078edb14ea0db47908aeb004e2ba48668a5b003a2bb40bf8ac91f0e28fc86f87b715b204bc55b861d0e5a30220bfcaf3001e00745768ae9004e032c4a58ad9025e2adc30e872d166d05f62ff80ee82f702e418541539c7644cc05c93910f3104a606587fb048a054c094804a82f3185c6df41698a62400203ec07d0ab5059e3ff833e82c74ad459a412f8bd2004492b87e2825304a40a9404981ba0cc42d28049277645f409741618cb20f62043c7a3010d057e742810480b7016c342415b8b4a15820abcaff15ca4bec2f0801f15e505562998160829b0654576414b86ee285a099c7bb001903a62118b990cce0a4c07440a193160284575412580ba00ea005c00b03b901fe005815e8043002c010807e82370084005814a8233002c01082ec822b002c3a0410f8042002c31440038016000a086c00b0ce5041600580210e7903fe010800b051903ce010800b214d03a600581f081cb002c010834881c30084005818081ab002c10f40d3801600841d440b580161c22057c00b134102a6005898e814f0084005908c8143002c050409f8016176a04dc00b17b5025600580210759024e00580211b290246005837a811f00840058988811b002c010906c8113002c4f9407380423fba038c021101d01be010800b16550196010800b108501760058021107d0166005805880ab002c41b4053801620d201dc00b106500e60058b72806b043c00640338d86195c04a40138026160a018c5990af900be40f87a30b4a037401d402193d2014c4e68033006200844ea8329114a21c401880350ade0cac2f58054804301c44ee802100722712010c053139a01744f6806f08f600c401a802113aa17ac032402180ba27b401789b10042169c3fe895d0f762742017c05d13da008402989cd005e00d408580730bbe17d42f589d113aa39642998529082e1214471888501123ef42e2408980de008403889dd006600bc0d6859f138244ec69889b480e700d402988b480bb01bc23d8053139a00c401a801f013a27444ea805d00cb15a403988fc8043014c4e6802f006a) (q (ReplayFast.packedGroup 6 0x1a001c533000d0006000800281cb03947c0406181f6018200cc59d0031008e01180f280d701ac1c140318c2e00c200ac65d0029053632c8bbc82971e843c841478cae138a0a1c5c3000d04de2e38006826703fc0898fe901d904be3de80ac800b00140ab400b800a002a08ec005023904a600282fc824700141254121800a4a1208dc0051bf904660028344822f00145334113800a2bfa085c005134504260028aae820f00144064103800a0d0a07fc005163503b60028ac281d300142d940e7800a2b92071c00515a903660028a8081a7001452540cb800a1b7a064c0051621030e00286d88183001458440b7800a1b82023c0050db500c62318030805700ac353401f84721f6c73b400fa3b24802006c01f000d001600680050f7a02a400f8007001a1efc002400d801e0b9c00681f5008e001a00dc7a1016d004e13a836106ca1e84077929f1682102c009400d801a1fa4173400d803600343dd8006803714cc0c3801a8097197c02540bb870a124205bc65d0dd605141b340b3814e0f9411a8375024902b60028a988157050c05040a9801a2c7a052c1df0011028e7df8631007605941bb83048143157c064843d0cfa4e4a04ec65f1aad026e2518bd6813303743c240978896109a04ac6cf0c1d02261c087ef077a104c3f0857b1005017e3f78a2f07ee017a042c2990945020632f865d0dea140427f81eb0c1901fe24b827d0ae501f61c3912080f30dac74e407582d60092034c0690b42036c2b081b5088101c606b807500e1018e06b807500c501de98c802480e70ee41aa406181f20222027c3a500dd012e17c925c805b1ad43278c6f0e26012c04581470d6a10ec030804f194e118403b82490059018635a80730242018203bc04b1f4210ec35a864f18de10bc1ec84f7035d01ce35a864f0876329c79581cf00c3193c3d2804b8876012c2b086b50c9e31bc2d1936a809f1ad4327871d18dd012e206843b0e161ad465380730412372c3278c6f0aa6012c21d871f0f06036c3fb404b8aa6103421d86b5194e01cc4d787a30c9e31bc027872700c2012c7de8fe100ee0da414f928480ef154c206843b0e161ad465380730412372c618864f18de06641ad80770962013c02540778316064408489af196e1e0c29681230c8e0d9c0cd90c1079101ce21d80d703fe329a038c0d70aae156c21b84d300d9018e06b807c80370b9c00d80ef015901864e5816703f5006e00d87c303ad01668a9855b0aae034406d843d0caa094a02ac7590471013e78a8c10805721dc01540478fd204ca021c5cd00f100de28d805911d100d600f86570ea21aa4353846508c2127c013c2c5072100860f78bd10e062434010401d8746017200dc53320b6052484381b102a900562348e4e800f2bcc57780070fd21f243fd8af1002a296c1138aa305c2001c3f4803715d60dac00d87010e3240e453a81ed20d622fc49d8d74803733a4003c00715d20034007883b1de1001e0068027006e005452d8aeb13163bc4003818114ea2a8c0ed81ed05c2025c1b583750f9a1c043348919124630fc5e48b39104e24e463990e90231005600d800d003a2adc65d8a3f008e2ba402186c1044e2a8c3fd8c7b15b2165c72a8467010a00540b8857d032e093431085092391006e00e8ab7197628fc0238ae900861b041138aa300360184564401d808600741138aa3008e2ba402186c1009e096451f81ab001a009c00d8ac9006a175c2ec803715d6262c0ed80550bde17c4053807702350156006822703b62a8c0238ae900861b040278259147e06ac00d8ac9004e146401b8aeb0c6a2bbc487890b0cae23745e48b7d1cd61f52027c00d00362b240238ae9004e00dc5758423044e00d42eb80430d8208dc56c8eed15de195c02780a314e9013e28c8aa31316076c027890b1176224446c80ff223e0572027cbc918a61f547358566808f010c36082271546006c564803715d602743fe84bd10d625f42c9800d1a2628fc55b8ad914ea108c40d8cd68087009c00d8ac9006e2bb402180470c4a027425e85a90b2600340278ab6808f010c57682271546006c5648ae9008e2adc65d8a3f00aa01863e887e9048e344c56c810714e9015655b8cbb147e089c5518ae900362b2411b803715d6262c00680551242248c5f0886317d21ef404d8005000e29d202ac027001a2ba400d8ac9156e32ec51f8227154600d401b8aeb0ff608dc4c5805514ea0ccc72a809480ab1cbc2eb85d9015221344ab80d30076144431381d10e760eac02e4047844e2a8c013801b159200d42eb85d9008600dc5758aed046e262c28c80470fd20034204872f15b2459412c87010e0a045451f87cd01a60dac48e889511ba35345cc8b7d18ce071422680628087009c01b8aeb15da089c551801b159200d411b898b0dae2adc211806115d214642ec85d7008e1fa4006872f22ca1c0438281150f9a034c02a836b123a225446e8d4d105e2e645be848918ce0714226804300c703a482b807080c301843fd801b159200dc57587fd04661ecc51f833314ea02ac57740618f4e011a027cad90e5e0282023c2270149006e00d8a3f12e6011c3fe8ae8808f006c51f8d9f0da62bc41278aed067a0184023800d0812032c56c4047803628fc3f489728037011c05b803714ea2bac023894b156e013c5768063021600d411b898b0ff6) (ReplayFast.packedGroup 6 0x1c0401c890f10fe025c08b821b05c2010204bc26322de1f3201cc1ab0a32042c024803900a6025c68a804f04460b644b440999ad619a409a81168053460c0144097809218d402981d880f7414c8c581790b16460c00681d7030a02ac077842d08be05f2024c5d11a5900a65b3875101de12ec236807b029a02dc11582390402163c4a840018006001401e80e7022603040848001002e03640068029019204c402488f90ace115c2f9856b121a227c085847b0a8a04340b68da500c2013c06981e711a616940b1809703e61f32024c003007a00040738029026203040648005002e03648c180ff187e21340848003022600340858049113624ac4808c8d0e661cc4453890f224e021c03785cf0ba2014a024c01701b2460c07f8c3f109a044c084810b001a116404c804901a502666978d2b01ea173c2e889010076229c0464029805204c2043c6310c5e05bc28b8124805300a405e8b668053020c00680290ea2195c64b8cd1030500a65b3884501de05842628546800300f48c1801701b200343e880030a8a042c08480ed0182044c07380ff000a146403480c9010604c45b380ef07fa00a431a81b9027a243c488891701f203ec48e8895191a374441380630ace08d4227800b020a0a3c00040298262195c3a8885516ce03bc0c380e7230606740d580d3036a00a481e84030dee04b42af40298cae1d4464b811b0d4e084411782511d7a03ac095855501b600a420a40698a32230c2298dc502fe23e449585cf187e1ccc398884d0249018e3818d00807b02a409780a9007a018c05440498b4a0122031c00302621eec17381070e1a1f34003918a80b31eec054400782aa001c0e8814f0c21000e001802f934a4484006813116be06da001c131015200f4054802f0006168409780498326058c8c6402f800602a4098812f0b42012401e802e8093168403481b505ce416c59a918b0f7605540ed88cb01a100be2ab8059087a19dc8c64003805e005c08480a900060124073400381b2034c2ce8dfb113e31243dd81310006156c05c806303460c12031cfbd00c605cc1c486e300e1018e82d848d00ce01c2017c02f198a016e8c0808a805f005c09180a9005e01263dd8048805f005c06980ed01ce2db407a889f1146229445087bb1892327443888bf038204c40178e9d00b604ba017c01701b203fc076810902160304017836b07c20c1400d811108420c52017c01701b2042482d87c900c600bc05680b906da0652031c003035e052480c91ef0301016e001918b03ba2e048228f89000d0126001858902ce3ef40c040398a1e178c31a401b87be0f840cf81a480330bcc028841110a9005e0988edb00361fb40548017007a4c1a00bc1311db6006c3f680a900721674031801707260e5400c803d8f76000a00bc017103e416c06f831f063607dc08c403982623b6c00d87ed0152016c01780df20b60e1c81c87bb000605540cb402f8fda02a43dd80030ab6157c31c90190285006e09381311db6016c08481070036037408980ff1db605a4073802f06d60e1c81c83930f8602b40ad80ed007a157c0a58038807b03fc3cf8087022e02dc4d680c9005709743a8802a807300342af8b67082e03244618fed1b9900be06e87d1022603fc06087cd0e0200e401785a50092304c2b0811703be105c170866d124630fc44288271272435c66c8e131a3a085c10d8511020900e63e6870120b6019c06e816901ce001408980ff021603b428c80a1015a02643d1881f0abe0ff420b9019080600f40648b3708a6364439880392019026638080dd02d2039c07f80991826425c08b80b704160ed47098017127639c4450855f019a04a2050c0ed01ba05a407382f3014202640648d93022d006e09381311db6041c00d80bb836e003200dc38705e631f4028905b0e361c6405d81bf01be04640ba874b03ee035c00d81450546157c59d842d01d1049e8f880a902621c3463e812e815705e434a8547047247cc9eb40a1a3ee03748f882f3032202640d983b5016e196c105405b85ee0284055812701be30449c987cd087a016a0adc43702b507062fb81c083c31cc45e141a5834a029a0eec00303b63ef4003818109c247ba0edc0030ab6157c31c84e1028507662f3806e809f0e8c02741d78e5601b42ad81730f990586216816083a705740a141d182920744387815083a3055c32e86f6839f193c6da41cd84f61d6437c41c7a5e6232c008815302e2050a0d8c15d119606c20e2c6f702aa01b20e0c44f0add06f60ea8130837703ec07c800a8373039c08980050a0e18d202fc05f026106de3df80ac8363054c0ae816b028506be0a48006835b05440c0416582ca027a020c041048506a621d80ff01920784342811703be20120d3c88b1121068e1b680ac8343054c0a141998a623cba042c4970b0208f4042419782864acc0034195860a03620c9c5a5186904960d481a3024906461c382f31825063e22b841d16a1009e0138c968307009c11786f90dfe005c38c8501030501fe24b807f0a8e398a0c6c67f0d0a1b3c4d7418b8eea135c3bd40a185ee02820c4c5b71b7506162db84ce830716dc26540078b92001a0c0c5c5000d05460a8800682930524003414f829e001a0b8c601000d05ae2fe800682cf17ec003415d898e001a0abc4c9000d0556260800682a70a9c00340f38a72))) (q (q (ReplayFast.packedGroup 6 0x5444f88f9121a24e4006811301c61734084800f003b031c1bb8f80801f044c07f800d01c617340b7813f003a1a24060810b0fa204c43a8815f1e92038402680ed00ba003c1d18c44803b044c07f800d01c617340b7813f0d12030408587d101ce00145fe85670a2e11240988c9702be0844026801d0649005600681130b9a03040848bd1002a3cec5b2854901da03040478c49187e389401186690e0204c43a886570df209a40e4821104261aa43618116803700bc0014019882e0292003c003017600ac001800d036e009c001813103aa03fc06080c9001a000407180070226173400c810902160e1c17980510822047c00f90910fce00441cc801b022e011c09c82e1004203b414c8463004a16640188085141601fc025803f03be1c0401b4025822e04240698119203e107c18d40218b9a3cec65e802107a1006e001813105e60e1c02880190822047c00f9091002213b43f38399068e075407f80c1001a0004071800702261734084810b05fe4f1c06981ab008603b414c8463005a125c0bb8587010202c4910850b00d60094286851f03be18dc0368e23121e245c0ac891d084a209c334801b0e0a0242016c387091a07dc03b40278006003400c8131004e06da00cc003001a00640db802b870e3a740984019800e044c001800d0002038c0848005018200b401981170262075407f80190192086c2e6810b008200ac3828087121e383c43f85490cca435a015c0c90082039c2e6818f04360b846978f530e623af407d81bb00ba078c41580448033000c098800d000e06dc00180c1005a03b4089800d0002038c2e680e70212001469780d3070e0bcc64a801900a20624012802b08c2033a01bc0f10cd100ce07380070226000c006800101c6173408480051a5e034c09893c7036d00b60898003001a000407180e7235a14648f880fe80330e1c00182f300a20034000865716ce00cc00c81890415009e1c382f300a2104408f801f212200445b38027166a01fa015c00d16ce020c0198c97031208ba013c2f3070e2d9c0a38497039601d4246400780061fb476d800300fa022a001c0590242000c098870d000e04c48b98002800f055400388cb02a5000e054812f0262000c08382e680131c4c37c86f7135e4a1c0044017a17a00ec2eb8fcc802b17547e74003800620044fd805b000702a401580a90006005c0984003800602a2007c4671d45000e0158003002a04c2001c0a90056042c08480e70092000c007895711423534013803d0191009e0168130801f036400080e3018203fc0848131001e1eec01380c9006e17dc22c892a806f042c3dd8027019211ec3128037113e249c01c403793c61eec61f8bd1189221347a8805505b200dc49d8d4d055e018421287030ccd018604f8b6501a900de0c5803680ab01bc02e8053022a33c2024c13101fe1cbc01680c8807b344401cc2af015d000e09887bb070e31f4001905b0dce05243064003870e0bcc63e905b0e360524001875f0e2205ac008400f8262003c01e80a8801f00e405481310f761ef4056805501e6003c02481670302074c0ab838904ea053c008815101de0d8416792c480ab1c6c3dd80488073000407180ed01ce030408e80ff0152042c312803901921cbc3dd8c691812249c382870317a215240b2854c807302a4098802b005b1eec013c657007200b40b8816b10aa009c008838b029209ec3af86ff02ae03ba024c16701e6003c0c08155029201b2016c7550ea60124016404d814e04543ba404982e2004201ec017005500de01b877a8073195c0168855000500b63aa87530022053c09b81550dca4632015c7bd0659009e59a81c48007009c0aa8157231601b4001802982921232013cb8f0341005e3dd86510e2606c43e681c702aa462a00ac7bb02ce03cc007818102aa05248c5905a801f059c07981428007054c0d64001802e0004084803d273a000c21d81310e2619440c686f90e5a00b40d44003802e000c000803d273a04c405d86510e26003c013853102ee10d400a852f04b63a7425f918a804f032407680ff022603640738005198623e447e8c49193a34546e684170cfe1a1406581df03f2035c0bd855e801f19440e68751004e12ec04e800e804f19443a886f904ba00ac81e86b7004d004e1ce9046800300f405d8017007a03640068003230600043cf853101ae004c098810b0212030408980e701fe001401480c9008209f40e180390ace24ac47c88fd120232343968731187e3744453890f22820274426912702b21c0404385cf012500e6020845900c20cac75e88f911fa2404646868b187e31246e888a7121e3d24426808d024a028a014c0d90ea238ac5c783990a8e0f1427f8033192e045c10881ed040d004e00080d70a621e7c01e9183002e036400680030262042c08480c10226039c07f800501da01a40648751002640f45c74013992e1d4411480b70d4d000601e80010052414c2c5817900f6462c2a3818700e2019c38d8012805300f40008131030e00a401c858f02c606640248c810806185c25185808093163c04d857d00aa2ca2020c495168e05b201cc03d230600040988029018603240c38003022603fc07685190212042c00b80d9001a01340698103035600e448c892112462e6c489882703c237a402486350b9e179c059403981820324031884d0132) (ReplayFast.packedGroup 4 0x3400080e30212006c2e6801d01fe18940858347039a007c7c080c5017e034c00c889f117a23e44868939027e05bc0058057050e0b7c05983df033a0e641d1804f00ca21a44638859027600142b18009047203f406491cf0fc61f9c19480110e5a086c080819b0266045c0a08094800b015c00685cd02de189408580e7000a438c5fe856701da112400a80c91746115c0f284b50606069c2dc40158ca21d4435a8cd10069002e0848003001a000407185cd02de04fc00380d9003a042c00786630042158c00480150192014c0b684d100ca462c42c800b01fa088419440198002038c007800701b22f44624854900320c0a005c1090006003400080e30b9a05bc09f800f0e26001c06c801d0cc60084004807f019203dc0b683fd001500862e686250216039c0028bfd010e145c73c8e85016a1dd200fc00f00f204c200dc003001a006c833401590ae01bc07e90588013003c327800700060004389875104ba3eec94381cf0011003e00181bd0182003c001800d0036044c0008109000e036407f80c901c617340858041003a0054486813f02de017400f803b00aa2f642e9401f909a2f2c712401581c60074020810b187e2f44072810f109a2d942a4836d022a008c0478887044209b2007c0030036000400380d9001e06f4001400f81c6)) (q (ReplayFast.packedGroup 2 0xe04002905b0052054a002c00107021f3482d81af02ae057437680ef00e643ca001c9950003000c0de80ff0006003400080e30212042c00380d9003617340988005015a0db41cd8f8100323d6c44f88bd121a33f47aa801307be05bc032805d05be216400b85e120050016098800f0ca21c4c001800701b2) (ReplayFast.packedGroup 1 0x131000e000400280a9001a000c04481b6800f000402f8131015200163dd812f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2160040 : (runProg 6 (evenMask 217) (s2160040,get4 s2160040 0) p2160040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2160040 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3304 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z3989,Z882,Z882⟩,(R (R Z1661 u41 41) u49 49),Z2412⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),(R Z4060 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),(R Z2589 u122 122)⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,⟨Z1286,Z4146,Z1286,Z1286⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1511 126),(R Z2219 u123 123),Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z913 27),(R Z4005 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1705,Z2432⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4092,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,Z2632⟩,⟨⟨Z561,Z3782,Z561,Z561⟩,(R Z1321 u122 122),Z2042,Z2792⟩,⟨⟨Z746,Z3932,Z746,Z746⟩,Z1538,Z2262,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨(R (R Z975 u28 28) u52 52),Z4024,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1742,Z2471⟩,⟨⟨Z433,Z3617,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4109,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,Z2682⟩,⟨⟨Z609,Z3831,Z609,Z609⟩,(R Z1423 u91 91),(R u121 Z2109 121),Z2834⟩,⟨⟨Z791,Z3953,Z791,Z791⟩,Z1570,Z2320,(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3436,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,Z1775,Z2537⟩,⟨⟨Z468,Z3658,Z468,Z468⟩,⟨Z1181,(R Z4127 u53 53),Z1181,Z1181⟩,(R u70 Z1938 70),Z2699⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1476 u125 125),(R (R Z2169 u110 110) u122 122),Z2854⟩,⟨⟨Z847,(R Z3969 u53 53),Z847,Z847⟩,(R (R Z1610 u28 28) u64 64),Z2383,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3993,Z892,Z892⟩,(R u65 Z1676 65),Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),Z2594⟩,⟨⟨(R Z526 u91 91),Z3756,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4150 u60 60),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z2004 71),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1516 126),Z2250,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,(R Z4009 u60 60),Z928,Z928⟩,Z1716,Z2439⟩,⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4096,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,(R Z2642 u123 123)⟩,⟨⟨Z567,Z3787,Z567,Z567⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2059,(R u126 Z2797 126)⟩,⟨⟨Z755,Z3938,Z755,Z755⟩,Z1543,Z2266,Z3096⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨Z980,Z4028,Z980,Z980⟩,Z1746,(R Z2485 u110 110)⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2686⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R u61 Z1437 61),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2838⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3957,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1582 u91 91),(R (R Z2327 u110 110) u125 125),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1783,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z473,Z3696,Z473,Z473⟩,⟨Z1207,Z4132,Z1207,Z1207⟩,(R u70 Z1950 70),Z2732⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R (R Z2192 u41 41) u44 44),Z2859⟩,⟨⟨Z856,(R Z3973 u60 60),Z856,Z856⟩,Z1617,Z2387,(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3997,Z898,Z898⟩,(R u65 Z1684 65),Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z538,Z3761,Z538,Z538⟩,⟨Z1301,(R Z4155 u60 60),Z1301,Z1301⟩,Z2019,Z2783⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1523 126),Z2254,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3359,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z948 u91 91),Z4015,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1724,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3599,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4101,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2674⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,Z1415,(R u121 Z2093 121),Z2812⟩,⟨⟨Z775,Z3943,Z775,Z775⟩,(R u27 Z1547 27),Z2271,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z987,Z4034,Z987,Z987⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3632,Z451,Z451⟩,⟨Z1158,(R Z4118 u53 53),Z1158,Z1158⟩,Z1905,Z2690⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,Z1457,Z2145,Z2843⟩,⟨⟨(R u65 Z828 65),Z3961,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1586 u91 91),Z2333,Z3211⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3486,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1794,Z2570⟩,⟨⟨(R u27 Z480 27),Z3712,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1215,Z4136,Z1215,Z1215⟩,(R u7 Z1976 7),Z2739⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1484,Z2197,Z2875⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,Z1629,Z2392,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4001,Z905,Z905⟩,Z1696,Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4087 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2624⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3775,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R Z1317 u122 122),(R Z4161 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2028,(R u126 Z2787 126)⟩,⟨⟨(R u71 Z732 71),Z3928,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2258,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4020,Z952,Z952⟩,Z1731,Z2467⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4105,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,Z2678⟩,⟨⟨Z599,Z3827,Z599,Z599⟩,Z1419,(R u121 Z2102 121),Z2823⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,Z1562,(R Z2298 u41 41),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z4038,Z993,Z993⟩,Z1763,(R u121 Z2528 121)⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨Z1172,Z4123,Z1172,Z1172⟩,(R u6 Z1923 6),Z2694⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,Z1465,(R Z2165 u110 110),Z2847⟩,⟨⟨(R u65 Z835 65),Z3965,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1595,Z2342,Z3246⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4056,Z1043,Z1043⟩,Z1798,Z2580⟩,⟨⟨(R u27 Z490 27),Z3718,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u121 Z1260 121),Z4141,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1505 u62 62),Z2211,(R Z2883 u64 64)⟩,⟨⟨Z875,Z3983,Z875,Z875⟩,Z1638,Z2401,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3305 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3990,Z884,Z884⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨(R u71 Z311 71),Z3514,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1822 u52 52),(R Z2591 u122 122)⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4147,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,(R u71 Z2000 71),Z2765⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,(R Z2220 u123 123),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z916 27),(R Z4006 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1707,Z2433⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3577,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1099 70),Z4093,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,Z2636⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,(R u27 Z1339 27),Z2045,(R u126 Z2793 126)⟩,⟨⟨Z749,(R Z3933 u60 60),Z749,Z749⟩,(R u27 Z1539 27),Z2263,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨(R (R Z976 u28 28) u52 52),Z4025,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1743,(R Z2482 u110 110)⟩,⟨⟨Z434,Z3618,Z434,Z434⟩,⟨(R u71 Z1146 71),(R Z4110 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2683⟩,⟨⟨Z610,Z3832,Z610,Z610⟩,(R Z1424 u91 91),Z2112,Z2835⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1575,(R (R Z2323 u110 110) u125 125),(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3437,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,(R Z4043 u53 53),Z1001,Z1001⟩,Z1777,Z2541⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨Z1184,Z4128,Z1184,Z1184⟩,(R u70 Z1941 70),Z2727⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1477 u125 125),Z2170,Z2855⟩,⟨⟨Z849,(R Z3970 u53 53),Z849,Z849⟩,(R (R Z1612 u28 28) u64 64),Z2384,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3309,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3994,Z894,Z894⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨Z315,Z3540,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,Z2613⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,⟨(R (R Z1295 u28 28) u58 58),Z4152,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2005,Z2780⟩,⟨⟨(R u71 Z720 71),Z3921,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1517 126),Z2251,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,(R Z4010 u60 60),Z931,Z931⟩,Z1718,Z2444⟩,⟨⟨(R u65 Z403 65),Z3593,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,(R Z4097 u53 53),Z1110,Z1110⟩,Z1848,(R Z2644 u123 123)⟩,⟨⟨Z574,Z3789,Z574,Z574⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2060,Z2802⟩,⟨⟨Z758,Z3940,Z758,Z758⟩,Z1544,Z2267,Z3097⟩⟩,⟨⟨⟨Z188,Z3403,Z188,Z188⟩,⟨Z981,(R Z4029 u60 60),Z981,Z981⟩,Z1748,Z2486⟩,⟨⟨Z443,Z3625,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨Z618,Z3867,Z618,Z618⟩,(R Z1449 u25 25),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2839⟩,⟨⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u91 91),(R Z2328 u125 125),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4049,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1784,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨Z1210,Z4133,Z1210,Z1210⟩,(R Z1952 u110 110),Z2733⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2862⟩,⟨⟨Z858,(R Z3974 u60 60),Z858,Z858⟩,Z1619,Z2388,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),Z3998,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1831,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3762,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1303,Z4157,Z1303,Z1303⟩,Z2022,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1525 126),Z2255,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z949 u91 91),Z4016,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1725,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z411 65),Z3602,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4102,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2675⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,Z1416,(R u121 Z2096 121),Z2813⟩,⟨⟨Z777,Z3944,Z777,Z777⟩,(R u27 Z1552 27),Z2274,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z4035,Z990,Z990⟩,Z1754,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨Z1163,Z4119,Z1163,Z1163⟩,(R u6 Z1918 6),Z2691⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1459,Z2147,Z2844⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1587,Z2334,Z3231⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3491,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4053,Z1037,Z1037⟩,Z1795,Z2573⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨(R u121 Z1249 121),(R Z4137 u60 60),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1977 7),Z2742⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2201,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z868,Z3980,Z868,Z868⟩,Z1635,Z2393,Z3296⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨(R u27 Z907 27),Z4002,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1698,Z2429⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4089,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,Z2626⟩,⟨⟨Z556,Z3776,Z556,Z556⟩,⟨(R Z1318 u122 122),(R Z4162 u60 60),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2033,(R u126 Z2788 126)⟩,⟨⟨Z735,(R Z3929 u53 53),Z735,Z735⟩,(R u27 Z1535 27),Z2259,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4021,Z954,Z954⟩,Z1733,Z2468⟩,⟨⟨Z424,Z3614,Z424,Z424⟩,⟨Z1132,Z4106,Z1132,Z1132⟩,Z1881,Z2679⟩,⟨⟨(R Z601 u5 5),Z3828,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1420,(R u121 Z2104 121),Z2824⟩,⟨⟨Z787,Z3948,Z787,Z787⟩,Z1563,Z2313,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3432,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z4039,Z996,Z996⟩,Z1772,(R u121 Z2529 121)⟩,⟨⟨Z460,Z3653,Z460,Z460⟩,⟨Z1174,Z4124,Z1174,Z1174⟩,(R u6 Z1924 6),Z2695⟩,⟨⟨(R u6 Z635 6),Z3885,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,(R (R Z2166 u110 110) u122 122),Z2849⟩,⟨⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1601,(R Z2353 u62 62),Z3247⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1799,Z2583⟩,⟨⟨(R u27 Z493 27),Z3719,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1261 121),(R Z4142 u53 53),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1506 u62 62),Z2214,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z876,Z3984,Z876,Z876⟩,Z1639,Z2409,(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 Z3306 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3991,Z886,Z886⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),Z4077,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3742,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z4148 u53 53),(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,(R u71 Z2002 71),Z2766⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,(R Z2221 u123 123),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4007,Z921,Z921⟩,Z1710,Z2435⟩,⟨⟨(R u65 Z396 65),Z3578,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4094,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1844,Z2639⟩,⟨⟨Z563,Z3784,Z563,Z563⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2048,(R u126 Z2794 126)⟩,⟨⟨Z751,(R Z3934 u60 60),Z751,Z751⟩,(R u27 Z1540 27),Z2264,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨(R (R Z977 u28 28) u52 52),Z4026,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1744,(R Z2483 u110 110)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2684⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,(R Z1426 u91 91),Z2117,Z2836⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,(R (R Z2325 u110 110) u125 125),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3439,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4044,Z1002,Z1002⟩,Z1778,Z2560⟩,⟨⟨Z471,Z3661,Z471,Z471⟩,⟨Z1186,(R Z4129 u60 60),Z1186,Z1186⟩,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),Z2188,Z2856⟩,⟨⟨Z850,Z3971,Z850,Z850⟩,(R (R Z1613 u28 28) u64 64),Z2385,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3995,Z896,Z896⟩,(R u65 Z1681 65),Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4081,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z529,Z3759,Z529,Z529⟩,⟨Z1296,(R Z4153 u53 53),Z1296,Z1296⟩,Z2011,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z721 71),Z3922,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1520 126),Z2252,Z2897⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z937,Z4013,Z937,Z937⟩,Z1721,Z2450⟩,⟨⟨(R u65 Z405 65),Z3594,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,(R Z2645 u123 123)⟩,⟨⟨Z575,Z3791,Z575,Z575⟩,Z1412,Z2061,Z2806⟩,⟨⟨Z761,Z3941,Z761,Z761⟩,(R u27 Z1545 27),Z2268,Z3098⟩⟩,⟨⟨⟨Z189,Z3405,Z189,Z189⟩,⟨Z985,Z4031,Z985,Z985⟩,Z1749,(R Z2487 u110 110)⟩,⟨⟨Z448,Z3627,Z448,Z448⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2688⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1455,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2840⟩,⟨⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1584,Z2330,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4050,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1786,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u27 Z477 27),Z3708,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1212,Z4134,Z1212,Z1212⟩,Z1958,Z2736⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2863⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,Z1620,Z2389,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3999,Z902,Z902⟩,Z1687,Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4085 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2621⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3763,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1307,(R Z4158 u53 53),Z1307,Z1307⟩,Z2023,Z2785⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1526 126),Z2256,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z950 u91 91),Z4018,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1727,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3603,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4103,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨Z580,Z3825,Z580,Z580⟩,Z1417,(R u121 Z2098 121),Z2814⟩,⟨⟨Z778,Z3945,Z778,Z778⟩,(R u27 Z1553 27),Z2275,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z991,Z4036,Z991,Z991⟩,Z1757,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,⟨Z1168,(R Z4120 u60 60),Z1168,Z1168⟩,(R u6 Z1920 6),Z2692⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1460,Z2158,Z2845⟩,⟨⟨(R u65 Z832 65),Z3963,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1589,Z2336,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,Z1796,Z2577⟩,⟨⟨(R u27 Z484 27),Z3715,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u121 Z1251 121),Z4139,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1978 7),Z2745⟩,⟨⟨(R Z682 u110 110),Z3908,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1492,Z2203,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z872,Z3981,Z872,Z872⟩,Z1636,Z2394,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z909 27),Z4003,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1701,Z2430⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4090,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,Z2627⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,⟨(R Z1319 u122 122),Z4164,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2034,(R u126 Z2790 126)⟩,⟨⟨Z739,(R Z3930 u53 53),Z739,Z739⟩,Z1536,Z2260,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z4022,Z957,Z957⟩,Z1736,Z2469⟩,⟨⟨Z425,Z3615,Z425,Z425⟩,⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2680⟩,⟨⟨(R Z602 u5 5),Z3829,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R u121 Z2106 121),(R Z2832 u53 53)⟩,⟨⟨Z789,Z3951,Z789,Z789⟩,Z1564,Z2315,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1773,(R u121 Z2531 121)⟩,⟨⟨Z463,Z3654,Z463,Z463⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,(R u6 Z1925 6),Z2696⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,(R Z2167 u122 122),Z2850⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,(R Z1608 u28 28),(R Z2354 u62 62),Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,(R Z4058 u53 53),Z1048,Z1048⟩,Z1803,Z2586⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨(R Z1263 u91 91),Z4143,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3914,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,(R Z2217 u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z878,Z3987,Z878,Z878⟩,Z1640,Z2410,(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3307,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3992,Z889,Z889⟩,(R u65 Z1675 65),Z2415⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R Z525 u91 91),Z3749,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4149,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R u71 Z2003 71),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1514 126),(R Z2222 u123 123),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4008,Z925,Z925⟩,Z1715,Z2437⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4095,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,(R Z2641 u123 123)⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2054,(R u126 Z2796 126)⟩,⟨⟨Z752,Z3937,Z752,Z752⟩,(R u27 Z1541 27),Z2265,Z3095⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨Z979,(R Z4027 u53 53),Z979,Z979⟩,Z1745,(R Z2484 u110 110)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2685⟩,⟨⟨Z613,Z3861,Z613,Z613⟩,Z1428,Z2135,Z2837⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u91 91),(R (R Z2326 u110 110) u125 125),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,(R Z4045 u60 60),Z1003,Z1003⟩,Z1780,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,⟨Z1190,Z4131,Z1190,Z1190⟩,(R u70 Z1947 70),Z2730⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1479 u125 125),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2857⟩,⟨⟨Z854,Z3972,Z854,Z854⟩,Z1614,Z2386,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3996,Z897,Z897⟩,(R u65 Z1682 65),Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4082,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z532,Z3760,Z532,Z532⟩,⟨Z1297,Z4154,Z1297,Z1297⟩,Z2016,Z2782⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1522 126),Z2253,Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z945 u91 91),Z4014,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1722,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3598,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),(R Z4099 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,(R Z2646 u123 123)⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,Z1414,Z2062,Z2811⟩,⟨⟨Z772,Z3942,Z772,Z772⟩,(R u27 Z1546 27),Z2269,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3410,Z190,Z190⟩,⟨Z986,Z4032,Z986,Z986⟩,Z1751,(R u121 Z2516 121)⟩,⟨⟨Z450,Z3629,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),Z2689⟩,⟨⟨Z622,Z3871,Z622,Z622⟩,Z1456,(R (R Z2143 u44 44) u58 58),Z2841⟩,⟨⟨(R u65 Z826 65),Z3960,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1585 u91 91),Z2331,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3479,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,Z1789,Z2568⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,⟨Z1213,(R Z4135 u53 53),Z1213,Z1213⟩,(R u7 Z1965 7),Z2738⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,(R (R Z2195 u44 44) u59 59),Z2869⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1625,Z2390,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z903 27),Z4000,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1693,Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4086,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1834,Z2623⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3764,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1312,(R (R Z4159 u53 53) u60 60),Z1312,Z1312⟩,Z2025,Z2786⟩,⟨⟨(R u71 Z730 71),Z3927,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2257,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z4019,Z951,Z951⟩,Z1730,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z417,Z3610,Z417,Z417⟩,⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,Z1418,(R u121 Z2100 121),Z2815⟩,⟨⟨Z784,Z3946,Z784,Z784⟩,Z1558,Z2276,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4037,Z992,Z992⟩,Z1760,(R u121 Z2525 121)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨(R Z631 u69 69),Z3883,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1462,(R (R Z2164 u110 110) u122 122),Z2846⟩,⟨⟨(R u65 Z834 65),Z3964,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1590,Z2340,Z3245⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3496,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4055,Z1041,Z1041⟩,Z1797,Z2579⟩,⟨⟨Z487,Z3716,Z487,Z487⟩,⟨(R u121 Z1252 121),Z4140,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,Z1493,Z2207,(R Z2882 u52 52)⟩,⟨⟨Z873,Z3982,Z873,Z873⟩,Z1637,Z2399,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4004,Z911,Z911⟩,Z1704,Z2431⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4091,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,Z2630⟩,⟨⟨Z559,Z3780,Z559,Z559⟩,⟨(R Z1320 u122 122),(R Z4166 u60 60),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2038,Z2791⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,Z1537,Z2261,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R (R Z973 u28 28) u52 52),Z4023,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1741,Z2470⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨(R u71 Z1142 71),(R Z4108 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,Z2681⟩,⟨⟨(R Z604 u5 5),Z3830,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1422 u91 91),(R u121 Z2107 121),Z2833⟩,⟨⟨Z790,Z3952,Z790,Z790⟩,Z1569,Z2317,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1774,(R u121 Z2532 121)⟩,⟨⟨Z466,Z3656,Z466,Z466⟩,⟨Z1178,Z4126,Z1178,Z1178⟩,(R u70 Z1935 70),Z2698⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,(R (R Z2168 u110 110) u122 122),Z2853⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,(R (R Z1609 u28 28) u64 64),Z2382,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨Z1269,(R Z4144 u60 60),Z1269,Z1269⟩,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3915,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1510,Z2218,Z2886⟩,⟨⟨Z880,Z3988,Z880,Z880⟩,(R u1 Z1644 1),Z2411,(R u126 Z3303 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2160040 ok2160040)
