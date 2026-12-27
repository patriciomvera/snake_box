import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s691977 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 7583686673) (lf 139103053717661) (lf 3424585)) (node (lf 11476885643) (lf 7084382990303170461848) (lf 8255266891) (lf 3539327)) (node (lf 10182981059645553156100) (lf 48933166964805) (lf 16577896633) (lf 10182981059645553156100)) (node (lf 95119098552453) (lf 6241820693) (lf 3350935) (lf 95119098552453))) (node (node (lf 2617368583) (lf 1532085) (lf 8523604047) (lf 3424599)) (node (lf 80999653353768227677749252) (lf 68723839311901) (lf 69826572574823) (lf 80999653353768227677749252)) (node (lf 13745439023113) (lf 43435877294091) (lf 140204713140459) (lf 13745439023113)) (node (lf 1384489) (lf 14967054551) (lf 3211543) (lf 1384489))) (node (node (lf 40133852274697) (lf 7986405399) (lf 876647) (lf 3391851)) (node (lf 6346382602072256233604) (lf 140200551866543) (lf 140203773452463) (lf 6346382602072256233604)) (node (lf 1946378251) (lf 990906280989769868) (lf 115457138711704186634747998) (lf 1946378251)) (node (lf 129204361732267) (lf 15101272279) (lf 3227941) (lf 129204361732267))) (node (node (lf 110512261177481) (lf 11511025036863824265240) (lf 7986798663) (lf 3342711)) (node (lf 927820697673220230) (lf 11953940565910847266820) (lf 16980549813) (lf 927820697673220230)) (node (lf 10478164998020038606868) (lf 132506252353741) (lf 70927023743041) (lf 10478164998020038606868)) (node (lf 96218744414351) (lf 53332555817037) (lf 3522871) (lf 96218744414351)))) (node (node (node (lf 9262121092) (lf 4362444817) (lf 1135030266232471708) (lf 3342667)) (node (lf 24740957888523) (lf 12819325099) (lf 1126030764498567338) (lf 1376296)) (node (lf 117110136348821) (lf 12101460469257547055112) (lf 135256306548920) (lf 117110136348821)) (node (lf 1026919682362613892) (lf 14564368533) (lf 3547567) (lf 1026919682362613892))) (node (node (lf 10134560903) (lf 4094107701) (lf 139652943757518) (lf 3408225)) (node (lf 112709673787531) (lf 69823350956091) (lf 61030076637231) (lf 112709673787531)) (node (lf 31337759285257) (lf 1679437) (lf 68727732019261) (lf 31337759285257)) (node (lf 101716168319113) (lf 16577716439) (lf 3244315) (lf 101716168319113))) (node (node (lf 84122371432583) (lf 16577454263) (lf 15705358564) (lf 3408241)) (node (lf 5301739535) (lf 4362592313) (lf 1974385) (lf 5301739535)) (node (lf 102814874558603) (lf 12322920488879339945998) (lf 115457138711701987074490430) (lf 102814874558603)) (node (lf 1053944579064422538) (lf 15101272277) (lf 3309867) (lf 1053944579064422538))) (node (node (lf 7379454317793767399558) (lf 101717107875993) (lf 16040911015) (lf 3244411)) (node (lf 79724123619464) (lf 1026937276964839556) (lf 2023543) (lf 79724123619464)) (node (lf 990878240020267148) (lf 123709085524113) (lf 70926084087873) (lf 990878240020267148)) (node (lf 131403384938639) (lf 53332555767837) (lf 3350935) (lf 131403384938639)))) (node (node (node (lf 9463472261) (lf 7583834153) (lf 6510338135) (lf 3408207)) (node (lf 42332338626565) (lf 16845856923) (lf 62129722662989) (lf 1638472)) (node (lf 1677910023) (lf 114912455598217) (lf 2056315) (lf 1677910023)) (node (lf 100617059377319) (lf 16443416773) (lf 3244301) (lf 100617059377319))) (node (node (lf 11208351879) (lf 7852171285) (lf 12987084341976450695256) (lf 3514795)) (node (lf 95117487743109) (lf 69823350956079) (lf 132507192090799) (lf 95117487743109)) (node (lf 10330573028832560988180) (lf 59928551710733) (lf 114852675792889672121417788) (lf 10330573028832560988180)) (node (lf 101166412513416) (lf 1777753) (lf 3490077) (lf 101166412513416))) (node (node (lf 110512261111943) (lf 1515577) (lf 7852564549) (lf 3539313)) (node (lf 5301985295) (lf 11806492703664705601592) (lf 16175186128) (lf 5301985295)) (node (lf 33537051025429) (lf 114912858316945) (lf 1148555360443678910) (lf 33537051025429)) (node (lf 95119165653132) (lf 15101272265) (lf 3211569) (lf 95119165653132))) (node (node (lf 5033271307) (lf 106115288703129) (lf 62129454243913) (lf 3506557)) (node (lf 114358941221000) (lf 43435608825863) (lf 1684411688424226870) (lf 114358941221000)) (node (lf 1288063580033433614) (lf 8265082710607389065360) (lf 3219847) (lf 1288063580033433614)) (node (lf 1071961176664260750) (lf 51132995575837) (lf 3473729) (lf 1071961176664260750)))) (node (node (node (lf 13221798021) (lf 450613) (lf 6376087631) (lf 3227987)) (node (lf 24740957888517) (lf 35738221977629) (lf 68726792233005) (lf 1966192)) (node (lf 118207768879239) (lf 972891882211803272) (lf 69827243630683) (lf 118207768879239)) (node (lf 127005875314855) (lf 1761367) (lf 3522833) (lf 127005875314855))) (node (node (lf 1122313) (lf 4228325431) (lf 123709958095064) (lf 3309923)) (node (lf 112711552868493) (lf 140200686117051) (lf 140203907735727) (lf 112711552868493)) (node (lf 972878684850667668) (lf 12249124496039062568972) (lf 16980590812) (lf 972878684850667668)) (node (lf 10994736874783114616842) (lf 53332287332377) (lf 3440927) (lf 10994736874783114616842))) (node (node (lf 92919001325701) (lf 35737953542185) (lf 1892455) (lf 3228023)) (node (lf 113809185431687) (lf 1613893) (lf 68727329300533) (lf 113809185431687)) (node (lf 33537050976269) (lf 123709085573265) (lf 70927023841393) (lf 33537050976269)) (node (lf 11611177100) (lf 8255152219) (lf 3227955) (lf 11611177100))) (node (node (lf 9597722763) (lf 12416622745) (lf 13282160193960349040680) (lf 3408255)) (node (lf 46731190542357) (lf 127007083520135) (lf 16577781975) (lf 46731190542357)) (node (lf 1288081174635397134) (lf 1761493) (lf 3285391) (lf 1288081174635397134)) (node (lf 3154452497) (lf 123709890928797) (lf 3293509) (lf 3154452497))))) (node (node (node (node (lf 1106053) (lf 4362444841) (lf 139103053652125) (lf 3457353)) (node (lf 13624369291) (lf 1531963) (lf 7181262891) (lf 1179664)) (node (lf 86321931657349) (lf 57730333745223) (lf 16443449529) (lf 86321931657349)) (node (lf 125905692598437) (lf 5704818709) (lf 3416479) (lf 125905692598437))) (node (node (lf 4764852231) (lf 1532087) (lf 140202699579599) (lf 3391835)) (node (lf 81000833945388945089052676) (lf 68723570745373) (lf 69826572574799) (lf 81000833945388945089052676)) (node (lf 31337759301653) (lf 12175328519691929477130) (lf 140204713140411) (lf 31337759301653)) (node (lf 89464347826474012186542088) (lf 16577667287) (lf 3424537) (lf 89464347826474012186542088))) (node (node (lf 40134926016521) (lf 93696104730989123407757334) (lf 194620672491620) (lf 3342701)) (node (lf 7526974222789667537028) (lf 140200551833775) (lf 131407143362735) (lf 7526974222789667537028)) (node (lf 3959660571) (lf 1695823) (lf 115457138711704186634747966) (lf 3959660571)) (node (lf 102815948431499) (lf 14564384969) (lf 3211559) (lf 102815948431499))) (node (node (lf 110512261243017) (lf 106115288719529) (lf 6912794663) (lf 3449251)) (node (lf 1187857) (lf 112713432342661) (lf 16443547861) (lf 1187857)) (node (lf 10478164998020038606860) (lf 123709085556881) (lf 70927023611969) (lf 10478164998020038606860)) (node (lf 131403384971431) (lf 68725987057755) (lf 3178809) (lf 131403384971431)))) (node (node (node (lf 4630585349) (lf 7583834157) (lf 1135028616360984732) (lf 3391821)) (node (lf 42333143932939) (lf 12819325083) (lf 68727060930667) (lf 1409068)) (node (lf 954862087250813060) (lf 12101532526851584983048) (lf 135256306548920) (lf 954862087250813060)) (node (lf 10847144907794660253702) (lf 14832804037) (lf 3383707) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 3825639445) (lf 1843297) (lf 3440993)) (node (lf 95118293049483) (lf 4362592311) (lf 69826438291535) (lf 95118293049483)) (node (lf 48932092846101) (lf 59928551710789) (lf 68727731888189) (lf 48932092846101)) (node (lf 828755251310133384) (lf 14967038103) (lf 3277083) (lf 828755251310133384))) (node (node (lf 92918464454791) (lf 12282290327) (lf 1876069) (lf 3441009)) (node (lf 5301723147) (lf 70922862583865) (lf 7584194665) (lf 5301723147)) (node (lf 12483518602) (lf 12322920488879339913230) (lf 140204310388959) (lf 12483518602)) (node (lf 1417261) (lf 123709622493337) (lf 3326251) (lf 1417261))) (node (node (lf 7379454317793767399556) (lf 12416639145) (lf 16577781927) (lf 3342715)) (node (lf 936828446616682632) (lf 1630279) (lf 69826975162455) (lf 936828446616682632)) (node (lf 120956816408724) (lf 132505178546321) (lf 3162371) (lf 120956816408724)) (node (lf 855780147877691534) (lf 68725987057741) (lf 3375425) (lf 855780147877691534)))) (node (node (node (lf 10000343173) (lf 7583637521) (lf 69825498701903) (lf 3457359)) (node (lf 24740957921293) (lf 35738222026781) (lf 68727060930637) (lf 1671244)) (node (lf 3691192343) (lf 972891882211819716) (lf 69827377979499) (lf 3691192343)) (node (lf 96218610196615) (lf 14295802005) (lf 3293453) (lf 96218610196615))) (node (node (lf 13355835527) (lf 12416622757) (lf 1585337444088922204) (lf 3539297)) (node (lf 112709673787525) (lf 8523358271) (lf 140203907735783) (lf 112709673787525)) (node (lf 10330573028832560988168) (lf 51132458639373) (lf 114852675792886373586534460) (lf 10330573028832560988168)) (node (lf 101166412497032) (lf 53332287348809) (lf 3522845) (lf 101166412497032))) (node (node (lf 84122371432581) (lf 35737953558569) (lf 16443547813) (lf 3277173)) (node (lf 96216999387275) (lf 12953567416) (lf 16175186128) (lf 96216999387275)) (node (lf 51129237069845) (lf 132505178595529) (lf 1148555360443547838) (lf 51129237069845)) (node (lf 11611226276) (lf 15101272217) (lf 3326257) (lf 11611226276))) (node (node (lf 1812062219) (lf 12953526453) (lf 57731273269289) (lf 3539325)) (node (lf 1220629) (lf 12027736550504451858438) (lf 17114783975) (lf 1220629)) (node (lf 1288081172219478030) (lf 712789) (lf 3227907) (lf 1288081172219478030)) (node (lf 1071961176664227982) (lf 68725718491165) (lf 3522881) (lf 1071961176664227982)))) (node (node (node (lf 1105927) (lf 483383) (lf 8523604059) (lf 3277139)) (node (lf 42333143932933) (lf 68723839311925) (lf 110016382146554406048989228) (lf 2064508)) (node (lf 118209782161559) (lf 1663051) (lf 69827243630651) (lf 118209782161559)) (node (lf 127005875364007) (lf 7986683991) (lf 3178773) (lf 127005875364007))) (node (node (lf 13745036271623) (lf 3825655831) (lf 123709958062288) (lf 3342691)) (node (lf 95118293049477) (lf 106115691372719) (lf 132507191861423) (lf 95118293049477)) (node (lf 972878684850667656) (lf 12249124504285601153036) (lf 16980541660) (lf 972878684850667656)) (node (lf 10994736881380318601226) (lf 48933972287513) (lf 3473695) (lf 10994736881380318601226))) (node (node (lf 110512261111941) (lf 35737953542169) (lf 7986815079) (lf 3252619)) (node (lf 113811198713999) (lf 46734412161093) (lf 1675403389523623988) (lf 113811198713999)) (node (lf 51129237020685) (lf 132505178595473) (lf 70927023841377) (lf 51129237020685)) (node (lf 1433647) (lf 8255135819) (lf 3277107) (lf 1433647))) (node (node (lf 11476770955) (lf 12953526441) (lf 13282128667113555558440) (lf 3441023)) (node (lf 10182836931263069331460) (lf 1035945575462789254) (lf 16577781943) (lf 10182836931263069331460)) (node (lf 10773348927599102173188) (lf 1753300) (lf 3293443) (lf 10773348927599102173188)) (node (lf 7583686697) (lf 139103322218653) (lf 3293511) (lf 7583686697))))) (node (node (node (node (lf 1138821) (lf 3020234769) (lf 1135030266232471756) (lf 3244363)) (node (lf 1155085) (lf 8254873627) (lf 109412288176133265261412394) (lf 1245208)) (node (lf 99516339658901) (lf 57729259986953) (lf 16510779608) (lf 99516339658901)) (node (lf 125906229502117) (lf 14832836821) (lf 3449251) (lf 125906229502117))) (node (node (lf 2617434119) (lf 12483739828) (lf 123160269340878) (lf 3318163)) (node (lf 86321394720907) (lf 1564735) (lf 69826572574767) (lf 86321394720907)) (node (lf 31337759301641) (lf 12175328519692063694858) (lf 139654822969530) (lf 31337759301641)) (node (lf 92919941079177) (lf 14564384919) (lf 3473689) (lf 92919941079177))) (node (node (lf 40134926082057) (lf 12819308727) (lf 1892581) (lf 3285391)) (node (lf 1171471) (lf 1581121) (lf 140203773255855) (lf 1171471)) (node (lf 6107144219) (lf 12322920488879339946054) (lf 115457138711704186634616894) (lf 6107144219)) (node (lf 129205167038635) (lf 14564384921) (lf 3522857) (lf 129205167038635))) (node (node (lf 7379382255801213173892) (lf 106115288719513) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 1224988445433233416) (lf 954875284611965060) (lf 16443416757) (lf 1224988445433233416)) (node (lf 10478164998020038557708) (lf 132505178579089) (lf 70926889525313) (lf 10478164998020038557708)) (node (lf 131404458746027) (lf 51133398229021) (lf 3211577) (lf 131404458746027)))) (node (node (node (lf 1409392645) (lf 7583670289) (lf 1826911) (lf 3539277)) (node (lf 42334217674763) (lf 16845889723) (lf 62129722712141) (lf 1425454)) (node (lf 954862087519248516) (lf 12101532535098123534344) (lf 16510550200) (lf 954862087519248516)) (node (lf 10847144912192706764806) (lf 16443482325) (lf 3178761) (lf 10847144912192706764806))) (node (node (lf 13355786375) (lf 7852204085) (lf 12987084341976450695256) (lf 3473761)) (node (lf 112711552835723) (lf 69823350956087) (lf 69826438094895) (lf 112711552835723)) (node (lf 10330428896601853558792) (lf 59929625469003) (lf 114852675792889672658419804) (lf 10330428896601853558792)) (node (lf 101166412513444) (lf 16577650839) (lf 3293467) (lf 101166412513444))) (node (node (lf 110510650499207) (lf 16577388711) (lf 7852597349) (lf 3457393)) (node (lf 3154239495) (lf 4362575929) (lf 13577380161132323242088) (lf 3154239495)) (node (lf 1286173) (lf 8781650092016033906830) (lf 140204310257855) (lf 1286173)) (node (lf 90673421238057828838834188) (lf 14564368585) (lf 3391789) (lf 90673421238057828838834188))) (node (node (lf 1138699) (lf 12416639129) (lf 15503777959) (lf 3391869)) (node (lf 114358941237388) (lf 47834058006599) (lf 69826975162423) (lf 114358941237388)) (node (lf 120956816408716) (lf 132506252353681) (lf 3187075) (lf 120956816408716)) (node (lf 1071961176664260774) (lf 53332555702301) (lf 3408193) (lf 1071961176664260774)))) (node (node (node (lf 11074084997) (lf 7583834129) (lf 6510338127) (lf 3539279)) (node (lf 42333143965709) (lf 68723839311931) (lf 68727060930605) (lf 1687630)) (node (lf 5838675991) (lf 972888033719779464) (lf 69827377979483) (lf 5838675991)) (node (lf 127005338443943) (lf 16443416725) (lf 3375377) (lf 127005338443943))) (node (node (lf 11208417415) (lf 16443187381) (lf 1585337444088922200) (lf 3195235)) (node (lf 95118293082253) (lf 69823216705583) (lf 132507192058031) (lf 95118293082253)) (node (lf 10330573028832560971784) (lf 12249124504285601153092) (lf 139105067245789) (lf 10330573028832560971784)) (node (lf 1400875) (lf 53332287348761) (lf 3359007) (lf 1400875))) (node (node (lf 92918464454789) (lf 35737953558553) (lf 15369543845) (lf 3342709)) (node (lf 113809185431691) (lf 1581246) (lf 1974480) (lf 113809185431691)) (node (lf 33537051025421) (lf 114912858284177) (lf 1148555359906676926) (lf 33537051025421)) (node (lf 95119165653132) (lf 14564270233) (lf 3162419) (lf 95119165653132))) (node (node (lf 5033287691) (lf 101716973658265) (lf 62129454227529) (lf 3359103)) (node (lf 15944596496389) (lf 113812943986823) (lf 17114783959) (lf 15944596496389)) (node (lf 1288081174635429910) (lf 745559) (lf 3252619) (lf 1288081174635429910)) (node (lf 4362461229) (lf 123709890928845) (lf 3547567) (lf 4362461229)))) (node (node (node (lf 1543577607) (lf 168229171806260) (lf 6376054863) (lf 3293523)) (node (lf 42334217674757) (lf 35738221912093) (lf 1957999) (lf 2080894)) (node (lf 117659959222406) (lf 50033081294923) (lf 69827243499579) (lf 117659959222406)) (node (lf 1035927981128999046) (lf 7986667543) (lf 3195157) (lf 1035927981128999046))) (node (node (lf 40133852209159) (lf 7986421815) (lf 123709823844560) (lf 3457383)) (node (lf 112711552835717) (lf 140200686117047) (lf 140203773485231) (lf 112711552835717)) (node (lf 972878684850651272) (lf 12249124504285601103884) (lf 2089087) (lf 972878684850651272)) (node (lf 102816082665643) (lf 53332287234073) (lf 3522847) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 31339638497305) (lf 7047274535) (lf 3277175)) (node (lf 113811198697611) (lf 55530505183301) (lf 16980549861) (lf 113811198697611)) (node (lf 51131384569877) (lf 132505178579145) (lf 70927023841345) (lf 51131384569877)) (node (lf 91277957943849737030778894) (lf 104576584825608357357895706) (lf 3309875) (lf 91277957943849737030778894))) (node (node (lf 10403045515) (lf 12953526425) (lf 8255283307) (lf 3473791)) (node (lf 10182981046451145187332) (lf 1035945575865442438) (lf 16577650871) (lf 10182981046451145187332)) (node (lf 10773348927599370608644) (lf 1744981) (lf 3318163) (lf 10773348927599370608644)) (node (lf 4362461201) (lf 139103053717709) (lf 3375433) (lf 4362461201))))) (node (node (node (node (lf 1138823) (lf 7583670313) (lf 1008927826794610844) (lf 3293515)) (node (lf 42332338626571) (lf 94905178124558541550600218) (lf 16040943787) (lf 1277980)) (node (lf 117108525703317) (lf 57730333745221) (lf 16510779576) (lf 117108525703317)) (node (lf 125905692565637) (lf 16443449557) (lf 3482023) (lf 125905692565637))) (node (node (lf 9597689991) (lf 1482805) (lf 139653010940110) (lf 3375457)) (node (lf 95117487743115) (lf 4362592315) (lf 69826438324303) (lf 95117487743115)) (node (lf 48932092846103) (lf 113813212455051) (lf 2072701) (lf 48932092846103)) (node (lf 101716168335497) (lf 14967038151) (lf 3522841) (lf 101716168335497))) (node (node (lf 79791760605869319544422404) (lf 16577405111) (lf 1925349) (lf 3375473)) (node (lf 1140973575) (lf 4362592317) (lf 9372022478413690945710) (lf 1140973575)) (node (lf 10404369013426366930954) (lf 12322848423038629232654) (lf 115457138711704186097745982) (lf 10404369013426366930954)) (node (lf 129204227498123) (lf 123709622493385) (lf 3260715) (lf 129204227498123))) (node (node (lf 7379454313395251101828) (lf 12953526455) (lf 16577847527) (lf 3219847)) (node (lf 114908697059469) (lf 1026932878649892996) (lf 1135041811574325428) (lf 114908697059469)) (node (lf 86321998758028) (lf 132506252353737) (lf 70926889394241) (lf 86321998758028)) (node (lf 105015105872015) (lf 68725718605853) (lf 3391803) (lf 105015105872015)))) (node (node (node (lf 4630683653) (lf 4362412049) (lf 6510338139) (lf 3359055)) (node (lf 15944059559941) (lf 12550758555) (lf 68726792478797) (lf 1572928)) (node (lf 1237015) (lf 12101532535098123517960) (lf 16376332472) (lf 1237015)) (node (lf 10847144912193109417990) (lf 14832803989) (lf 3178765) (lf 10847144912193109417990))) (node (node (lf 10134610055) (lf 4094074901) (lf 1585320401457348696) (lf 3490145)) (node (lf 86321394720901) (lf 4362592303) (lf 140203907735787) (lf 86321394720901)) (node (lf 10330573011789929414664) (lf 51132458688525) (lf 114852675792889672658288700) (lf 10330573011789929414664)) (node (lf 92919873962120) (lf 9076798002144061472918) (lf 3391773) (lf 92919873962120))) (node (node (lf 92919001325703) (lf 16577388695) (lf 7047258181) (lf 3482023)) (node (lf 5301723143) (lf 8657575993) (lf 1974510) (lf 5301723143)) (node (lf 15944730714125) (lf 132505178595533) (lf 1148555360443678942) (lf 15944730714125)) (node (lf 95119232770189) (lf 14564368537) (lf 3522863) (lf 95119232770189))) (node (node (lf 1006739467) (lf 106115288703145) (lf 1108016365720617126) (lf 3416479)) (node (lf 114358941237384) (lf 56630151028807) (lf 69826975031351) (lf 114358941237384)) (node (lf 120956816359564) (lf 8855446076609906966728) (lf 3195139) (lf 120956816359564)) (node (lf 1071952929991475342) (lf 68725987057693) (lf 3440961) (lf 1071952929991475342)))) (node (node (node (lf 13221568645) (lf 11216124825265393434640) (lf 8523620447) (lf 3162451)) (node (lf 42334217707533) (lf 33539064438813) (lf 68726792429645) (lf 1835104)) (node (lf 10256777044238889312262) (lf 972891882211819656) (lf 69827377979451) (lf 10256777044238889312262)) (node (lf 100616656707719) (lf 9003002018649834291348) (lf 3457297) (lf 100616656707719))) (node (node (lf 13356032135) (lf 16443154597) (lf 1585337444088905816) (lf 3260771)) (node (lf 112710479126669) (lf 106115691405487) (lf 140203907735759) (lf 112710479126669)) (node (lf 828746454143238280) (lf 12249052438445024641036) (lf 16980590836) (lf 828746454143238280)) (node (lf 10994520702001000833034) (lf 48934106505241) (lf 3408159) (lf 10994520702001000833034))) (node (node (lf 110510650499205) (lf 31339772715033) (lf 134155788124324) (lf 3211639)) (node (lf 96216999387271) (lf 1581240) (lf 2007157) (lf 96216999387271)) (node (lf 51131384569883) (lf 132506252353743) (lf 1148553160883421374) (lf 51131384569883)) (node (lf 11611226252) (lf 8265118743802991411352) (lf 3195187) (lf 11611226252))) (node (node (lf 5033517067) (lf 12416622761) (lf 57731139051561) (lf 3383707)) (node (lf 29139004497941) (lf 118210990497927) (lf 17114783927) (lf 29139004497941)) (node (lf 1288081174635429902) (lf 185823505596500) (lf 3260675) (lf 1288081174635429902)) (node (lf 4362461225) (lf 139103322218709) (lf 3178821) (lf 4362461225)))) (node (node (node (lf 1543626759) (lf 1499317) (lf 8523604055) (lf 3342675)) (node (lf 42334217805837) (lf 68723839311917) (lf 69826572574827) (lf 42334217805837)) (node (lf 1253401) (lf 58829174317131) (lf 13946297033705294348346) (lf 1253401)) (node (lf 1035927981531652230) (lf 103367511432038939215052822) (lf 3227925) (lf 1035927981531652230))) (node (node (lf 40133852209157) (lf 3691307031) (lf 843877) (lf 3211625)) (node (lf 112711552966797) (lf 140200686117039) (lf 131407411798191) (lf 112711552966797)) (node (lf 1269787) (lf 121510062301325) (lf 69827243663423) (lf 1269787)) (node (lf 96218878664843) (lf 123709622509769) (lf 3178789) (lf 96218878664843))) (node (node (lf 110511187435657) (lf 35737953443865) (lf 7986864231) (lf 3309943)) (node (lf 113811198697607) (lf 42336097181701) (lf 16980549845) (lf 113811198697607)) (node (lf 10478020865789331144716) (lf 114912724066449) (lf 70927023743073) (lf 10478020865789331144716)) (node (lf 105015105904807) (lf 1810525) (lf 3326259) (lf 105015105904807))) (node (node (lf 11476787339) (lf 12416524441) (lf 7449960523) (lf 3506559)) (node (lf 10182981059645284720644) (lf 1646665) (lf 1144050110474928310) (lf 10182981059645284720644)) (node (lf 99517413531813) (lf 5973385237) (lf 3326211) (lf 99517413531813)) (node (lf 7583834159) (lf 121510330736797) (lf 3408201) (lf 7583834159))))))
set_option maxRecDepth 524288 in
private def p691977 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a6407d80fd0d3a158c36b41c18306112207ec251023215ca07dc6970d36159c1288699023204ac12a83df045608240fe82c9059a1a3421b87170c4e18a42c585830cea19b42028329069e0dec2678695074612c425a80fb09ae112410e85330a5e112c2ef847d0936160432140fb893a12e434e85170826151a049c6970d1e008c1d0838303821a642b4868504a2021407d8093012a1a2c34983fd06f60f141d1850d09c2137427e84f9089208940e281d681f71a141ef822b04a204fc006868701f61004201859b0d260dec2b68087078a03f42b586270002154c2ba80c70b1617521e3c4fb0d1907063428251027e00340428119078e024c04a868b0d261354267837b069e0f1428681c109f213d42638487890e075a1e3c25102321a141ef837b078a0f1c29a43ff89ea1a721c1c38307fd153e2098548870705341c14117896a12c42248183022e06b2130c261043a1bdc2f143ff8d2e1a6c1ef8687080a0ffc1bd800d0ace04fc29ac22b01f616742b885e503421a1412883c504c2143411d823909ea1a7420b81750b7a1ba407e440984960472202c251023210121d0c02307421a3a1e3c5630a110e86107868887070944204402387be094434b868f027e1a0c0118383024604ac1e386d70d3a16842c883fd0b3e0dec34c84f50d8a0e8c28685350742153c25e81ff0d191646128814d0b2116860a68409823210221e3c14d0d2e15a434c859f0b21070628784dd03ae07040de83c708910dce10e85810bbd045e0f181d4803f05d40bb801f000215ac2b7856d0ae2166c2d080ff06e6045a2eac5b502ed167e1b284d48b23046420343b386fe0ecc30b80fe8b1f19dc30745858cca15aa2bac2b30a11154e20b85098d3a13d428643c3882e0acc353843287071a1412880f307060dec1e28139075a14321c1c379070a0e343708139049e1422145c4e10a6d046e36c843681470704346405382fe0762011c68f0d2e046c1bd80230ad2159c2b186990d361bfc34e40238d1e1a5c02981230256046c34383df027e03cc04286d70d3a028c11180230ae61a640b3814b0102082c0b8c1d70d15008e34780530146088c34b8255024604ac08d837b02521a1c1ef822b04a203cc04286e70dbe0ca41e1869102ce008c0a540a38d2e0954091812b02360dec09f83df0dae1a7427a81290d0e0944079808502e2059c28683a10516028c112428b89c20e8a0b8c69702360dec09f83df0dae1a7427a8687045603cc04286e706521b4c1e183a10d22059c011814b01470a441458552804704fc006806d0146163c2c8856d0aea15ac2ea859f0002087408082a7070610dc313862b0b1616142da860102e2008c18446d7882e0acc21886a78d4e05d2369c2510a19046e1288119870a0e3428740538d1e1a1412880f300a6046c1c2871b049e04e2029c22b001a03ec2cf85750b22166c2b685d50d061a1412880f30dc20f1409c813d0da604641d68053043a1b5c284411b86f60f1408d81388daf0024141806d044a028c27083290dcd012602486d68dc31c6437046eb80961baa38dc3850a191c661c2837a8e2f085438ac4d50d3116b631285ac8e270d9c34847118cee16d2387c65709e11bf60a386fd06ed1c2e34481910d19168e21786270c56162c2c285b50b461c2a386c1fd057a1a322b9c6ff06f50af625c84ce85730ae415e822489a700040a384d30ae51c2e0898179047204ca384c20903fa083c345868d0d12075c0ec81bf037a05fc0c08225001209a40c8804f0361186632d861881fb03f420884328e0f183c33b85fc8e0b0b0c25c81f28e071a44380c36b09a90e9e1d3846e8dff13d412886c50a1a141c1d085350a9e12ce25986ec8de71bcc0a386fd8c32134e32d85a8896f12dc26946fb86d61a4237cc5d50439103e355800081fb10dc219837f081e03f430bc3770b36199430b46f78cca175237ac4b509621122031c0630d111bce1da83b906ed1bc631985f305a10e8e28383a30a1d17ce2c485f28ddf18c421946b78ada185c1bb462f8c5e1adc29846ed895e1122375c05500111ba62c486328dcf0de420246e58c9e1932371c695096e1a62118c2310a651b8609c813d00520472318c6310c5d053e33185a2827f053c343813f01e602140b345c58b12171236fc4fd0a191b7633b86748db719bc336405780ae1a4236cc64d0c9e18b236bc05300111b562a2854708be13c2369c25104a604f4368c05d0d110b8e17183188d9f088411182808d9b0a74365c1d10d150b0e16082c287ef0fdc1bd46c986d20f4418b4121821e03cc09086c7826e1a12362c4dd0a0d155e2a785570a460b0e16182248d87137429d46c181ea03e41e446ad85be0b6c1e4c0010d5a0dda1e0c3c107920dea35fc0d701a60022260c0c501b605dc2108694897b12f42608448857f0afc34646bd8c521aee337860a8d73036c07545b18b621ade31886708d6b0d6c21784150d291ace26886988d6318e4221457d800215f42bd46af886a10dc20a83ed0d2a0d4434946ad8c361aae322857684df153c34e426384c609bc11246a989621a322d7c66f0b5d1a9e2da86770c4d13ee25c869c878f143c28684e109f60892135c27704d608921dfc3bf078e0dea154c2a90ac60b42352c3d108791a8e05381bf03a9065634481950d191a86108820b0d3f1a24345818303b1) (q (ReplayFast.packedGroup 6 0x2d434541d18a2e08720e2c27304ce0892082c275020a04f20d4c5890b9d069e1598173819210840bc407980f20cca08cc173043904261f5855b0865030e0de82b703d901be013807f001101a6132806e802713541b3836d002601a434481190186038613e868e8187083c341401380260e34061827f0389030e00983f909aa0d9c1b683f50186075434386830d2602541ab869506f20fdc34d8385071a00e407080c901ca165c2c385f103521a3c1508109038a09dc13581a703a20b440fe855d0d1a1c1434e41d1854a0abc1a7868c83530b5c0d4826305aa0a240e843418b12169a173c1430282024a0f9c11503e5046608c8012851f186c1bb406380c61a12124c3e7028a058a122c24908dd0756002824482d7144c28a825280270f04009868703aa1a441be8379007210f41b6835706c21a0c34a8693012a10e4206816a84f30ac42a340c380220914061426d892e09a616e833c848b001c03241f386ee186c32281110aee00020f7c34906d60d2a0b5c0c90852133c24e84b308960dfa070c02701c101f60f9868c80cf15ac0004013802600a61ab84d4802700a41bc8013071210e421485050a96133a009c013005201f2009c1d5002602fc008806707260b9c22a816b02960a3c0e941d985aa1a3a0b7c26d04f20892041c5890b31004e0098685020e05ba009c013010613541b3811f00d207bc0d481d883df00a40e2c3c10a1d05a602d80510011052610f8223048a06440e4413983de1a32084c2510a1d020e05a81c48027019c01480270012005c009807d87820e5a033c0ab00ce01f41b68169071210f203ec0ab00ce01f4003800503aa0192040c17902ee0444269407d820e05a2033c0ab0292019c112810902dd019e0558083068201f40e281390102001c002806504d2019a09cc0ab010604e41a0c361068104e6055807d038a04e4040c3bf010107561b386a48273001c002802900ca019c1e5810702720e5c12582e7030606b20e2c36d01d902060038005005202041cb8107087a0d9c1b68064810302ac21e8007000a0d9c1b682e700ce060c04081d480d715e40e2402980520e540b7406980d6000c034408b8886022c0004313819210841bf4029870e0e4400880ab016a0024015802d00520e041d981cf06250ece1c08029002202ac004802d004e00ac05a8683070e0e441d9868d05ae07f434743b383de12d4258844908a60c4e0d68312874308dc0c44381805200440558009005a02d41c38391062606a41ca816b03a60a3c135437f81ca16542c5860f06960d24177836b85da0c9a1a7c1bd03d50c4e0358367062500a600880ab00120e541c3804f00520e540b5814b046a0a3c271818903a5063e0c7821d0b86199c2eb4029827204f401483338022002202cc04f00b20022193c31d063e094e1bb844304a6186a167c5550d390b2e042809704e3076434541f188c6117418641c58c6e110a094c2ed069501be138822480470c7419086ac801b1a5c347800d00461a4c037868f001a1a14042870880df01bc09441738bbe0ddc2c0861e80df0b3c0378695069e1c5a080c4bb020104de2ed821c8257138429d4129842a1a6200fc69b003e1a72080c34f09a1008e00680950d0e008c079808502dd024e0f8821c803f143428784f709c20892006c68f0d2e1a0c00f8137001a1a642b4808500de1a5407481ff01b61a32006c25f0d1204a409581230456094434b813f001a167c34981b1036613541b5835b0d221a5420a806f0ac60b2c34e8175038a16d4345858b013e17f431381010d6901be20a812b024608ac09f800d012610d4037863302e60a9e2c485bc838b060c26784690dd9056e00085810afd04de341868f003e097c34486eb00da04ac091802304561a5c09f800d010a04dc34c856902b61a4c049869506a20c9c1a0415b8d1e1a5c0118683003e04dc34c856904be1a24375806d0256048c115813f001a0214049869501aa07140ad809f0dae1a2c34e81ff0d1a13140df81ef034a0742049c415086a189c2c585b502ea05cc04980cf03e1094e3228636826f097c34480610d221bac094812b024608ac34b813f0b3e1a4c26a835b0d2a105409b815b0d6a189c2c584cf0b6a0e0c0ba4137882a04fc00680f3010a1a1c09b85b50b1617f4313842f02030e041f0833302020c242cd82ed0d6d070635184b1096a070211cc5870c0507c600086ab0bb504de0b4807d010203b41ad8695082a05cc0ba80d1054a0e0c02ec1f10d19007e347801f0d06084434480f304a21a1402e8085027a04dc1d280e9036200bc20440ff8aa21a72045c57b0c4a18e200fc6990d06008c347801f0471017e1e784df0a1d007e34c868304a21a5c09f800d010a07140ad808b013e1a2c02f801f0d1206c426781b308d2060c2438448803f1a0c34c808b02b608ac09f800d04a61c0434884cf003e135202fc6850456017c02e86910d12133c26a8253003f0d6c34a841507060a9c00f80010b6a15ac2c5856d0c4e166c35a837f01fd0e0e15982af078d0d1e2dd82c98c9e184a153c35b0d2a105406782f102ee16d42dd858b0b0e189c30986b5068e0c741d942398b3e1a4a0ebc6630c010716079808501f705bc343409384720a9c10e40238d1e008c049821501f506460f981f1032206f411240fd800216142fb40fb8256048c1ef8697027e) (ReplayFast.packedGroup 6 0x12f613581b2896b145429843ab8cde17321c6c3ab07010b961e9850e802f005c1724353836600ac0cf4279871a0dea057c3530e29029605280af001108d62568278843f10ac13a4185835e08cc0d8407b832a06b2032c21f046a019410a821103fe05fc138827d01620b1400481930355019625a8235043e06140bf827103a601ec25e81b3035a019423344bd843e08d40c2817f04e2074c03d81fd058a06ca032c01100b2064c03244bb86da1c520c2c1f7043e06140e980a3057a088421383c0830b061425bc16f04e912d611a821f096a12dc25cc20f095d12de0bf84b304e201ec0e944b5842a0844030817f036512ce08f81b2846b087c119827703a607dc051823504420f0425944658c9e18f423244b384ee07dc10882bc88ff18a4316866f0c9e182c326848d099a11fc19d446781620b140048193035d087e10f820304ed0f061e083be843f082c0fa821e8747199c2eb821c8743064c004421f843e109c28383a304ea0af4233834285ff0804109826583b20b5c15b826283ab1a54132868c838b071434741058d0e1a140828688834306841d040138d321a2c009869682df1a6437a868c82d305bc342411f8d2205a434440e3823e038c17f81d488571a74259869881871a3434780c30d1500a634c869500521a5a0a4c68b02921a22034c68500d21a3a02cc68500b21a22029c68b00a61a220e0c6830d121a6434581c10d19045e345868d0d32045c34441918d161a340c88688825704ac34d438387061a62162c6830dd61a22024c68300921a12006c42b058a0032080c6990d1a1a54080869280bf1a6c02f868489631a5434186b90d190af634c868d057a1a72257c6990e061a0a145c28b0d35126e34c870d0d390b8e34982e30d210ae634782b90d39121e34c869d096e1a5223ec1a1023e0b14367432988560ca429386e688d31a6425a868c88c71aa434c445d8d3a12bc34c443d8d36148434e443b89e61a7221cc4dd0d3507ae0f5868c885313dc34e442789c21a6a081c68502061a1a083c685020e1a1a212c6950d1a131434e44238a9a1a72206c69d0a461a6a13bc2770d1109fe344827f0d0909ce139868e81c3038434243d58d220f543424187830e1a2a0c1c68b03061a220c2c1850d1506b60d68688835f06bc34441ab83561a220bfc68902fe1a2a0c0c68b03021a220d8c1b10d11098e34482630d1d09ae135868888171a14368868284f71a2413d868e85ef0bdc34842f985f21a42026c691009a1a0a027c685009e1a22069c68d01a61a0a06bc68d01ae1a0a06cc69501b21a0a06ac69501aa1a0a06fc69501be1a3206ec68d01ba1a52204c4df0d350f3e1e7868485eb1a4417a869481b71a5434680db0d05101e371869c880b1a5434c84bb0d19100e34e868d09721a62200c4390d2d0f161e2868487a71a5c1e98684879b0f3434843d18d220f4434b43d78856047c17f83d6817f1a1c34980bf0d1502de3438693016e1a0a073c0e70d05073e0e7868a81571a2c0558686814f1a2c0538682815f1a1c0578682814b1a1c052868286ab1a4434183550d290ff634c86b50d050da634b869106d21a0a1fdc6970e261a621fcc6af0d050d4e34c869106a61a521abc6990d2e0d5c34a436d8d321a5c1b6868286b31a5c34a83590d050fde34c86fb0d050d6e34c868306b61a521fac68d0d7e1a0a1a1c53d09fd0bee17f82fa85fb0d0c17e43cb8d3a12f434643c78a4e139a0f6c1ed0d190f0629e852483cb1a6c34e85570d19059e0b3868682db05b434340a381461a2a0edc1e50d19071e0e3868a837f1a2c0df868c8387070c34541c983b607221dfc5370d3507a60f4868c83c3078434641e383c61a320efc1df0d1906960d2868883271a340c98688833b06840ce419f83b6067a0cdc19b0d1906660cc8688832f065c34442c38d3a0b0c3464281823e0b140d08280837b1a340de868a85831a74160868c83cf079c34642b78d1a0adc34742bb8d1e0aec34642bf8d1e0afc34e434d869a1a52172c32905fe0b92188c3110d210ece34184c10d1906ce0d98688827b04f4342413b82761a1218ac3150d210c6618c8690862f0c5c34843978d221a0c364869683a7074c34543958a761a6a1b8c5390d350dbe361869a85af0b5c34742d385a61a3a0e5c42b06860ca426482ff06dd062621580e306520bfc1a1837080a31a44028868880c31a4434180610d11015e02b868280b71a4402d868880c7018c34840558d120154341404b8d06012c344406581c6047c17f8064829b06840c440c1829a072c07180c081d303a434140ef81de1a0a174c32905d104360a6810c8217047c08540bb8d1602ec34340b5816a1a1a05cc6930d0602e434540bd8d1602f434940b18d0602c43454391868614f421440ed81da1a0a075c0eb0d0503c6078868286a31a4c34183510d2902b634980ad0d1502a634980a90d0502ce34980b30d050d7e348868306be1a4a1b1c6930d2e0d8c341435d8d321a441ae869286c31a4c34c83610d2d0d9634c868306ca1a4a1c6c69b08021a1a1c3c6870d360fec34b43818d360fdc34b433f867e1a4a1bfc14d065210ac203436b8d3a108c34a436788560d0c212434f868610ac29e8426866710f434b42d588761a5a13ec68d0d061a8c3454275899e1a62133c527029a0ca42054265897e130c22440b58d06))) (q (ReplayFast.packedGroup 6 0x1b521c2c70b03610d3e15d81d884af095c25f42f185be0c3a059c1bf03a500de236803705f901de03b80b2852f050c14b42b9805a062438a41bb837609d215bc2750366060c215428d812607160ec82d704f60adc0e24279893a12b41ad86b281e314441df40938b0e00b41c684af045a03c420a8385085e18cc15383410c5a07641c482f1054a0b5c128827b038a04cc2ba83650506044c0498136821f125c247844281e3161c15c822d095e00b41c6810f0ab6135425681d9054a034420a83bd071210cc2d186330c5a189c15382c90dba05dc208834b0692153c07882ef06420c7429c410f89aa0ae4256834f01a2076420a856f05ae09e4128827b038a0384022828d077a0efc21785030a0218cc3168341059204cc1a5810f075d0e361ef83eb0add0e26257804502910bc616482f0870b0ef42c34297852e058a16ac16305aa0592178c2f1019e15fa049c0930196103a116c35b0e2908a611682290a650b5611582e684cf0f4c016836d0666099c1e98385071a0b52199c36d06650afe05384f2847f1b1c09d8389078a0dea083c107079e04f20f8c2af01a205da0ddc417082a101a059c483064a02cc0dd418f857e0b4a012c13303e208fc012818e86cf0f342048504867f060c0e9408f811e1482044c0890282058a167c2cf07520d9a02fc05f067e0dea1d4c2cf075203fa213c0f70d82103c28e813687df0f1c28743dd809a15a21d3c51907b90ad625a862c8233145c28a811881e30ad4078436f85da0edc18641e5882a10ca0cdc409084e10e41b7837b044a11240f2819b074d0dbe1ff842906f6139411243618872115a1aec1790222024a19fc3c50a110a2627c8594840b144c25385468393144c298418d8a26151a000c001031900b601683610e29034e150846e8063017401881ec815b037c27b402d86ba00b415e827501a60814016842b08ba07e40c1827103a602b40e4828903fa040613d82d2805b09d42c88205005a05bc231871508720dbc1e0833f008706f40b8402d84ea164c069820f040a1644021802d07de034c2c985910202104c2b184330c66020c04280c901c9010e06980410086165c13f80bd022d165e020804304fe13d22c9c4d50b23034c0fe80d30b0b07e40a4420581a608142c2458b8872087a1b2c25d06c916261b7821e8b0f038416b458581a608240a44583879e0dea2c0c25b09a10d4e222850d0a1e114c214835282430594168817904a20482016c17104e2130c05181bd02fe060c01644c38342130c004402d805a08922bfc579069501660048059030206ca2bdc183043d0e9609e86c7074a04722bcc49d04e912d611c830c800300042e14099813214821f4c0f907d205921f1c3e3096914e60a384f10a7216a2171c2e307e903c628b854680af03c4076805707e915de065814102ed0f9e1f384b48aeb03d401f81348ae70504360436581ee04d200ac01501e1036613f81b281a70d9438a4015802a09c2060c0f101da034c16240b38aa21722003c003000e03041a880d9009603ba054c0b3015200222b8c4e30cbe13c22b7c1d906e20b5c14681c4812705dc0bc81410286044c04940d581b2035400445198afa056c358851906ed0dae1bd8409072909be1ff836b04dd15b623a847100d515ae07680f101b203542b4c0570011046e1de811b0999155e07680f101aa0b1205ec0ad017a0022233c0a708cd15562f485d28aa717a42e544e38c4a138a2a8c6250c0d153631285fa8a9718942fc453d8c4a164a29dc6450b8d087632d821c8a73196c32c45378cb61702293c6670a4d00063338000848717d412145358bea16ca1cfc663073d1216337848487bb19bc1ee42878cde0a1a242c6410909110e31d84428a4f18d422143dd8c460f721cfc621073d0dde30f8376850f179c14342438bc2090a10ec5d9043900062b78000805b001c01643fd87fa0db2292c2a106dd126e10a849a8973084425c4411822a10440bc45238072039227cc67709f1148607a816489ff0bc418644fd8712042a27dc133026a044c08880f701ea024a011c33b00460cf227cc6750a910ebe17583ae89ef037400444f5809e064c0d840fd81fa0b82279c0b10011139e05380d501d9138e30e837689c314442a344df81de03b405382c4897f044c099406985ae12fc03442b783f20ada26ec71500820fea045c33b067a0c7c19082dd05be022a25fc2b703b107460898111022a00042b785770cce191432b85db03a21b521abc357097d13560ec82b7038a0b5a15cc1d9057209cc16b44d3863a0c8437e43d187a20c62268c5dd0439133e07b80f909b5132633286f8824300e409040678cca019a263c32506ee1864302438587a60cca1bfc38506fd0d761ae871487df0fac1f780be88df02fc0b842bb856e0aea17fc21505fd0aee15d822483d7101413a41cf814605c205dc0bb030201e400440bb84e202ae05580bb001101e60558244804f07b40f5816f03061b2c0d7802700f1052613d82d68067019416b402d832605bc224802d004e00cc0d8824708dd00b609c8149005a073c0d644c581461122261c0ad048b06fc0b841a1817a06660c08270832f114c0d0402d84e205c40bf8181030606f405181bf044a0024224870b036201bc016824480fb065c0cc8009038e1122037c1ed00de01f2260c49708a214ca25fc4050d65) (q (ReplayFast.packedGroup 6 0x120a0e1c26b044a06c4126850a81bf037c0c981b1035e09ac0c181bd03aa04e20dac26b003d01361d883bd06aa01341de80af032e0ef40da82bf033f0d5410881ff033d013602682f4836b06740d4c3bd015d068e15684d0833f0184258419d8416065e16b827304f60a340fd834e80eb0d141a5807506450626377867e806f06c401b8314830f104c084417d813a02342be417b87720ed427140d5849a11ac0cf404980920d5427380b107ba0354077413583f60522094c31d08320d2208fc41d0251045e24083db04a5038e240851e81b30c7419083c88127126424a802c805305ec29b8604802310e42874001805212ec014822d00d20044049825b082a0abc06c83bd000210d414c86f081b300a42574001816a0abc20a80d104b600b410c83bd01b207dc319862d06820a9c0d485f3059204ec1688111045e04d413a803f02e212740da834b069207741778321000103660168437086a0f7c1f584130b1101a6002802989ee0042012c27f000a00b438a8275043e101c0c181ad02da0d4c0c483d28023047c01282750e2a0db41fd816f030600a4008826b037a074a008c16f0306045c0d981ad01c600441d040298e2a0db40b7818301b200a42018421093a03241e9806904fe0e0c08b850d010a13a414480e481b300e426e80d8823f047c012c025041e135208fc025005a1c5413a816f080a060c0c4817d023e076c0e9417d83c6074a08fc027035e06fc08f416d84fe14220b4c183005a14cc26b845705b20b2c19e4025804a09d40b781830382119c16286cb037a12f2081c2a309e503ce2ac81c881c30a7c1c640d3894a09e203cc29f01a5017e2ad83e280930d542b54035853608c2018c2dd08ee0c3a012c71506da09d4201828d0ac6001438a83f7008a00d4128836d00620ef401683ed045a09d42018413085e18cc1a080a906ca189c36e862d047217cc2e286290db611a40b7849d08fa009402f8505009210e202fc41309d2091c2a78541068608941568511073204641454025808a094405483bd0aea0d941f6844b0a060dfc1ca852505a20aa4156802506e6132432a85bf09b605f429981a308e6043a018c03504a208b438a836d04ea100c2098463000a0fdc1de804509aa00c42b1847d086a18cc1a08135026603cc02f850507820fdc1b6840308260ef42b184350c4e1b7431985f3093a01e41eb837d0706153c1688547073a090414d811880f302d4194802c80bf02d40b7845304e100d613a816f0e2a08b400280350a0e114c21c805f016a09c202fc3f706da0ef420184130ab600b41f5842d0c6617cc024c0930706097c15082d0806b08b4002803189d20db42018413093a0fdc1de84d50ac610d431386dd0706153a002c005009200c4081822d0b0e00d438a836d082a017c11f8078806b00d40fb858680bb06fc02e4015894a0052018c005009205a40e180a702e100be0f6803108760672002c02f02d2038413382b5006a0d441168415005a001415981870666065c1ef83ed06e202d40b641978866189c0fb86dd037a074c0cb8275077e12741254005805e0384133800500690cce01683eb086618cc2f9825106660b4415080b486a3158c2b3840d0b160efa199c1f700850ad625d8267805e01fc070424b8a22105c2a3411d88720efa017c103023a161c1168415005e017e2b1856700bd00be08e802f047f161c01a8275047e07dc201423f8b0e09d41c1849d005a0fb421986270dba152427485210a1904ee15780d102f1047601783d3027604f40818333071e099a081c58700ff084401a402f816a03a403f802f047d01fe03f81030a7101fe05a80e9001201fc0a64035881609fc0d8823f006a092c08e83ad078909a62488268815b05940b183d90ae5005624e84a3015a04e2003c02d000e15a40168007040e0d4400a80ec816f0ad421a40a9877603e409a401581aa0d4400a400786a202dc2b78557000e02a205bc351016e155a2b7c3510add160e06d80ee849f11d4127457f817203aa2b7c0b90aad0f660a283d902c515a610380b88aa705d40a88130888b0dcc335442781ea109a194c32901f50fbe06d80e8849f11c43584107881603a2082c27f020e041409d850d075a093c1a1844507dd14e6290813c831f09ec0c743e187c20c7419d44a9863e12a41a443c5878a1432063c28d096900ee063803b01c914861e285828a13018c0d944f98a26150a27bc1fd0b0911e6293863f08f113ce1f984990a6113961f98164897f12fc0fe828c897f080425ac3fb0e29129e170833688f7045427843918a4e18fc23d429186f20e420bbc145083605da03ec04302e206c403e822483370f2c0cd416d852205b2245c69f0795019e0e78448808f019c2c680468907060c224412d822204b2237c11102f111b611c85ba8373110c2a981b888bb1c1c18544478cf2151a214c29305321342204c21500590f3e15d806e879b02540168201012a00b410a83cd04c9072624581c8835706040d581e183c21b2a1e6c095042600b207fc42901fd0ebe21c8504862f0fac24c833c85eb0bd418b43a58ac60a320b3c3eb0ab610da0a5c28d000b07dc15e4003820600140018049014a0e940b382230295061e14681f7041e080c0588271030e12da1d4c113022a0e8c387438d8542053605a81708147111c05181cf03a602c40a643898cc2) (ReplayFast.packedGroup 6 0x1a7c10f40c3800e0b7416d8252802f005c003406f87ba01ba02dc0c304c606c40d6805b02fe0f3a05fc2490b620f9a03ec347069100b60c9819505f9001e003802d03f601f40a440b980c20e5a03ec02d03fe001e26a802d0416001c204835f0172015a03ac62f086d01be06b80ee80570d2408f8116800f001c0b58148800f00b4105840902d600b405c81ff000e01940154007805a07fc204816b000e01bc05c848b04ee02fa037c16b081202e401681ff091601bc029822e80df02e41fa80550355001e037802d0aca07fc2048005000e05ac03a807900f9039e23a856d037204dc0a18517050e111a03ec0b9023901d62048007084200b425182b30aca18cc31686270be60b2436e82d10a8e095412d851709a20e8c2a8865700e901be01681ff0812001405c816b000e0b1c08e806f0842128c14d82950542159403c86330c5a189c15386e50dba15242a385130a2a14a429584cd08e215b41d485ab078605e406581468057010c135822500561c2c0d68181008609ac12282c500f902fe117819907e901e620a801f086901d62048007005a0acc25184210a92151c289851502e601d2037c2a100f2068426180bf01ce06f40c9848b058601bc0284189807a13fa0bdc191088505ce17682ef09e105ae0168211005a05a60fd84d48273145c09b412b846e114c1e3411d86c6030206ac16302ca09242b940bd893e1284035407f834a04e2034c38106d500ae0c181b3035a09c401580bc809f15ec15b850d035a013c06a4025823a009403f82090ace096c095806880b313d402c412b823a085403fc11d004a159c1f5825b000a024c11486710c62082c2198415082e0d6c2434025823a096c012812b00fd05361fa81068257047410a8025823a096412d84bb041201a42ae8025057900260c08008823b161c12e814881ff11a413a40ad8a8e117c2a24095807e0bc2013c04300a1007e0cb801f042a009a026c2b10a9d00be0fe84b6804f00bc0cb801f004e07f413a811d02dd00be0cb804d003e00bc2b184130a2207f401383b104ea12740b78439075e0e5427483df03121502017c01f0936065a00fc3bd095e06740138095032e0ec4056814d005e007c07f843d02560ebc0cd8504825710ec280812a81ff04741e5828b058603fc112402f844611f40de82c1002214341e5802e829b02b40138095009a0ef41d88061038e06d4161840d037a0cfc1e582ce815b0ef425781ff032d02560cb8095005a07fc04a80ad005a0ef41af819704220882056c095033a00b204ac3bd095e065c15983b507720ef40cb804d004e08440ff820b00ca01840288095037a128c20985630086053404282bf07da08fc21982510c5218cc31686270d7617cc37286dd067a0f8419d82d1099a15240bd831f089e017a04ac1bd0946104c2b1848d0922010c0a682bf07da006c11f843304a218cc31686270be60b2436e82d10a92017c2a684e3063a0d1423082f280bf1ac4276842880a308941358384804f0ef40cb84b9077a02b4016804d032e0ee41da83b1004e08240fa806107ee0c6416c805108061aca028c29f01260fac2b381870c5218cc35d86db054e0c5c19a8531010a027c28b80eb09a60acc1d94027815a0ef40cb802703fa12ba013c0ad005a0fac02683bd032e159c1dc83b5076207b40f286290c66189c15385f30dba0af4209805f057a1b6c35d85af005a152c2718515063a077424b8027052a0a6c16385470a8a12ac1d481a6804f08c4016852f09ae025405d819300a208fc0e18251037a0b441528026812b023c04a84a680bf013405682bd0826065c2b381e50c4e1b7431985f3054e07b4016805f091e125c35884ab02e60acc2a3854905a2145c276858080bf02b415e8197009a159c0f286330be60a9c31486db03da00b41f583b9076a05cc298853300be05a428b837708b206440b582d109b2068a0b9c29505360b1c268811302e505a60cb804d0ace02b40f286290db61aec0f6802d07d605a42628232847f064c02881b08467013405682bd0826065c2b381e50c5a0b2431985f30c521b6c35d81ed005a0fac1dc83b502d214c402f816f0892144428b8377019212240c8831b05a214fc1a4423184ee05fc05984b283cb00b41f581e483db0ef41fb8220815b065c1de80ad07d6085410881ff04160d7c110419184b609541b940e7817e014a056c19701ce0ef410a821103fe082c03081c7015a0a8414a829b058e02d40f682c303221a841e541ed832e159c02684150866189c36e8633054e08c41dc83b50946153c28a811904820f0c0bc80730de502b60cb8215042207fc10583b1077a07b424985670462039c0268415086618a436d85af00c2071c29984d7038606f40a683b501d2021415f801b0159039e1de8197042a08440ff820b044201840734231832e01341de83b1042a08441058061038e08c2073c3f501ce07860c081e1035d08c610a821103fe082c0f6849300c2159c20a84330c521b6c296853109ae0a840e181bd029908be16181908443137c1fa80b1018107b6030835f05c615fa0d4c29505360dca026c197009a08540d441dd8d760cec19a81dd0d761b6c19a84510a59077604882e083ab1a7c0ea412b887a1034224801f0a0a091c135828107fe04ac119837b0716115a0e4c18306c1071e110817f097905c60b88271038e)))) (q (q (ReplayFast.packedGroup 6 0x23e00883f880ab004402a405b802203a2020c011016100be00880ea801300440218009000a0104017805b04be005402580ba810f144c28b817a80b7010c10880110946108400280430566047400a82c500da013c16885eb0be21c4436e86e50a9208142a384cd049e15b428a851708e216b432e814702ea044c23d404f80220b140df80e0802b004405a80e903c20fd2004c011000a010c15982a1005e084400a84a3009e095412d808700b6002403682c4810f128c210819b023a133432486510c961b6c15381d70a6215dc28b84d101060dbc08c823307760c3a041c03f00af00f42be400984a2010c108805b036206cc03681930011013e00884a30842066c02182a1000a0acc08e82d10bda17ac2f785f10b5e1b6c388814f0dca03cc2998577099a15b423884750ca6110c26781650136056c01e812c802b0044017804f008608441ac84b100720b1402a806d037e015c0378649010600540d2827c8107047402d84cc80df0044002804304b6066c150811d0d761b6c1f380f30a6214cc28b81910c12195419281ab03ca018e11984da80b70044002804304b609540cd82a1023a016c33c86db01e614c42b6813880b7004423a8471000a010c12d825503360a84159811d00b6106c20f80630322145c0a185430a6215c433980f90a6a0582031c661088613c427c405b88e2010c15082b3031a039a02bc0110336010c15080050566047416885ed0bde17c435d86db029e1b941f380f30a6202a428b84fb076e131c14781ab0ada079405e84cc809f0044021811d05660a8410880a7057e0b140c980590946013c16882510361013e00884210336010c15082b3000a17b42f585af0d761b7402b804f09d6152202cc011057e029c16280de8083004405a804080af00440cd8085057e006c06a402f80220da401780a700de0afa027c011010a0afc00d808a8087065c00884bb026a1352020c01101b60d64076402f80220da402b401d8022036c1ac84de802f001c2a385490a2e08f4130401384920d12008c1c50412071410782ff003a010c15c801704fe0bfc1e98011009e0af2008c2ff002e09fc1e9850d09d20b9402180c9038a0acc27b842100b206fc008802f010a0f34365812b00260412017c1c50aba09d424e816f0a92060c34081010365005e17f801709ee0af200bc2ff09ee005c0178274802f13dc00e804100860bfc0318275093a05bc02d844b0306072412281af06fa005a031c1c50086032400e804101ca165417f855d000215e40e2855d05661084064871102f21b742c7801d0a8e0d2c2a48517008f0bbc1d4404385fe13dc0f5403380660aea017c09702de060c123402581860c3a00ec01d0936023a00ec025003a0e94086401d808e018c00e81f9057900760178063003a13dc04b808504ea073c021824702de114c1e040638426011e27b801d012e021434f84b7042a0992017c047097e00bc15e80478402084c0178215031d00be27b82ff018e083c00e8097010a00bc13f806300b206c40ca8170805f0bfc00e84b5015e061c31386dd0c6617cc1538413018e024404382b3034e0744003829b05a1007607b801c8023004425b401d803a0bfc06381fd005e082438b82750392115402d8311035d00de1188344803b03dc17f80c703fa007417f82bc803b0bfc06381fd05fe043407e81870c4e1b7431985f3054e020c31486bb082600dc06381c301920acc0d380e50412007401c80ab00a20a0c02380bb047e094413f82d10822044c29481a90711011e12e819d0332002c0f68081008d043617f84b481fb0bfc0574037806e03de107808f804a031a01dc31b03bd00de07e8093004a031c106803b07aa09fc031816d027a05fc0c0810d072602bc1bc803680770a840cd801f086e18a431985af010617cc047826902c600ec07b82e70556095416840fd804a03f42c381fd041a0af409080ae81fb00940cd80c70542083400f84370c5218cc2d786bb0db6020c047816307d20674126803b028203f2106c3fb0e2d0406041852281bb113c1c8402584020854109820d004a040202ec0dd00b909b62898515064906161bc816a8157061402981930155078e00f813283bf10dc35e819883b706d40d686b0824306e41e68413086618a435d819903da067431985f3054e020c2d780c90566069c072801d0242002c023829906b9074e0c181af00b7078c19f4025857605fc0e981df03b6016a003c025000d09a6272800682fb05f40034267862e001a0c3c187000d04a60948006812b025400340318062001a131c269000d036606c800684bb0f8400342598952001a081c103000d059e0b3800684a709b400341098212001a087c10f000d008e01180068117022c003424d8982001a125c47f000d072e0e5800684930c9c00341ef83de001a123c2cb000d09161898006812f025c0034241865e001a11bc3f1000d08ce16d800684630cb400342298656001a112c331000d088618e8006843f0f94003408d811a001a0f6c321000d021e043800683cb0b7400341dd863e001a04ec09d000d026e04d80068123024400341c785be001a04fc09f000d070e1f5800683730fb400341b58922001a0d6c48d000d06ae19a800683470cdc00341a18672001a0cec33d000d066e1f9800683330cec00341738d5a001a0b5c2e9000d0476249800681df) (q (ReplayFast.packedGroup 6 0x1b942a480110a8d0066011801c8023108425180450022133400c802b05de0d141a58221044a08c406786c102c900ae0d681b50946108402281db0a4e020c32b80a909e2138c10c821b007d00661b784eb0106076a008c421094611d4238802d015200ac06780110aea04cc08a851880230e6c18181170689003e003801d04ca00240738061003200441e882d105d601442f58223037a163c19f834b001e0314017402982fe02bc029402189a208742718669046608dc07181aa80270074251800704ca0024166806500521084002802305260a6400981b5035a132c0348399008a00f41dd802100be138c10f8145044200fc2db85bb0d760b240948345019e0bbc18081a301360e9a01fc221028a1084022808302ee05d406783a90afa0bbc0e3845d0689008621085490d0219ec33e81d7059201041778465068a0d2c010822901b200fc18540418a4e01ac0f785c3026e033c0c58113048500f6210804505320a4c01e804100be1522022c1ed0aee032c03e4041810613ec2d28239031202542be403d8d0219ec1a082a703ae15d42bb8189081e04dc08985528047001405a8387002a03ec02a810b09fa0a4420040138842128c14982990026133432486510c8e192c35d8341054e163c36e81d70aee152401e839b0776010421f83a9004605e2020c29905261084020844105de017c1a2822109c501061d481ef004705d4067815702aa008a01ec421031215d42be8429022613bc01e401385320a4c21084a3000e11d423880130a92151c1d48045008200f602485b70b721aec0a78133026200f40ae8159004501260bc8175019e055c0a88155004604c41a0860c808b0e6c1838303077609241a286110c2a1aec15381a102aa05d2020c299052610841ba82ed09de10a410e866901c60d1430a8341054e15d4099857700ad004e23884750d0219f41a082a7059215dc01684fb01520c0c1db8012805b0c14041834503ba093a014c00704ca0194073806100220f440288223037a0cfc007802f0d96005e0c080c6801f03e402082f705f205ac1a1836680130a9415981d8800f00a40048203009e011400780490826070c016800900520a7c04981090c5218cc31386bb0db60a9c2f986dd0a620b4428b8007002e0984255823b02f20314067808b010a03da022c009012600a414f802d001e01240e1801f00ea145420981090c521b6c29986330be60a9c35d85af0a2e0acc16880070322095432a84d1008a018c046809d02fa033c04040638386099c12980628093012407e40458126070c299809f008a0934133404f856600a2016c0490185006603080e704a200441e881b103661154016801903090126004820b00530124014828c809303f4014c0290291011604f84cf02c900d606583488063071c2be400f81d6003c014c2070011003e0078149001207d410580d500920302007c0450292002404f81c30062024c20b80bf03ea042431485af07561aec36d816501120a5c1338199020600d4007824d00ee09b401481cc8093040402580a4808b052400481f502920d5c10580088063002414f814880130014004801f0086070c1598417086218cc3168627068217cc11c86dd009e0814024825f05a212e40228257006206a4221847305de02da024c009009e070c002801f0086105c21886270dba18b416486330be60a9c159804900da0b4412d80710122034409d8235095a013428b806e80e3001402180090386007c20b84310c6617cc15982d104b6095431386dd0ba215541d1851700ea02b4087406d8012013c0e18005003e010c20b84310c4e1b7431682c90c660a9c14d829500da034409d84ad009a01be1a58461075101b615080e1037e06f406480ab00a1013e075804980120474002801f0086059c31686e50092128c26684130c4e1b7431486db03860acc2a3804f0a661134036404f800a002400f804302ce189c36e80490946104c15985470a2e047431686e5099a152422d8205042218cc1a086290d76070c14d806f059a0ea406e83c3026204fc0ce40498086084402480b5000a002400f804302ce18b411c86330be618a436d86bb023a070c159804f00ea03cc168851704aa096c08384d1026e14f42b6811b012a02f40f28263035601c404b404f808607fc024804f01be02ea037c043052a0a6c00484170566001400f81670c4e1b7431686e50c660a9c1a0811d038613342a48547059a11c423a83a90a261ac40f183c302f201cc0414049800a002400f804302ce18b437286290db604740e182a100ea14cc10880490826128c266844d056601b631386dd0c6617cc002804305a2152422d80868093010c004800503fe016405382a1003e059c31985f30c520acc168805b009201bc03680c8801303f400481ff0085002600480fc8023004405c41078022067a082c011029901260088048820300442c140fd802212ea07cc011057d0016008800481ef004408340ed80220fba051c0110145000e008800281c3004407040d38022034a075c0110459030600880c081d3004426f40d78022035a05ac0110169012e008804a80c3004403040a580220292073c01106d10396008835481b700441fb40d580220d6a064c0110589031e00883f48187004425740b180220ff2057c01108cd029e00880da814300440e0409780220282048c011042d) (ReplayFast.packedGroup 5 0x4ec026823506960a140234017801603f2009c0c3001705240ff8002801303342374003802e002413f800309ea029408240098016004c00480790c4e1b7414682b30016001c0048013082609d424e816f0a8e10e40784017802e0024005828d0566004c20981b9013e0a7421986290c66189c2d782a70be61b7414b816505a208ac00c8261047a15e42a74019853a027c0b2822b0132095401e835c802f002c13a80a102de03240e9401383d6002e005820b04f60b4c10580070065002e004800b016a004c34f81cf0892065400c81cb002e012c05d4017835e005c0174019801602d40148061004d002e00c8009000a007c26a81b9086e18cc2f982b30022072c030800b0052014416881bd04a20cfc0d8823f032a03e4033401181d2030406b80f880171354030802900a206f4005805b002e1b32005c00709aa0a64149801909460024002801f037210dc31386dd08260acc2a385490c5a0b2400786e50c660d0431486bb010a03e400d823f04a213ec00e84cd049606d402f857d001603d40d181310022044c222401d886e18a435d845b0996077c0ce81dd01b9006602c801381da03240df80a703aa01fc05940118442038a004c0fd0012082c132400f83da00d2004c0fd000e007425180050026099400480650842003c00c80450022095412d8021036a06b426580230cf619f401681d70592050c09b84d100d6020c177830b04520d12011c1ad0946108402280070a92151c01182ef004a050c01581750b6e16ec2d782c9068a089411881628057049c0918125061a17fc2fe85af0b1e00dc0b0402588420dcc268866b0a3e088401f83470689008e0d681b503b601ac041865d026e13c40a1811506de11b40ba40218946001c2108045000a008c26686490ca2191c32585af0d760a9c2c786dd03ae15242a3802505de13ac1a2834b0442033c010842702860584120815e804b108401581430a3a146c0ba8115024e0494012402b86e61344330808306de13c2011c25109461084022800508ea11c401184e90a1a0ec401885470cf200b40a1802a806311c423a803109e2195c1d1851b0a4d00c623884750946108402282ed022a010414181430a3601440ba824f007216ec1648239023e0c240678030808304541768045026e1344035808303ba0d1430886150b5e0d04153812f02f205d407a8153027e00f606782d48047108402280070a9219e433d86bb004600b40a28143004200aa016c681054e19e42d78175024605840af821f046e026c0f9402b826e14ec03581b703ba1212011c2ed076e04541cf40118842128c16885ed0bd617bc2f885af0e22163c36e814f03ae))) (q (ReplayFast.packedGroup 4 0x1c009826b058210340de833f0d960f2c1678058800700540e1801f0006010c15781ff0e2a03ac0dd80db01620344319862d054e0b2411c800908220964005c275002a000400f849d085604a41a5800f089605cc17786b108f2020c1874003800e002c000818f00020af400080150ace0a8400f8011011e18a436d81c3023a14cc26b85310a2218cc2f983410b5e001c00b80e5014e109402c822f04de03b411382770072012c064807b00ba0bec15282d10a0e09542118003069a003401d4017802a000415081c30ace007c008808f0c521b6c08e85310a22001c0e58061035e02bc02d81e903ce0b3a00ac0fd0086084407e804303fe010c10580168017002c00a4017800e02bc1384013800e06cc005c0b30191001e0008181030605fc06383cb045d000e097816502c2044404d82e68003000c00085630abe0a32001c001000603f426a81fb00020524001c56101f9000600980010016005c001842100260acc000800700f2080c10881f700ca189c36e80ff0146112413a8439093a13841df401781fa004c10880008027000400981690519004e26a800103f603f2005c2030009000e0018001042203aa001c0eb02d20006001814903ea0014009800b0292000c00b8417003e10d4319862d0c4e0a9c16486dd01d6000406980d103e2) (q (ReplayFast.packedGroup 2 0x10c001820b0009000e0048015000e0a340fa80028013000415e80078006081c0a4820b0007005400080030296010c10880038292001c00181ff01d5001e0008003000e02d40ff80ee800f005420a800301a20abc00f81b9085e18cc31682a7059208e4004841104b207fc38a800b01b5000e00180150002) (ReplayFast.packedGroup 0 0x43000607d400080070579000e0018004800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok691977 : (runProg 5 (evenMask 217) (s691977,get4 s691977 0) p691977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h15 h16 h24 h40 h60 h80 h94 h109 h116 h118 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s691977 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u24 Z1211 24),Z2374,Z3654⟩,⟨(R u65 Z237 65),Z1441,(R u49 Z2698 49),Z3886⟩,⟨(R Z484 u9 9),Z1820,(R u124 Z3082 124),(R Z484 u9 9)⟩,⟨Z921,(R u41 Z2124 41),Z3328,Z921⟩⟩,⟨⟨(R u1 Z100 1),(R u89 Z1273 89),(R u15 Z2402 15),Z3719⟩,⟨Z268,Z1516,Z2792,Z268⟩,⟨Z567,Z1875,Z3133,Z567⟩,⟨Z989,(R u105 Z2197 105),Z3424,Z989⟩⟩,⟨⟨Z159,(R u25 Z1357 25),(R u49 Z2495 49),Z3803⟩,⟨Z294,Z1594,Z2831,Z294⟩,⟨(R u15 Z620 15),(R Z1974 u118 118),Z3232,(R u15 Z620 15)⟩,⟨Z1072,(R u124 Z2255 124),Z3491,Z1072⟩⟩,⟨⟨Z186,(R Z1418 u60 60),(R u49 Z2589 49),Z3857⟩,⟨(R Z348 u79 79),(R Z1736 u33 33),(R u124 Z2985 124),(R Z348 u79 79)⟩,⟨(R Z694 u16 16),Z2070,Z3273,(R Z694 u16 16)⟩,⟨Z1186,Z2331,Z3579,Z1186⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u24 Z1215 24),(R Z2378 u109 109),Z3670⟩,⟨Z255,(R u89 Z1484 89),(R Z2731 u118 118),Z3901⟩,⟨Z504,(R Z1840 u40 40),(R (R u124 Z3101 124) u128 128),Z504⟩,⟨(R Z933 u81 81),(R u105 Z2147 105),Z3339,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u25 Z1289 25),(R (R Z2434 u79 79) u109 109),Z3759⟩,⟨Z277,Z1557,Z2803,Z277⟩,⟨Z579,Z1924,Z3167,Z579⟩,⟨Z1029,(R u105 Z2208 105),Z3445,Z1029⟩⟩,⟨⟨Z172,(R u89 Z1380 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3827⟩,⟨(R u15 Z309 15),(R u24 Z1611 24),Z2840,(R u15 Z309 15)⟩,⟨Z652,(R Z2001 u40 40),Z3236,Z652⟩,⟨(R Z1094 u81 81),(R u124 Z2261 124),Z3524,(R Z1094 u81 81)⟩⟩,⟨⟨Z192,Z1428,(R u113 Z2614 113),Z3869⟩,⟨(R (R Z400 u80 80) u88 88),(R Z1763 u97 97),Z2999,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z719 u80 80),Z2074,Z3284,(R Z719 u80 80)⟩,⟨Z1193,Z2342,Z3613,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u24 Z1219 24),(R u15 Z2389 15),Z3682⟩,⟨Z260,(R u89 Z1492 89),Z2746,Z3907⟩,⟨(R u15 Z517 15),Z1857,Z3105,(R u15 Z517 15)⟩,⟨Z967,(R u105 Z2151 105),Z3375,Z967⟩⟩,⟨⟨(R u65 Z126 65),(R u25 Z1298 25),(R Z2458 u16 16),Z3763⟩,⟨Z285,Z1562,Z2817,Z285⟩,⟨(R Z588 u16 16),Z1934,Z3182,(R Z588 u16 16)⟩,⟨(R (R Z1040 u88 88) u116 116),Z2223,Z3456,(R (R Z1040 u88 88) u116 116)⟩⟩,⟨⟨Z177,Z1394,(R u49 Z2530 49),Z3832⟩,⟨(R u15 Z320 15),(R Z1629 u16 16),(R (R (R Z2890 u88 88) u118 118) u128 128),(R u15 Z320 15)⟩,⟨Z677,Z2060,(R Z3259 u128 128),Z677⟩,⟨(R (R Z1142 u88 88) u94 94),(R u124 Z2266 124),Z3546,(R (R Z1142 u88 88) u94 94)⟩⟩,⟨⟨(R u1 Z201 1),Z1432,Z2634,Z3878⟩,⟨(R (R Z405 u80 80) u88 88),Z1772,(R (R Z3023 u57 57) u60 60),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R u15 Z745 15) u16 16),Z2078,Z3320,(R (R u15 Z745 15) u16 16)⟩,⟨(R Z1198 u88 88),Z2347,Z3617,(R Z1198 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u25 Z1256 25),(R u15 Z2397 15),Z3701⟩,⟨Z264,Z1512,Z2754,Z3911⟩,⟨Z547,(R Z1870 u116 116),Z3119,Z547⟩,⟨Z971,Z2170,Z3399,Z971⟩⟩,⟨⟨Z141,(R u25 Z1342 25),(R (R Z2484 u80 80) u128 128),Z3773⟩,⟨Z289,Z1583,Z2822,Z289⟩,⟨(R Z614 u80 80),(R Z1947 u40 40),(R (R (R Z3208 u94 94) u118 118) u128 128),(R Z614 u80 80)⟩,⟨(R Z1065 u17 17),Z2236,Z3463,(R Z1065 u17 17)⟩⟩,⟨⟨Z181,Z1405,Z2575,Z3853⟩,⟨Z333,Z1712,Z2964,Z333⟩,⟨Z688,Z2065,Z3266,Z688⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R u41 Z2282 41),Z3557,(R (R (R Z1147 u88 88) u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z1436 124),(R Z2650 u60 60),Z3882⟩,⟨Z472,Z1801,(R u124 Z3033 124),Z472⟩,⟨(R (R u15 Z749 15) u16 16),(R u105 Z2101 105),Z3324,(R (R u15 Z749 15) u16 16)⟩,⟨(R u24 Z1207 24),Z2368,Z3639,(R u24 Z1207 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u24 Z1212 24),Z2375,Z3656⟩,⟨(R u65 Z238 65),Z1447,(R u49 Z2700 49),Z3893⟩,⟨Z496,Z1826,(R u124 Z3094 124),Z496⟩,⟨Z922,(R u41 Z2126 41),Z3331,Z922⟩⟩,⟨⟨(R u1 Z101 1),(R u89 Z1277 89),Z2425,Z3735⟩,⟨Z269,Z1520,Z2795,Z269⟩,⟨Z568,(R Z1896 u33 33),Z3135,Z568⟩,⟨Z1013,(R u105 Z2199 105),Z3434,Z1013⟩⟩,⟨⟨Z160,Z1366,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3817⟩,⟨Z295,Z1597,Z2832,Z295⟩,⟨(R u15 Z621 15),Z1977,Z3233,(R u15 Z621 15)⟩,⟨Z1076,(R u124 Z2257 124),Z3500,Z1076⟩⟩,⟨⟨Z187,Z1425,(R u49 Z2591 49),Z3861⟩,⟨Z353,Z1751,(R u124 Z2986 124),Z353⟩,⟨(R Z695 u16 16),Z2071,Z3274,(R Z695 u16 16)⟩,⟨Z1187,Z2332,Z3581,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u24 Z1216 24),(R Z2380 u109 109),Z3672⟩,⟨Z256,(R u89 Z1485 89),Z2736,Z3902⟩,⟨(R Z509 u73 73),(R Z1841 u40 40),(R u124 (R Z3102 u116 116) 124),(R Z509 u73 73)⟩,⟨(R Z959 u17 17),(R u105 Z2148 105),Z3341,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u25 Z1291 25),Z2435,Z3760⟩,⟨Z281,(R u15 Z1559 15),Z2804,Z281⟩,⟨Z581,Z1930,Z3168,Z581⟩,⟨(R Z1036 u88 88),(R u105 Z2209 105),Z3446,(R Z1036 u88 88)⟩⟩,⟨⟨Z173,(R u89 Z1381 89),Z2522,Z3828⟩,⟨(R u15 Z315 15),Z1613,(R u24 Z2853 24),(R u15 Z315 15)⟩,⟨(R (R (R Z670 u73 73) u79 79) u109 109),(R Z2002 u40 40),Z3254,(R (R (R Z670 u73 73) u79 79) u109 109)⟩,⟨Z1095,Z2262,Z3525,Z1095⟩⟩,⟨⟨Z193,(R u124 Z1429 124),(R u113 Z2616 113),Z3872⟩,⟨(R Z402 u88 88),Z1765,Z3016,(R Z402 u88 88)⟩,⟨(R (R Z720 u80 80) u94 94),Z2075,Z3317,(R (R Z720 u80 80) u94 94)⟩,⟨(R Z1195 u88 88),Z2343,Z3614,(R Z1195 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u24 Z1220 24),Z2390,Z3684⟩,⟨Z261,Z1503,Z2748,Z3908⟩,⟨(R u15 Z518 15),(R Z1865 u116 116),Z3107,(R u15 Z518 15)⟩,⟨Z968,(R u105 Z2152 105),Z3378,Z968⟩⟩,⟨⟨(R u65 Z127 65),(R u89 Z1316 89),(R (R Z2459 u16 16) u40 40),Z3764⟩,⟨Z286,(R u15 Z1563 15),Z2818,Z286⟩,⟨(R Z590 u16 16),Z1942,Z3184,(R Z590 u16 16)⟩,⟨(R (R Z1041 u88 88) u116 116),Z2228,Z3458,(R (R Z1041 u88 88) u116 116)⟩⟩,⟨⟨Z178,Z1399,(R u113 Z2557 113),Z3847⟩,⟨Z329,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128),Z329⟩,⟨Z678,Z2062,(R Z3260 u128 128),Z678⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R u124 Z2268 124),Z3551,(R (R (R Z1143 u88 88) u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z205 1),(R u124 Z1433 124),Z2638,Z3879⟩,⟨Z459,(R Z1789 u33 33),(R u124 Z3030 124),Z459⟩,⟨(R (R u15 Z746 15) u16 16),(R u41 Z2085 41),Z3321,(R (R u15 Z746 15) u16 16)⟩,⟨(R Z1199 u88 88),Z2349,Z3619,(R Z1199 u88 88)⟩⟩⟩,⟨⟨⟨Z88,(R u25 Z1261 25),(R u15 Z2398 15),Z3703⟩,⟨Z265,Z1513,Z2757,Z3915⟩,⟨Z548,Z1871,Z3120,Z548⟩,⟨Z980,(R u41 Z2173 41),Z3412,Z980⟩⟩,⟨⟨Z146,(R u25 Z1344 25),(R (R Z2486 u80 80) u128 128),Z3774⟩,⟨Z290,Z1584,Z2823,Z290⟩,⟨(R Z616 u80 80),(R Z1948 u40 40),(R (R (R Z3210 u94 94) u118 118) u128 128),(R Z616 u80 80)⟩,⟨(R Z1068 u17 17),Z2238,Z3464,(R Z1068 u17 17)⟩⟩,⟨⟨Z183,Z1406,(R u49 Z2577 49),Z3854⟩,⟨Z336,Z1723,(R (R Z2970 u57 57) u60 60),Z336⟩,⟨Z689,Z2066,Z3267,Z689⟩,⟨Z1148,(R u41 Z2293 41),Z3559,Z1148⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z1438 124),(R Z2652 u60 60),Z3883⟩,⟨(R Z480 u9 9),(R Z1815 u97 97),(R u124 Z3034 124),(R Z480 u9 9)⟩,⟨(R Z907 u17 17),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3325,(R Z907 u17 17)⟩,⟨(R u24 Z1208 24),Z2371,Z3649,(R u24 Z1208 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u24 Z1213 24),(R Z2376 u109 109),Z3665⟩,⟨Z247,(R u25 Z1466 25),Z2705,Z3896⟩,⟨Z497,Z1828,(R (R u124 (R Z3099 u116 116) 124) u128 128),Z497⟩,⟨Z927,(R u105 Z2144 105),Z3333,Z927⟩⟩,⟨⟨(R u1 Z102 1),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R Z2430 u79 79) u109 109),Z3756⟩,⟨Z275,Z1553,Z2796,Z275⟩,⟨Z573,(R Z1897 u33 33),(R (R Z3157 u109 109) u121 121),Z573⟩,⟨Z1018,(R u105 Z2200 105),Z3436,Z1018⟩⟩,⟨⟨Z161,(R u89 Z1368 89),(R u113 Z2506 113),Z3823⟩,⟨Z300,Z1606,Z2833,Z300⟩,⟨(R u15 Z622 15),(R Z1998 u40 40),Z3234,(R u15 Z622 15)⟩,⟨Z1077,(R u124 Z2259 124),Z3515,Z1077⟩⟩,⟨⟨Z189,Z1426,Z2600,Z3866⟩,⟨(R (R Z375 u16 16) u40 40),(R Z1760 u97 97),(R u124 Z2988 124),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z697 u16 16),Z2072,Z3279,(R Z697 u16 16)⟩,⟨Z1189,Z2338,Z3582,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u24 Z1217 24),Z2382,Z3679⟩,⟨Z257,(R u89 Z1486 89),Z2737,Z3903⟩,⟨(R Z510 u73 73),(R Z1843 u40 40),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z510 u73 73)⟩,⟨(R Z960 u17 17),(R u105 Z2149 105),Z3351,(R Z960 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R u25 Z1292 25),(R Z2456 u40 40),Z3761⟩,⟨Z283,Z1560,Z2807,Z283⟩,⟨(R Z586 u16 16),Z1932,Z3179,(R Z586 u16 16)⟩,⟨(R (R Z1037 u88 88) u116 116),(R u105 Z2212 105),Z3447,(R (R Z1037 u88 88) u116 116)⟩⟩,⟨⟨Z174,(R u89 Z1382 89),(R u49 Z2524 49),Z3829⟩,⟨(R u15 Z317 15),(R u24 Z1617 24),(R Z2861 u40 40),(R u15 Z317 15)⟩,⟨Z671,Z2029,Z3256,Z671⟩,⟨Z1120,(R u124 Z2263 124),Z3528,Z1120⟩⟩,⟨⟨Z194,(R u124 Z1430 124),(R u113 Z2617 113),Z3874⟩,⟨(R (R Z403 u80 80) u88 88),Z1770,Z3017,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z721 u80 80) u94 94),Z2076,Z3318,(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1196 u88 88),Z2344,Z3615,(R Z1196 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u24 Z1221 24),(R u15 Z2391 15),Z3688⟩,⟨Z262,Z1504,Z2749,Z3909⟩,⟨(R u15 Z519 15),(R Z1868 u116 116),Z3108,(R u15 Z519 15)⟩,⟨Z969,(R u105 Z2153 105),Z3392,Z969⟩⟩,⟨⟨(R u65 Z128 65),(R u89 Z1318 89),(R (R Z2460 u16 16) u40 40),Z3767⟩,⟨Z287,Z1568,Z2820,Z287⟩,⟨(R Z591 u16 16),(R Z1945 u40 40),Z3190,(R Z591 u16 16)⟩,⟨Z1042,Z2230,Z3460,Z1042⟩⟩,⟨⟨Z179,Z1400,(R u113 Z2558 113),Z3849⟩,⟨Z330,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z2892 u88 88) u116 116) u118 118) u128 128),Z330⟩,⟨Z679,Z2063,(R Z3261 u128 128),Z679⟩,⟨(R (R Z1144 u88 88) u118 118),(R u124 Z2269 124),Z3553,(R (R Z1144 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z207 1),Z1434,Z2640,Z3880⟩,⟨Z470,Z1798,(R u124 Z3031 124),Z470⟩,⟨(R (R u15 Z747 15) u16 16),(R u41 Z2090 41),Z3322,(R (R u15 Z747 15) u16 16)⟩,⟨(R u24 Z1203 24),Z2366,Z3620,(R u24 Z1203 24)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u15 Z2400 15),Z3704⟩,⟨Z266,Z1514,Z2787,Z3916⟩,⟨(R (R Z564 u73 73) u79 79),Z1873,Z3121,(R (R Z564 u73 73) u79 79)⟩,⟨(R Z986 u81 81),(R u41 Z2186 41),Z3413,(R Z986 u81 81)⟩⟩,⟨⟨Z150,(R u25 Z1345 25),(R (R Z2487 u80 80) u128 128),Z3789⟩,⟨Z292,Z1586,Z2828,Z292⟩,⟨(R Z617 u80 80),(R Z1950 u40 40),Z3211,(R Z617 u80 80)⟩,⟨Z1070,Z2241,Z3467,Z1070⟩⟩,⟨⟨Z184,Z1408,(R u49 Z2579 49),Z3855⟩,⟨Z342,Z1724,(R u124 Z2983 124),Z342⟩,⟨Z690,Z2068,Z3268,Z690⟩,⟨Z1174,Z2300,Z3560,Z1174⟩⟩,⟨⟨(R u65 Z231 65),(R u124 Z1439 124),(R u49 Z2686 49),Z3884⟩,⟨(R Z481 u9 9),(R Z1817 u97 97),(R u124 Z3035 124),(R Z481 u9 9)⟩,⟨(R Z908 u17 17),Z2117,Z3326,(R Z908 u17 17)⟩,⟨(R u24 Z1209 24),Z2372,Z3652,(R u24 Z1209 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u24 Z1214 24),(R Z2377 u109 109),Z3668⟩,⟨Z251,Z1471,(R u113 Z2720 113),Z3897⟩,⟨Z498,Z1832,(R (R u124 (R Z3100 u116 116) 124) u128 128),Z498⟩,⟨Z928,(R u105 Z2146 105),Z3335,Z928⟩⟩,⟨⟨(R u65 Z115 65),Z1288,(R (R Z2432 u79 79) u109 109),Z3758⟩,⟨Z276,(R u15 Z1556 15),Z2801,Z276⟩,⟨Z575,Z1901,Z3158,Z575⟩,⟨Z1023,(R u105 Z2207 105),Z3439,Z1023⟩⟩,⟨⟨Z165,(R u89 Z1371 89),(R u113 Z2507 113),Z3826⟩,⟨(R u15 Z305 15),(R u24 Z1608 24),Z2839,(R u15 Z305 15)⟩,⟨(R Z643 u9 9),(R Z1999 u40 40),Z3235,(R Z643 u9 9)⟩,⟨Z1078,Z2260,Z3522,Z1078⟩⟩,⟨⟨Z190,(R u124 Z1427 124),(R u113 Z2612 113),Z3868⟩,⟨Z383,(R Z1761 u97 97),(R Z2997 u121 121),Z383⟩,⟨(R (R Z718 u80 80) u94 94),Z2073,Z3280,(R (R Z718 u80 80) u94 94)⟩,⟨Z1191,Z2339,Z3591,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u24 Z1218 24),(R u15 Z2386 15),Z3680⟩,⟨Z258,(R u89 Z1490 89),Z2742,Z3904⟩,⟨Z512,(R Z1844 u40 40),(R (R u124 (R Z3104 u116 116) 124) u128 128),Z512⟩,⟨(R Z962 u17 17),(R u105 Z2150 105),Z3372,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z125 65),(R u25 Z1294 25),(R (R Z2457 u16 16) u40 40),Z3762⟩,⟨Z284,(R u15 Z1561 15),Z2815,Z284⟩,⟨(R Z587 u16 16),Z1933,Z3181,(R Z587 u16 16)⟩,⟨(R (R Z1038 u88 88) u116 116),Z2221,Z3452,(R (R Z1038 u88 88) u116 116)⟩⟩,⟨⟨Z175,(R u89 Z1383 89),(R u49 Z2525 49),Z3830⟩,⟨(R u15 Z318 15),(R u24 Z1624 24),(R (R (R (R Z2888 u88 88) u116 116) u118 118) u128 128),(R u15 Z318 15)⟩,⟨Z676,Z2059,(R Z3258 u128 128),Z676⟩,⟨Z1127,(R u124 Z2265 124),Z3543,Z1127⟩⟩,⟨⟨(R u1 Z195 1),Z1431,(R Z2626 u116 116),Z3875⟩,⟨(R (R Z404 u80 80) u88 88),Z1771,Z3018,(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z723 u80 80) u94 94),Z2077,Z3319,(R (R Z723 u80 80) u94 94)⟩,⟨(R Z1197 u88 88),Z2345,Z3616,(R Z1197 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u24 Z1224 24),(R u15 Z2392 15),Z3697⟩,⟨Z263,Z1508,Z2751,Z3910⟩,⟨(R Z536 u9 9),(R Z1869 u116 116),Z3109,(R Z536 u9 9)⟩,⟨Z970,Z2169,Z3395,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u89 Z1323 89),(R (R Z2461 u16 16) u40 40),Z3771⟩,⟨Z288,Z1581,Z2821,Z288⟩,⟨(R Z612 u80 80),(R Z1946 u40 40),(R (R (R Z3206 u94 94) u118 118) u128 128),(R Z612 u80 80)⟩,⟨(R Z1063 u17 17),Z2232,Z3462,(R Z1063 u17 17)⟩⟩,⟨⟨Z180,Z1402,(R (R Z2574 u116 116) u118 118),Z3852⟩,⟨Z332,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z2946,Z332⟩,⟨Z681,Z2064,(R Z3262 u128 128),Z681⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z2271,Z3555,(R (R (R Z1145 u88 88) u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R u124 Z1435 124),Z2644,Z3881⟩,⟨Z471,Z1800,(R u124 Z3032 124),Z471⟩,⟨(R (R u15 Z748 15) u16 16),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3323,(R (R u15 Z748 15) u16 16)⟩,⟨(R u24 Z1206 24),Z2367,Z3632,(R u24 Z1206 24)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u89 Z1272 89),(R u15 Z2401 15),Z3706⟩,⟨Z267,Z1515,Z2789,Z267⟩,⟨Z565,Z1874,(R Z3130 u57 57),Z565⟩,⟨(R Z988 u81 81),Z2195,Z3415,(R Z988 u81 81)⟩⟩,⟨⟨Z156,(R u25 Z1355 25),(R u49 Z2490 49),Z3794⟩,⟨Z293,Z1588,Z2829,Z293⟩,⟨Z618,Z1965,Z3226,Z618⟩,⟨Z1071,Z2254,Z3488,Z1071⟩⟩,⟨⟨Z185,Z1411,(R u49 Z2586 49),Z3856⟩,⟨Z345,Z1725,(R u124 Z2984 124),Z345⟩,⟨(R Z692 u16 16),Z2069,Z3272,(R Z692 u16 16)⟩,⟨Z1185,Z2329,Z3561,Z1185⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1440 124),(R u49 Z2693 49),Z3885⟩,⟨(R Z483 u9 9),Z1818,(R Z3051 u121 121),(R Z483 u9 9)⟩,⟨Z920,(R u41 Z2121 41),Z3327,Z920⟩,⟨(R u24 Z1210 24),Z2373,Z3653,(R u24 Z1210 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p691977 ok691977)
