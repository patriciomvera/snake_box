import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (lf 10551960982613777399822) (lf 58829174317131) (lf 15772246187)) (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (lf 57727112224777) (lf 114912724066449) (lf 1974480)) (node (node (lf 112710479126669) (lf 2064508) (lf 112710479126669) (lf 112710479126669)) (lf 1499317) (lf 53332555767837) (lf 68727732019293)) (node (lf 46731190509573) (lf 69823216705567) (lf 7315693637) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (lf 1843353) (lf 12249124504285601153092) (lf 59930162339885)) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747488267) (lf 7852433477) (lf 69827109511271)) (node (lf 43432789811215) (lf 4228325431) (lf 139103053652125) (lf 14093884496544902529118)) (node (lf 86871620378758) (lf 11953940565911115702276) (lf 7449927751) (lf 3326235))) (node (node (node (lf 4764852231) (lf 3408207) (lf 4764852231) (lf 4764852231)) (lf 125905424130181) (lf 52232104534031) (lf 69826438291535)) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (lf 11068532857727317475340) (lf 66526426882121) (lf 139654554501302)) (node (lf 113811198713999) (lf 66524279136281) (lf 140202833862863) (lf 3260675)) (node (lf 14563877015) (lf 12027736550504854519879) (lf 66527500754985) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 8781650092566125297862) (lf 140203773452495)) (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 11142328850567594852366) (lf 136903761928345) (lf 16712122612)) (node (lf 149534722342924) (lf 16845856939) (lf 15101272273) (lf 3490055)) (node (lf 1279072873654419468) (lf 12101532526851584983048) (lf 7449976939) (lf 3359023)))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 1106053) (lf 1106053)) (lf 14966579343) (lf 1486246156383649867) (lf 62129722712109)) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (lf 10920940888539839889416) (lf 132505178546321) (lf 68727597867061)) (node (lf 112711552835717) (lf 3825639461) (lf 68725718556749) (lf 1711436586065756252)) (node (lf 10182981059645553156100) (lf 69823216607263) (lf 6778560549) (lf 3227927))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 100344827939107644646129676) (lf 69826572574827)) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (lf 10994736881380318601226) (lf 5973401671) (lf 69826975162455)) (node (lf 25840603750407) (lf 4228309015) (lf 53332690001951) (lf 14093884494345342271550)) (node (lf 13745439023113) (lf 125357748953220) (lf 6912794663) (lf 3473693))) (node (node (node (lf 79187223900077411688054791) (lf 3162451) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1368103) (lf 12322848423038629232654) (lf 140203907735787)) (node (node (lf 13624500363) (lf 3244411) (lf 13624500363) (lf 13624500363)) (lf 11611234469) (lf 66526963769429) (lf 66528440295513)) (node (lf 96217938911367) (lf 66524279021593) (lf 17114587295) (lf 3326211)) (node (lf 32437673631771) (lf 127007486189767) (lf 62129454227497) (lf 3457321))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 40133852209159) (lf 40133852209159)) (lf 127004935774343) (lf 8781650092566125265038) (lf 9372026984762366017742)) (node (node (lf 42333143932933) (lf 1245208) (lf 42333143932933) (lf 42333143932933)) (lf 131403384971431) (lf 1827037) (lf 2056315)) (node (lf 9731956873) (lf 16980074669) (lf 876647) (lf 3178765)) (node (lf 14832345237) (lf 119310502125765) (lf 8255299691) (lf 3506479)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 1302673) (lf 129206509478091) (lf 68727060930661)) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 11342758052) (lf 712789) (lf 13724918087123332661300)) (node (lf 1171471) (lf 7852171301) (lf 12839492374438441811996) (lf 16980599029)) (node (lf 17044108140551) (lf 55530505183301) (lf 15369543845) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 990906280989769924) (lf 62129856897103)) (node (node (lf 5033287691) (lf 3309943) (lf 5033287691) (lf 5033287691)) (lf 1053944578930204810) (lf 6376054807) (lf 13798705064517816729654)) (node (lf 81605370723245044522893318) (lf 7986405399) (lf 69825364418639) (lf 140204511707358)) (node (lf 48929945346057) (lf 56630151028807) (lf 16040911015) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3293523) (lf 13355786375) (lf 13355786375)) (lf 30239321546759) (lf 114912858300559) (lf 132507192058063)) (node (node (lf 24740152582155) (lf 3416479) (lf 24740152582155) (lf 24740152582155)) (lf 95119165653132) (lf 66526426865689) (lf 66528305946681)) (node (lf 6420178585566483398790) (lf 8254906427) (lf 1585320401457348696) (lf 3424517)) (node (lf 15944730714125) (lf 126457663250566) (lf 66528037642313) (lf 3260715))) (node (node (node (lf 40133315338245) (lf 3490145) (lf 40133315338245) (lf 40133315338245)) (lf 1384489) (lf 114912858316945) (lf 1657386792662171752)) (node (node (lf 81000834017453136196747268) (lf 1409068) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 130853629149350) (lf 1827019) (lf 1702428837122228282)) (node (lf 936828446616682632) (lf 1417373) (lf 1925351) (lf 3244303)) (node (lf 52228882915343) (lf 119311039013001) (lf 8255266859) (lf 3227955)))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (lf 15100780697) (lf 1679437) (lf 68727060930605)) (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 5973385237) (lf 138555110105268)) (node (lf 17043571204103) (lf 2007221) (lf 16980353229) (lf 69827243729007)) (node (lf 47830836371463) (lf 46734412128261) (lf 7986815079) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1543577607) (lf 1543577607)) (lf 99517413531813) (lf 990904631520952460) (lf 62129856700463)) (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 59926403964941) (lf 1777753) (lf 136905775440055)) (node (lf 87420906365063) (lf 16577388695) (lf 12913288357932668993614) (lf 3195139)) (node (lf 10330573011789929414664) (lf 56629748359175) (lf 66528037642343) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3473749) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 122609439694991) (lf 132507191861423)) (node (node (lf 42334217674763) (lf 3359103) (lf 42334217674763) (lf 42334217674763)) (lf 61026049777679) (lf 66526426767385) (lf 113643491687329514818043960)) (node (lf 1187857) (lf 11585104751532957843482) (lf 193520556818520) (lf 3547567)) (node (lf 1279038238836817932) (lf 57729259986953) (lf 108807751488355205487820840) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 40133852274697) (lf 40133852274697)) (lf 31338833174537) (lf 132506252353743) (lf 202317723713640)) (node (node (lf 112710479093899) (lf 1687630) (lf 112710479093899) (lf 112710479093899)) (lf 450613) (lf 1126021967398912154) (lf 140204713140411)) (node (lf 46731190542357) (lf 16979959965) (lf 7852597349) (lf 3457297)) (node (lf 52231030431767) (lf 972888033719779464) (lf 16040943819) (lf 3473717))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 90117) (lf 90117)) (lf 10551960982613777367054) (lf 43435877294091) (lf 1126030764498567338)) (node (node (lf 92918464454791) (lf 3424613) (lf 92918464454791) (lf 92918464454791)) (lf 57728185999369) (lf 132506252353741) (lf 2007157)) (node (node (lf 112711552868493) (lf 2080894) (lf 112711552868493) (lf 112711552868493)) (lf 1532087) (lf 68725987057741) (lf 68727329366109)) (node (lf 46732801187861) (lf 34638307647519) (lf 7315693605) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (lf 1843345) (lf 12249052438445024641036) (lf 68726792233005)) (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 5704818709) (lf 69827109511255)) (node (lf 43433863553039) (lf 3825655847) (lf 1826911) (lf 14093884496544902529086)) (node (lf 100066162573463) (lf 125907840344261) (lf 7449927719) (lf 3375389))) (node (node (node (lf 2617434119) (lf 3457359) (lf 2617434119) (lf 2617434119)) (lf 125905692565637) (lf 61028197556239) (lf 69826438291503)) (node (node (lf 11476787339) (lf 3162491) (lf 11476787339) (lf 11476787339)) (lf 1351139264859291660) (lf 48934106505241) (lf 2039929)) (node (lf 96217938911371) (lf 31339638497305) (lf 123710025097375) (lf 3285391)) (node (lf 14563877001) (lf 12027736546106405347334) (lf 57731273269289) (lf 3326247))) (node (node (node (lf 22541129293831) (lf 3244381) (lf 22541129293831) (lf 22541129293831)) (lf 127005338443943) (lf 8191291231262545068174) (lf 140203773452463)) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (lf 11142328850567594819598) (lf 123159866572952) (lf 136905708437720)) (node (lf 149534722342920) (lf 1532077) (lf 1013431976714764496) (lf 3178761)) (node (lf 1286293) (lf 12101532535098123534344) (lf 8255283307) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3326271) (lf 1138821) (lf 1138821)) (lf 999886538786652302) (lf 1486246156249423882) (lf 68726792478797)) (node (node (lf 110512261111943) (lf 3457387) (lf 110512261111943) (lf 110512261111943)) (lf 10920940896786378440712) (lf 132506252353681) (lf 66528305913909)) (node (lf 112711552966797) (lf 3825639445) (lf 51132995575837) (lf 1711436586065690716)) (node (lf 98966516727957) (lf 11732696719070832541742) (lf 107598678076773038304034852) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (lf 24741763391493) (lf 12249124504285601103884) (lf 62129856929871)) (node (node (lf 5033271307) (lf 3211639) (lf 5033271307) (lf 5033271307)) (lf 102816082665643) (lf 7986683991) (lf 69826975162423)) (node (lf 43432789794823) (lf 7986470967) (lf 69825498701903) (lf 1148555360443678942)) (node (lf 31337759301653) (lf 125358017388676) (lf 108203214782563847118569510) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3195219) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 12322920480632667160590) (lf 132507192090831)) (node (node (lf 7453250302387237781643) (lf 3277179) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 95119232770189) (lf 53332287332377) (lf 66528440295481)) (node (lf 113810124955783) (lf 11511308765289750364200) (lf 140202699514015) (lf 3350935)) (node (lf 1270046982634954762) (lf 113812943986823) (lf 66527500738633) (lf 3506473))) (node (node (node (lf 40134925950983) (lf 3408225) (lf 40134925950983) (lf 40134925950983)) (lf 127005338427527) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 42334217674757) (lf 1277980) (lf 42334217674757) (lf 42334217674757)) (lf 131403384971407) (lf 1810635) (lf 69827377979499)) (node (lf 14026940559) (lf 1482925) (lf 194620672491620) (lf 3244301)) (node (lf 1302559) (lf 110514274869385) (lf 7449960523) (lf 3522863)))) (node (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (lf 15100797073) (lf 113813212455051) (lf 62129722662989)) (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (lf 92919873962120) (lf 22683500628) (lf 13724936101521842143284)) (node (lf 17043571204107) (lf 7852171285) (lf 12839492372788570325020) (lf 16980549853)) (node (lf 30238650343447) (lf 42336097181701) (lf 134155788124324) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275589) (lf 8117504253868195217548) (lf 62129856897071)) (node (node (lf 2885902347) (lf 3342711) (lf 2885902347) (lf 2885902347)) (lf 1053944579064422538) (lf 5839052823) (lf 13798732086115580952630)) (node (lf 87420906365067) (lf 93696104730989123407757334) (lf 52232641437727) (lf 140204243271902)) (node (lf 31337759285257) (lf 43435608825863) (lf 16577781959) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3342675) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 131405666967751) (lf 132507192058031)) (node (node (lf 42332338626571) (lf 3473789) (lf 42332338626571) (lf 42332338626571)) (lf 1433647) (lf 66526963769417) (lf 13872496543863466164312)) (node (lf 7600770206283894702214) (lf 3959775259) (lf 1585320401457348696) (lf 3482023)) (node (lf 51129237069845) (lf 1646665) (lf 66528037642281) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3514795) (lf 22541666164741) (lf 22541666164741)) (lf 31338833174565) (lf 123709085573321) (lf 1657386792662171752)) (node (node (lf 95117487743115) (lf 1425454) (lf 95117487743115) (lf 95117487743115)) (lf 130853629149326) (lf 2056415) (lf 1702429936633856058)) (node (lf 1220629) (lf 2072749) (lf 15705358564) (lf 3375377)) (node (lf 52231030431771) (lf 972891882211819716) (lf 7181262891) (lf 3277107)))) (node (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (lf 1286289) (lf 59929625469003) (lf 62129722466349)) (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 6241820741) (lf 136355885383860)) (node (lf 25839664226311) (lf 12148056213) (lf 14832738461) (lf 69827243728959)) (node (lf 47832447049751) (lf 55530505150469) (lf 7047274567) (lf 3244315))) (node (node (node (lf 2617319431) (lf 3490125) (lf 2617319431) (lf 2617319431)) (lf 95119098552453) (lf 990906280989720716) (lf 69826438324303)) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (lf 59926403915789) (lf 53332287348809) (lf 140204310323383)) (node (lf 96216999387271) (lf 135252212498582) (lf 12913288357382309134366) (lf 3219847)) (node (lf 10330573028832560988180) (lf 56630687948871) (lf 62129454243913) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (lf 10847144912192706764806) (lf 131405532717199) (lf 140203773485263)) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (lf 11142112669538808283150) (lf 103972048106303450790821912) (lf 13872496543862660726840)) (node (lf 1224988445433233416) (lf 1532075) (lf 193520556802136) (lf 3358983)) (node (lf 10478164980977407000588) (lf 57730333745221) (lf 108807456308923179341512744) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (lf 57728185999399) (lf 132505178595473) (lf 202317723697256)) (node (node (lf 112711552835723) (lf 1835104) (lf 112711552835723) (lf 112711552835723)) (lf 483381) (lf 1810525) (lf 17114816747)) (node (lf 46730922074117) (lf 1135009372759752860) (lf 7047258181) (lf 3490065)) (node (lf 10551816850382935736334) (lf 972891882211819656) (lf 16040943787) (lf 3506485))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (lf 10671579279) (lf 58829040082955) (lf 68727060930667)) (node (node (lf 110510650499207) (lf 3457383) (lf 110510650499207) (lf 110510650499207)) (lf 10920724715757726105608) (lf 132505178579089) (lf 68727597867109)) (node (lf 95118293049477) (lf 12483739828) (lf 53332555702301) (lf 14020088513050675347548)) (node (lf 46732801122309) (lf 69823216672815) (lf 7852564549) (lf 3326229))) (node (node (node (lf 78582687194285503361908741) (lf 3424585) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1008893188419813520) (lf 12249124496039062568972) (lf 110016824868412175078228012)) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (lf 10994736874783114616842) (lf 7852433429) (lf 69827109511223)) (node (lf 25840603750411) (lf 3825655831) (lf 53332690001999) (lf 14093884496544902398014)) (node (lf 100066162565254) (lf 112713432342661) (lf 7986798663) (lf 3391773))) (node (node (node (lf 4764917767) (lf 3490127) (lf 4764917767) (lf 4764917767)) (lf 1026919682362613892) (lf 61029271330887) (lf 69826438094895)) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (lf 11068532857727317475340) (lf 66526426882073) (lf 66528440393833)) (node (lf 113810124955787) (lf 66524279119913) (lf 17114587343) (lf 3293443)) (node (lf 972861642219094152) (lf 12027736550504451858438) (lf 66528037642341) (lf 3375401))) (node (node (node (lf 40133315338247) (lf 3244383) (lf 40133315338247) (lf 40133315338247)) (lf 100616656707719) (lf 8781587041621250719886) (lf 131407143362735)) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (lf 91277957943849737030778894) (lf 136354476007576) (lf 16712122584)) (node (lf 149534722326536) (lf 1532061) (lf 843877) (lf 3358987)) (node (lf 1286285) (lf 12101532535098123517960) (lf 7315742795) (lf 3440943)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (lf 1302685) (lf 1486246156383641610) (lf 68726792478765)) (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (lf 10920940896786378424328) (lf 8265082710607389065360) (lf 68727329300565)) (node (lf 6346382602072256233604) (lf 7852204085) (lf 68725718556701) (lf 14020088513050675347548)) (node (lf 98966516703364) (lf 1613893) (lf 16443547845) (lf 3326231))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 121509793849541) (lf 62129856929839)) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (lf 96218878664843) (lf 5973401623) (lf 69826975031351)) (node (lf 43433863536647) (lf 3691307031) (lf 53332689936415) (lf 140204511772910)) (node (lf 48929945346069) (lf 1630279) (lf 16577847527) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3227987) (lf 10134560903) (lf 10134560903)) (lf 25841275035655) (lf 12322920488879339945998) (lf 132507192090799)) (node (node (lf 1155085) (lf 3309947) (lf 1155085) (lf 1155085)) (lf 11611234445) (lf 66526426865737) (lf 66528306077785)) (node (lf 113811198697607) (lf 4228341803) (lf 1843297) (lf 3391749)) (node (lf 1270046982769172490) (lf 127007083520135) (lf 66527500738601) (lf 3522857))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 1035927981128999046) (lf 123709085573325) (lf 8855513644349823500462)) (node (node (lf 42334217805837) (lf 1294366) (lf 42334217805837) (lf 42334217805837)) (lf 131403384938639) (lf 2056413) (lf 69827377979451)) (node (lf 9731940489) (lf 1482909) (lf 1892581) (lf 3326221)) (node (lf 17044242358287) (lf 114912455614601) (lf 7449960491) (lf 3162419)))) (node (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (lf 1843359) (lf 15772262603) (lf 62129722662957)) (node (node (lf 110511187370117) (lf 3408241) (lf 110511187370117) (lf 110511187370117)) (lf 11342758024) (lf 6241853525) (lf 139104933028069)) (node (lf 25839664226315) (lf 11363716797751741415444) (lf 15101305037) (lf 139105000128732)) (node (lf 47830836387863) (lf 55531042054213) (lf 1892455) (lf 3473689))) (node (node (node (lf 1105927) (lf 3375437) (lf 1105927) (lf 1105927)) (lf 10773348927599102173188) (lf 936861435992506508) (lf 69826572574799)) (node (node (lf 5033385995) (lf 3375481) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 7986667543) (lf 140204444672231)) (node (lf 96216999387275) (lf 12282290327) (lf 69825364418591) (lf 3162371)) (node (lf 48932092846101) (lf 56630687899719) (lf 16577781927) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 131405532717255) (lf 140203907735759)) (node (node (lf 24740957888523) (lf 3506557) (lf 24740957888523) (lf 24740957888523)) (lf 34637770743847) (lf 53332287234073) (lf 13872496543863466164280)) (node (lf 7600842271574581174410) (lf 8254873643) (lf 1585320401457348696) (lf 3490053)) (node (lf 51129237069837) (lf 48933166964805) (lf 62129453998121) (lf 3326251))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 132505178595529) (lf 1657386792662171752)) (node (node (lf 112709673787531) (lf 1638472) (lf 112709673787531) (lf 112709673787531)) (lf 130853629116558) (lf 2056395) (lf 140204713140459)) (node (lf 15944596496389) (lf 2072733) (lf 1876069) (lf 3408145)) (node (lf 34636696838159) (lf 7969930299079227113608) (lf 109412288176133265261412394) (lf 3309875)))) (node (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (lf 1843357) (lf 59929625468997) (lf 68726792429645)) (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (lf 25841543503883) (lf 7852499029) (lf 138554908639412)) (node (lf 43431850270727) (lf 16443154597) (lf 139103322218701) (lf 69827243663423)) (node (lf 10256777044238889312262) (lf 11953940565911115726917) (lf 7047274535) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3539277) (lf 4764803079) (lf 4764803079)) (lf 125905692598437) (lf 1695823) (lf 69826438324271)) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (lf 1351104630041640972) (lf 66526963769431) (lf 139654621749478)) (node (lf 113809185431687) (lf 31339772715033) (lf 15101321423) (lf 3227907)) (node (lf 10330573028832560988168) (lf 47834057990151) (lf 62129454243881) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144912193109417990) (lf 122609439662223) (lf 140203773485231)) (node (node (lf 24740152582149) (lf 3408255) (lf 24740152582149) (lf 24740152582149)) (lf 11142328850567594852390) (lf 136904298930377) (lf 13872496542763149099064)) (node (lf 1224988445433233416) (lf 2056379) (lf 15101321433) (lf 3383707)) (node (lf 1279072873654468628) (lf 12101532535098123534404) (lf 108807751456828358694338600) (lf 3506477))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241161) (lf 123709085556937) (lf 1974510)) (node (node (lf 95117487743109) (lf 1966192) (lf 95117487743109) (lf 95117487743109)) (lf 483383) (lf 53332555767885) (lf 17114816699)) (node (lf 46732801155093) (lf 34638576082975) (lf 7047258149) (lf 3522833)) (node (lf 10551960965571011592206) (lf 972891882211803272) (lf 16846250187) (lf 3473719))))) (node (node (node (node (node (lf 141837671120900) (lf 3506491) (lf 141837671120900) (lf 141837671120900)) (lf 10671546511) (lf 58829174300683) (lf 62129722712141)) (node (node (lf 92919001325703) (lf 3178857) (lf 92919001325703) (lf 92919001325703)) (lf 10920940896786378440740) (lf 132506252353737) (lf 68727597867093)) (node (lf 112710479093893) (lf 1482805) (lf 68725987057693) (lf 1711436586065756268)) (node (lf 10182981059645284720644) (lf 69823216672799) (lf 7852564517) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 12249124504285601153036) (lf 1957999)) (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (lf 10994736881380184383498) (lf 102762974726248130400518164) (lf 66528440279127)) (node (lf 43432789794827) (lf 7986421815) (lf 69825498701911) (lf 14093884496544365527102)) (node (lf 1253401) (lf 125907840311429) (lf 7986798631) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (lf 1026919682631049348) (lf 12322920488879339946054) (lf 110621361574202983892762670)) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (lf 1351139264859242508) (lf 53332287332425) (lf 66528440393785)) (node (lf 113811198697611) (lf 66524279119897) (lf 14966972575) (lf 3318163)) (node (lf 17044376608779) (lf 12027736550504854511622) (lf 62129454227529) (lf 3424553))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 22541666164743) (lf 22541666164743)) (lf 127005875314855) (lf 8781650092566125297806) (lf 140203773255855)) (node (node (lf 24740957888517) (lf 1179664) (lf 24740957888517) (lf 24740957888517)) (lf 96218744414351) (lf 136354006106264) (lf 16712106200)) (node (lf 9731956877) (lf 2072763) (lf 876645) (lf 3490059)) (node (lf 1810589) (lf 114912455614661) (lf 7315742763) (lf 3457327)))) (node (node (node (node (lf 9262121092) (lf 3547567) (lf 9262121092) (lf 9262121092)) (lf 1302681) (lf 13893214411) (lf 59930564993069)) (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 8855446076609906933904) (lf 13724936103172250566708)) (node (lf 7527046286980775231620) (lf 3557072917) (lf 68725718491165) (lf 1711436585663037532)) (node (lf 1237015) (lf 46734412161093) (lf 16443547813) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 112713566560397) (lf 69826572574823)) (node (node (lf 2885804043) (lf 3277175) (lf 2885804043) (lf 2885804043)) (lf 129204361732267) (lf 6376054855) (lf 13798732086666477748310)) (node (lf 43433863667727) (lf 7986405415) (lf 69825498701855) (lf 140204511772894)) (node (lf 31337759301641) (lf 47834058006599) (lf 16040911047) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3277139) (lf 11208302727) (lf 11208302727)) (lf 56628003282983) (lf 12322920488879339913230) (lf 140203907735783)) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (lf 11611185293) (lf 48933972287513) (lf 66528306077753)) (node (lf 113811198828687) (lf 4228341787) (lf 53332690051161) (lf 3416479)) (node (lf 1286173) (lf 126457260597382) (lf 57731139051561) (lf 3244331))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 22541129293829) (lf 22541129293829)) (lf 1035927981531652230) (lf 132505178595533) (lf 1974385)) (node (node (lf 81000834017446539126980612) (lf 1376296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 96218677297294) (lf 1810587) (lf 1702429936701104234)) (node (lf 14026940553) (lf 2072757) (lf 1925349) (lf 3211535)) (node (lf 52228882915351) (lf 119311039013061) (lf 8255266891) (lf 3195187)))) (node (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (lf 1286297) (lf 13758980235) (lf 68727060930637)) (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (lf 11342741640) (lf 5973385285) (lf 139104933028021)) (node (lf 43431850270731) (lf 1482917) (lf 16980386013) (lf 2089087)) (node (lf 47830433718279) (lf 46734143692805) (lf 7449944167) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (lf 10773348927599370608644) (lf 990906280989769868) (lf 69826572574767)) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (lf 59926403964965) (lf 103367511432038939215052822) (lf 140204444672183)) (node (lf 113809185431691) (lf 16577388711) (lf 69825364353055) (lf 3187075)) (node (lf 10330428896601853558792) (lf 47833655336967) (lf 1108016365720617126) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 113813078204559) (lf 140203907735727)) (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (lf 61027123585063) (lf 66526963769369) (lf 13872496543863466033208)) (node (lf 7600842271574581174406) (lf 8254873627) (lf 193520556818524) (lf 3514795)) (node (lf 51129237020685) (lf 48933166964745) (lf 66527500509225) (lf 3375405))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241189) (lf 114912858284177) (lf 202317723713644)) (node (node (lf 95118293049483) (lf 1671244) (lf 95118293049483) (lf 95118293049483)) (lf 1071952929991475342) (lf 1663131) (lf 17114833147)) (node (lf 29139004497941) (lf 16980025517) (lf 7315726437) (lf 3440913)) (node (lf 52228882882575) (lf 936859236700815496) (lf 16846282987) (lf 3326259)))) (node (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (lf 1253521) (lf 59928551661581) (lf 68726792429613)) (node (node (lf 6198790635083801870468) (lf 3539313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827026571307) (lf 6241820693) (lf 2023543)) (node (lf 25840603766799) (lf 1499191) (lf 123709890863261) (lf 69826438225983)) (node (lf 10256777044239291965446) (lf 11953940565910847266820) (lf 7986864231) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1543626759) (lf 1543626759)) (lf 99517145063557) (lf 61029271330891) (lf 61030076637231)) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (lf 1351139264859291684) (lf 53332287348761) (lf 136356019617974)) (node (lf 113810124972175) (lf 66524279136297) (lf 17114603743) (lf 3252619)) (node (lf 10330573028832560971784) (lf 56630151012359) (lf 66527500755017) (lf 3260711))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 131405532684431) (lf 131407411798191)) (node (node (lf 42332338626565) (lf 3441023) (lf 42332338626565) (lf 42332338626565)) (lf 11142328842320922066958) (lf 136904298930329) (lf 136905708437720)) (node (lf 1224988445433233416) (lf 12550758555) (lf 15101305049) (lf 3424519)) (node (lf 1279072873654468620) (lf 12101460469257547055112) (lf 1925227) (lf 3522861))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 57728185999397) (lf 132505178579145) (lf 16175186128)) (node (node (lf 112709673787525) (lf 2031736) (lf 112709673787525) (lf 112709673787525)) (lf 168229171806260) (lf 68725987057749) (lf 2072701)) (node (lf 29139004465157) (lf 69823216705583) (lf 7852630117) (lf 3178773)) (node (lf 10551960982613777399830) (lf 1663051) (lf 16846250155) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x287e5068164943b1c2438c86d6942b002c50a48298dd6274a3abc75710511b4636786d107c925a617f896903991a0623c868094370ec42df83e29433187450bc3910855285600680a0909f124c427889103221d040034821889e20841f14a13925a109a508c1c71279208e4968822919f11344fe844e8e9f1d3c467870e941f012c0a9443b887623da17ac2f511e51cd639a8006941b1d643be4a0b812e022c0074a098dce23fa17bc2f711e519461018651040121f6342870e8e871d0c43e4a07938a0802502c19f1407124c3c388c7109521fe2b5887f000d280609085370eb91f0e26c85cb07c91d1e18e82448e8b1d1c1ef87450726001a3a5c74b0f8527fe39387290dd620fe35186a113a51d760ae87730eba20fc227844d076227f61d789f693f711344cac15f132a20fa4fcc027001d024e0438093001d27de20089d3892615ac4e9884e93eb18e433a49f38a4614dc4f8c731120527be2d4859d07c527b631182c693d7092c1c282e286ff0a6c1bf82e093d30d8c1b5830490fb21f42b549e790f615aa2a1c54311f127961d7844e93c719dc33d870f0e16165c2f48579135d02560448095001d1e0e3a3878293c30f1c0038819118e1ce24cbc46b132d277e03d816293bb048c4c188f28fef1fdc249874b10a5276e3f982fe921710ec21b802b1215276641287768e671ccc481491b92360bfa1bcc379120104e609981388f6b1d643da4749800e1d2c3a449d787be0f8c2bd83a08cc31984481473b8e7620624eac2ff0ad61fcc4e9c89110f927461d083e48ea71d4c41349af8d2215ac4d788a09237001c48d87f285e70bcc47949cf8cf21b4c2cf8326939b18e433c472d8e5a240a43fc74510ce21fa421c89b10851cde38487370e1d209645d882484bf0bd4179825f05560c124e5c065138304740b1446f88de23e2329c52b0e511936329864d0ae608f44e08290808301941f1804102c527260b189c792fa155a3c0c781030d27163d7877293870bfc3a587f693830ba416849bf9312061a4dec8691377236c41f4769800e1da446287349373156c4dbc9570ced26d633c89b392ae156a44cc753113219ea4d8c6350cf10abe15788f2935f231443b49ad88c623e24a8c08112a104e609c800e92d7020c4b547e186aa0afa327c7e111b6224a0e8c1d111d6087432749ab881e23e24d4c16305c2269e4b68772934b213c24949a3917e1e5e43987968f3f219c3cf49a18242058a243c48711e9267e3a788cf0e151ebe46d87ae932b1d743b949918676263e477825f11e519563138655089a23e24c2c24d05b51b8e37187110e591cf639e80069307195c33e464f83a223ac1ba864e92b30f941ef859b078d1cde2f186f28ca3064400381cb132a1cf2327c90103a2263c47d80a70036193c39b464b8c9619442b9464f91d60834476821711d213fc3278959130a124c003852900c20464424497f8d0223f2424c97f0ab11cde48081d111d60834476821711d2263c47d80a700361cda1b6c36506da0c123d0c74b0f411cfe0c98203064206f239bc8490e6e1dfc39f855b099626140c4884d05f6264239fc8490e6e1dfc435886f0e9e1d4c46787791306072c3cd873f0e7a001c030811902c5212639a8849000e018408c81630ef21d4c43789850ab5260e17d89828a27218c289499d915a21324cdc2c90521208641f88db1041256624f873512b21cf24ccc8f711f2265e2078436931f074410dc8eb0436239a327c49f131d19263278648932b22b43cd48c3918a230a244c48911e91fb63f682fe932723d4244868093231cfc3cd81ca931f212442689598e6e1cfc3bf879b12b206224c6c9190e1d1e063c0898b9236001a3d9c7570f652626249877f118a21224c3c6530c9a15ca04ec09d11dd261625f84cb0925260e0c48357094a1c224c0c55b12ff058c4bec86f12f7226c3bc497980ce09340de8977851625d63ca87c991361f22372c6e511fd259e4b3855a92531cdc424849290e321c4494870a92e7186c4b8c67712ae155a324c6490ae525be434896d91b61f824b5c08f001d25a63cd88ad0fe1259e4ab867a92cb226c44c49638f2621b24b0c8f90caa23f24afc3130e1d257643988708f2722ec3c947cd8eb21f3246cc8db11b1256e46888ce92b30bec0e54091812223d24abc89912ab226c437472f8e5e240a48cc919119d254e435855092a30234007494f8e4a1c9c2cf86b081330264477494d8e121c2c2bf86909297175433d4949874a0ff24a3c1a9035a0f924a1c6f71285251634a8663128714fc39849418d2a1b8249fc17502f2247249ec393071e2476003891d092524ee09d8135001d24e6150812505c1198e32e86630ae524de34286dc926b1ea43edc89b0fb524ce1fe83fb07460e942b983cd001d24c62a9842b125f21ac496c8d1106d24ae0a08170925321cc46a467f8cfe23f2493c609124b21fc2b5492385360b82489c5071226243c42488c51141248600387470e89247e4898007123b213c48dc8910e811cae395890292332344435491790d61e9646887a4922b15643d788db10d1244e28084928427084c47349118a0e156a487c49d0d25243607982ad05a1098e477826311e5242e209800e85270a4c47749098ba2134c1ee490789020e8c21d44518876114421c43278dba1b4c19386b2920b0f941ee803d078d) (q (ReplayFast.packedGroup 6 0x239a044c8f5011223a2043c8e9010e23ba040c8e90102239a22bc45711f1117622e88f8826b23cc09a88e688a323e422888f6827723cc09d88e6827b23e409e88e6826f23e409b88e6829b23e40a688f2828f23cc0a388f88267239c09988ec828723cc0a188ec829323cc0a488ec829723e40a588ec840b0814476414591da051447c4207840e23b22a0c8fb1206150447c441191f2104447b445588aa23e222cc45911f1116e22d88f8879723d41e588f8828323e4479814111cd1b064b089028cb323e447e865911e5053e47c88f3029e23b209fc8f911ce04fc4764657920623cc32b88fc8d7b26ac47b45459206151447c453d91f214f447d4437886e23da218c43111ed10ce21988f68a9b23d4473890711ed0fbe1f788f487e30fc447a44df91fe23ec26f88e887d30fa447a44dd91ea23ec26e88fe89c715340d383d309c513960d3854d0d861392085c8eb11ee042c478410191d623dc08088e685970b2c47842cf859e23c207bc8f101ee23aa079c8f101e6239a07cc8f701f223aa23bc8f511ce11dc47c447391f623e423988f487db0fb447a446b91ee23d423588f888fb23dc47d847d11e9121e47d848711f911d647e88f508ea23e2237c8fd08de23da23cc8fd11f611e447c448b91fa23ec24588e6891323f424488e688f723f4473847b11f10836476820d11d50846476821111cd083e476820f11d1157e2af88fa843b23ac10e88fa842f23ac10b88e8843f239c10f88e8844323a411088fa842723ec10988ec8ac3158447d416d82da239a0b3c16711cd07960f288ea83c7078c475421991d623a410c88fa82d705ac473416f82de239a337c6c30e2e1af2273c6c307a6069c2734247856a091a112c8f31276239a0e7c1cf0a9a069c0f58159044919a621e866f0e2e19a2336c7170d810f3e1e983ce87a310f41e842d385a619bc21e866c8cd70b4c33787170cd5198e481866311e51a7637f869c8d371b0c34d446588ca23e2499c9011206250c47d42f185e223ca38ac8f5126623da158c2b505610abe15788f085d70bac47942ad91e20ab447942b385a60aca37ec71512010bb617688f285cf0b9c47942e985d223ca147c28f11dd0986479826111dd09b6138826c84d709ac479426984d223ba137c2d304dd099e13388ee84cb099447746bf8d861afa0d2c1eb0349068e0d381eb0345062e0d381cf03150dee0e786ff056a0dea34cc6ff0d861a621b4c90106d223c21b1c36311e10aae47982ab11e10d9e1b389008dc31bf4481446188c223e2234c46911f10e9e1d388f6874723dc1d188f487cf0f9c47a43a591ee0e9447a4297852e23ba0e2c1c511d11b7e37088fe891f1b7c47f43f987f223d21fbc3f711e90ff61fe88f487f70fec47a43f387e623d2246c54d02b210f433783d3091d10662a6815908320f4c21e848c85a30b4447843eb87d623d2045c8f5011623ba04dc8f511ce026c47741c3838623a2048c09111cd0236473808d11d1025e47a809711dd05a60b488e6813b027447a408f91de023c473408391ce020c477409f84e2069c0ac809e814305640d383d3014109161388244885b10b447b442f885e23da20bc41711ed105620a88f6882723dc20988f88343069c0f581a0821f0ad40e78419021d04360e782b502b204320a9c43d02b207ac0a9415185a607ac0ac815082ab0b4c0f58159087a0552105c20b11d9119e23388f8875710641d5418d839e06321d4c3d307510dc6478837111d50de6475837911e10dce480837311e10416478810511d5040e47b88e7020623c2166c2cd11e10426478810911ed03f647380fd11e1055e16981eb087a05640ab417182e2239a083c8f7020e23aa238c8f711ce11c447c446d91ee23ec23688f881f723dc07d88f081eb23dc07a88e681ff23dc07f88e6890323d4473848111ed11fe47e88f508fe23da241c8f711fa120c47d448591fa239c24288f68a43148447545179202145c47d451991ee1464480451591ee145447d451d91ee23ec28e89008a3723dc28d88ea83cf079c475451f91ee23ac28f88fa8a7f240c29f88fa8abb157447d454791da151c47c454b91f2240c2a588ec8a93240c2a488ec84130824476454391f6150c47645638ac623ea486c8f311ce2434478467d8cfa23f210ac8ed042a23ea111c8e7044623ea32fc65f0cca15ca373c6970dcd297637682fe94b71b6c52cc86d117322ec45c45219202148447b4a578a5e156252ac07902c91cc637a865b0e61103e2a2840f08cd294e187818694a3137426f88f500f223a2371c36706de0c1435b86e2949f04840b04a4d82460dfa4cac995089d292e3438685107d1d96089876493471a1c0bc84d1037e268c36e4765819e071c0ad80b90ee6236c3b247eb849e093443f44638826118a3acc7590fd529260bc81e0948f048429b8202948b19e4521c161148322743bdc8730ef528fe0ef81dd01b6033c0bb891a947b28f436a86d3068e13443fb4a3d8d0e1a243fb49f9817627e23fbc7f705fd28ee26b85589473047c1c489a8946f140c2ab4a35823e14bc4244a3385560bc2518c05f052900a614a82910052091a517c077145b135c4244a2b85860b1c14d829f045208b44ea4a29938e05923ccc7590f31289e0e481c7123528960ca884e944720a4385409d813a23a2510c195098a06f243ec61d10f9) (ReplayFast.packedGroup 6 0x2bda52eca5d06e529e62fd8a7894a3052c5284b1582422c52026c267009929363228a4c955302c45544b2180f610f2537c90114dd24e61be893894a7007c52949978292003a07cc0f9132d2c7e0a782f4963b05140074b1b800a0f1a58cc24b05152c5e416840a962b14b4424484f9442213c0de4b1385ea030c1584b1184520a32587c1950a52080a0ccc19904052c3626b8a5696170a5402f815c961305d40f04b0787660f8a582c42b1047208c1f24b038a5a28ea580c1bd037e064c0c8817702ea246a57fc6a50db52bf62698afb954e05921b0c36105612bbe090852d15dd2be6090852d15d11e26456878895ef038428389c7938e293a57ac2f10186054a579c09d04c60a52578c4d30ab52bbe269884895db051c0074087810e2bae130829495d3140c573c55715cb25f40b04ae3874a0fda39dc56b078a1cec43c45db8b36176a443c24f13a9176e2b585db10ee23144434ae1849e092c4ea4adf875a0fda56ec5030ab5204e448881295b727ac515477d901e1df454b4ad98d7a1182554c12102322aa42064ad780ee059207ec0fd001d2146428849295ab15042344ad3837e064449f4ad1884e100c200887e959f0d04566c19303792b2e2ab855b0a5a134c23a4ac98d0e0e7a563c6bb0d012b1608882f48b9b173449b4ac392fe01e42434ac180ee10f255fc427085610042018391072621fa547c589151d2976340836b0d721fce34e86de8e83064c0c88195000e1ce43a088c7112222ac3f98a5d129d260e1318982957b19b436f4abb86060c041bd4ab98f4a1dd255bc8090715285623c8a148fbf203c3ef4ab58fb21dd2559c535040527764ee82e0956313741fe4189894600840c44aaf85360b0a4f6c22913d91fd63fa82fe955b0fcc1fe805107a12aae2968a99081a0e64554c74910652a9e4be855a954b0394551c9c7152d2a8635b836c953f03940b24a9d82462122477c21b00f223ba51ac11f109123be10d8a35041920de0bb81790d21209e435886f11a2226c41b882707c60ec41d788ee95370cf414547ed918a1fb239ac8c50e692a662968529133b1034249899d1059287e50f8874952f047c0b049dd85c60a7c4ee4a95831a0712549c36706de0c12548c4e30dc92a3e2bd828c951b14bc1c4811f04012a2e11482c688ff11fc4bf47c791761f1a544c6f70df92a1e2c883a8950b0d6c15947e791361f9a541c44d15030ffc21b499b847a266a301c4110c0529fe1b98a7d8a0e0dc253dc5030a0e042a53cc26105560a4411c823d060a01342b94a77863a163c1234a7588d213c423241058a0a140c1bc40f781ee04140074a738d461fda538c2f105de192c11e82d1052627e602589f894df00a42c782909017203440542718b1e09c2501ca03033929b64c7836c809b16b414a804d067529ae34e848e94d304842264a6784720a4a532c0770ba6298e0b28a61948219e252fc493046e214443387ba94a30f2c35e8547135928ce30e8a318b0a1c3a50ac6590cfd283e1d583f6941713941fd49fd8a96119a4fbc4b90ab527a603e85d5051a19e43e388bb112d1f6646887d893bb0a743f549ab8a46082a4cdc3a30b25265e083800e92ab0e3421847798ef225542ac49938222053c29589c8930f203c3be8160930708e4148496b89a6135c04e496187be27f42124951824605824a4c297128b013c137490388ea25fa480c31d052123fe43a875905c523f6324867c91f7138c504488583fa074c0dd487b8ad62234456887a8b57226c44285aa91df10ac1c788ee91f3063c02e48f78c0e19c42f584269073226c41c48f592fa05723f7c8c70fde0bfa479c23f052d23c6130800e91df10ac213839113ed197e47c865f11e51b9e47f86e712011cc647c89010e62240a207c8f71206103c47c474791fe294447d46e39202240c37188fe88c723dc23188f884e309c43a3464b91fa261c47943d391ea282c47741a791f2192c47e4159834e05641e98a148c93240c32488fc91d323cc51988f08d0327a4478443d946223ba15ac8fd11f21a0447d409591ea02544744029856a00a4477409391d2024c47741eb82b207ac21e8a0e8c9b23c447988fd0c9a23ba12fc8f111e6097c477494391fa2774481490b91f2242c47b48e791ce25ac477494191ce2544474493b91ee23d44cb88f8925723e4473892b11e5241e47e88f31306240a476c8fd1326239a09cc8e7027223b2475c8f1133623ba38bc8f7129223d21b6c36d11d51956481865511f9198633088f88ccb23e433288f28cb723e432d89028cbb23cc32e89028df71bec48146f592021bd448141e983d223aa35dc6bb12051ae635c88fe8d6b240c35a88fe8d2b23fc34a89008e231c4448042ef85de23ca35bc8ff0d6e240a34bc8ff0d2e24020e0c1c111d1117e22f88f888a7114c47c43c991ea0f2447c47139206240447f88fb128a23ca37bc9030dee2402333c8f911e6199c48146f992061be4480437792020ddc478436b86d623c21b7c36f12010dd6480837511d51bfe389890086cb0d9447544e191ea23fc27088e88487090c478423d91e208f44774241848223ba164c2c911e10fd61fa88f48d8724044a088fe85230a44477423991de08e4478423b91e208ec4774295852a23ba11fc23f11dd0266474809911cd10d621a88f6887310e447b43cd879a23d2042c8f5010a))) (q (q (ReplayFast.packedGroup 6 0x301606d8370980729fc091898097f7275c4ec8162846b08d4242897f08de2fec07084d315c930065f5844e97ff0c7c5494bf584ba0e8440a87c0846b25fc2378235090a2fec0708bf5041d2e1e5db8861123908d6242897f08de2fec10780e1024605843bb882509a601e450d897b10de244445c87c70f2628ec57e8a9d0a4a140411a884b069222c45c34bed8d122fb25fec05f14da0a525fdc20d12fe11bc242821700f22bba5fcc11102b92fde4e18b5e95cb14b40908ae50ab12fd65f88a3b17e721d45068a5497e314ac483423582ca1ddc3c98b9f0ee625b43ba87d90246260451685010a4a212c3e087bb15260c7c3fa829b155e0af42c18925046a18fc000825b05bd2fbe50181fd040607241c54bed868a1b7248fc44f05be0ebc14e891e97d7189c33e4be9853e1d0a5f3ca7f15f9214635e885097cb08f41484be38d121bb437589d497c30d3c0e64bdf8fb20b1a5eec4ff09252f6e27f852709252f664c78b2097af161459e4bd58ea60f8a5e9c3a117a3204c4d24a9d8a562a725e7c0d112412f364de84489797276c3dc82349793001c3de4bc7875e274a5e2c4fb08612f0e27f8bc18a52212a5dfc41308cd2ef602d8294977713ec21d47bf8f7e1e2a5dcc52b0ab12ede0738b0886bf0d7c158486182f214040f044db90c2136a5dac1710e2e089234dc6fd06321a6a5d9c1c704012ec635e8890975f05e428681e0975b1b7452586da975705d403a81be97531a1c286870e974f1a4c1d08ba5902a229a5d1c5071743077c0f081c7127d2e7e1a38b9d82ee06fa5cdc6b10e512e6611d8296972f141c10d4b958c4e19fa5c9c98b172313fc4d24b8f89ca1c525c3c5d7170e1b6a5c6c81d11612a1654282d0971713ac21a4b898bd21c2a5c3c07d037a0a2c196824f0d651216242897e970b186433b4b8380f6298a5c0c8310fa52dfe3a4883308152df642283bf0e792dee2ac855709aa141c10b4b79897228225bbc66305e92dd603c84d916d52dce2e989b094f30bd453c82ee80a70154029833a96e32a4c5b7c6b70dc92db620a871496d717441f24b2780962c9a5b4c2ef05e616c43344b678ba201e453140b9824a0a740e380b916cb1fa416f4b638c6618b44924b61931e2a4a5afc50109252d762e88b5694e71b74369834114e52d6e23583a30861215e0a6846b10ad2c3603b8a1f16192d66004800d02192d5e4478a3a96ab03fc07a800e96a7053413082f48eab08a40bb83430eaa1f241464b518cea28ac3ef889e96832d045a5869515112d3e3618b4b0e5a2d3638886de9697198432d85729693212c45886b0968f080410181c70392064c48d45f78c2a08b42fb4b45827a04dc0074b438aae223e4ab86788c8f191c422888e96830d9c1b783050d6e15143994b3f8a5e155a59ec4a1074126662368998967711ac56c4b398a3224ea3c6c9a50926262c3c68113038e05843b987af040207f41c3819c966f171c2dd8742966b1824599c62d0ced2cc637286e714122cb434a83370b6a09bc4a28009048e0a5a597c16502c6034406e811913152cb65378a08965714f4594c6bd13592c9e015800e964b13a44d64b238122003a4d9c4d5136619c24e8c34909b2268c4e84a878cf229765208162817b1154218802f074602f2528c4dd0ac517de339858b8b16225a05ec5af079615cc00785f7017a13e24f3c0db02ea056c46dcab903c123463c881b8918f175414b48c58a7a231435e8515086e10c405d802f001d231602b8ad891771af429e8466915b1314451c6a30db5226e42589a5124a08c44c548918a2a10da445c3a50875220e35e8434821303ec084800e910300c454346038d7a10d421b83a5074613a4276846100ae0f2400785730186180a43cc3a307ed21de21b84e908cd21ce28384d50ab621ac43787a512b62594433c1e10e1e05dc42fc4a513c5215e1e586bd08c9215642b885490bb1ccc42dc6b70d0121660a682f500b611a242bc5070c3203840b2877512f61dec4ad886f113a1c3c2ad86cd0cf52156283861901c205943ba897b0ef61e944ad886f113a0784387855b09320c4c4f1485386d6097a428c51b086d21362b68a5c901b11ac528476d901a1db23c2c80d0f091f5640687d48f1b20343c6484b90ce2142418c86710612076433881c902b219c40a482f912220ba40dc89110351ee644887b88fa322443e847bf91221efa422c8ad13cd1fc645687f085ff22b417f473d915a1cf2407c8ad1145201646388048ecf231c3b34007918e001a400c8c510010cce40783328f5b203c3d644b790e612da05cc8730171012643980488e7321cc39c483b90e620ea403c87310891eae43987aa8beb226c2fa458b9176162a3ffc8bb0ffd1fe645d87f88ea322ec3a841579176055a253c8d1094d009646880248ffb236c3fe476191b61d823a6c8db0e9917d644585f48b17220c2c5456b910215aa402c8790ad5200643b856a896f217c25b47ff90ba12da3fec85b096d129e42a84a68ff7216425347f990ae129a249c85309251fc642684928ecf212c2494359900e0d623b0c80506b10cce40083328ebf1ffc199475b8ffa0cca18ac7fb06291d563fc831485ff1fc417f40b98ece02e2024c76100911d463af80488e9b1d6c02440258e9a009239cc7550049055e3a88024800f1ce4003415582ae00340aa4af78a5a) (ReplayFast.packedGroup 6 0x1fda62dc28d05163166126891a98af0ebc26183e298ab07241be820098a718344e94c5187622652627c5150ac531360e38b7e89cf139c2b14c4b8972158a624c229068a0a32623c11b022a262a622c6951513146454445b78df615ca134c2690d6a0a4c02885b68dc31b8427983050d6e1cca5a3c20303222d1a621c17917a531061e28b8d0d610ef60de81b9061605d44e187f509260ef44904b19867e2c6261fc3ad08c102ee05d8150987b1af45ad4c3b91721b6a61cc027013d228e26088a2899b1a1c26686dc986f15142334c3580e20092614cc290fe930ce3218924986301c44c54c2f8a8a2cea306c29f0c1a0b0a50fca1f0ab1129e34384a6985b08b41634c2b80f62bf2614c29d124109463f682510e690ea61d48430984f20c4205469992021a62612c00705421fba611c6eb0bce1c2a610c6bd08cd307e4408292926f172c49b4c1d824614dc1c4844d089e0b8c5238201016a0ec41d9832d0816096c3a5883298371bac3854bc99792096a462c8c51175120e35e843283cb0794241897e9827304c2494c1981a2045c0b04c1781461d2260ac14f13f9304e264855a8a7714ec432c7f110c9215e2a2846088ff215c08441e583ca11fa02ac2f300aa0bc2005c00b001a027a608c4e507f92bb61d2814d15d9303e291852f029e119a606c4e9086d302e29581231391302604e8294980f1cec5bf824f053a0b7a5f8c3890e512f6e3f5828883371d0c5ce819b13b52e763a1882913b61a943924b7b851a0a2c11687ea95df1ecc471477f8d1227520c3c7ed0efe061a4d7c4c91349246e11582291235187e342861f0e1d161e070850705860b1c0f0870f053e0c442c384a5135d29fe28d893a94e31fc40c0873c947f115428c8b5a92931d245af855a92871f9c3d8459389e210da242c319062e164a237c4d715f508d61e9845507ed07964a489070cfa12140f28a7f129208d44bf846f128628fc03d868102c61adc4bd86e510de12e42a9852d09c6083a51fc1e51292192411e8235052e0a4447784e30385275e06d8920929307941b98485046a252429589d703ca2dec43488d910ea2834435895b0f4a29c403d816302ca048408e8117041e083428380db13161e74340831f147e1c24341867d0c4e1c8434f86de947f1bb40e68a3e94e319f4340864d131e0b3453849d793ae07941b949d7929214ac242812303ca29fc2ab89c910ea21bc434807900e21ed442188d9041e2bbc1b841e593ae07944834b4d9766102a0f3c3b107662494116828d05120c8c12e41e5890a08d44a481e513ae2a740f3820f024214ac03d837501c205944bd886f0ee626ec3ba87d90cfa189c3258a69089e15d434a83b1075e0ecc5bc85530a021e34425822b124a17cc15e41e7890a079411a89d700f6252454e83750cfa079c3254a9d80f6241c2958b7b10ea28340b2816301c204841064a3986862e723d0c7a11065275e24281e500f608d44a4812313ae28e454e84d510922604291850715261adc5a6872e953b28e4107852d146a2bdc25c8b709473085c10684d50a5a28d24ebc4851292048c0f2807b0a5619144eb8bdb01c205944ca89fb153a1dcc1d784c70f5e26941078a8d105e28e40e3829f08152f6e1068a351472058c4e484bb053a0a6c1ba877317ba1ebc3d081cb1519275e26a8a9c929311bc4bf491f965a23be2b686e5129228221ebc55917b6156a0f2c235090a25fc33e846f0c4e079402f8079052e0a5412485b1042e0f5c483864b131e163c55e43d781c201c40328079024605843b9897b12da26ec437820f0a5a113c48f83d70aa5079611a897f08de19f424288ef120e192c29581e501c2079c107812102ba25ec4378b7b15261a544c78a091153070c14a41e78aea079c34a88fa83cf1354070852b0a0e154c435887510de1e944ad8a0d0ea621845db81e102ba05dc08e81170e92205c45489d7129a0ec41d7882883cb25fc23789070a5619f43258627090a083410b84d506da07940f3898f0ab20a444378591108610e41ff8a6891df08d433e862712fe11bc242812317e214b40b18773137629a41ff88ef15ee2cc425c8b149293163c35b894891df08d433e836d03ca079c10b843909aa23bc32486b7180b163436f4a6f94de1b7a5f8c485046a19f44bf846f02460834070815d12f621bc10784d5153a156c32485070d862f6635b8a9285970b2c1494769855a024a39bc64b0cf908d6242876900f608d439b8bd90d011dae0e381de8e6f12143b4807900e2019411a897f08de134c53f812306e61dac578886b10ea21bc434886d0f4a256c3da884311b222e4107852d06e2033c57780070e7a24843c388c90d020c7c5f881c90e6d2fc610081fd03ba0df40ce87f5096a1a2418586d68ed7121411a8a7f0ed201c4032897f08de2bc4435887510de21a43d2895b0f6a210c46c876b06e22bbc34081df063e071c0e4873d1242232439bc7f50d121cda577cbf1038e2a323b5c4850ed201e41074769890a25fc2378aef0ed503c63b480f098070ecc6004bf1824214b4322838914d2113c39383b30dd62dfa3dfc7bf03391dae11a876b06e52f9e3e3877693a30c7c340476b846a25fc23784d3090a2f9c0668c03041e2fc42ac884910de21b4088811d022e1d4c45c8c050e921cf440b876b01e2301c2eb83490b9a2742603c64d10a5)) (q (ReplayFast.packedGroup 6 0x5dc0e381c9144e107e0348b008337087c0f283bf02de086c20f86a710d61e9443780fd0a0a0d044bf8373091211ec0768bb7180230a207ec16f077e1b4410d85f503ca141407e819b083e1a9c43588750f4a1ed410f8341068e1c642d589c303920e040ee81ab03fd1c660f2895b06821fe22fac1e50a0a238c4ae855509a623b20cdc16f077e03f4368821b0336107e26b821e8337066c0f285050d4e21ac436895b117221f44ad87a503ca17d438d87190dae1a9433f86270e4e27fc37689c303061fe40f0841f094d1c663438b9513fd17d64ad81e50b5615ac37587050d0e124c3518b950e41066e0f28505091211ec56584d310d621bc434886d12b622e449b819b0ad6308c2fa419b926e23644ad871b14b628740cd872513561c220cdc6ed0e32066a50ec68914391c6e1c3838113861a24384871b0dad296e393872913fe1bb4352838f1386060c25349ab8c76292a0cdc8d90e4a1ca42f486d7126e1a1c5ce819b135517d62d5856b0dd6100431d85f48ff321f43858be30e1d1b4633e821f0c9215d44bf847b0cae04bc313816f11da134c1df80fd03ca156443a886f10da1e644218753180211344678403080213f41c7856b0e9205ec03a87f90da206fa07ec0fd043d1a9e28285548c87190c5f840fd81fa0efe29683a708f619fa07ec16f077e079428188ed15e221bc3a9884314b6135c07e859f0b4a1a9c1ee83e300d225fc656847a81fb05bc1df81e50a0623b4578886f0ea621ac3d28a5b09ae1ff41a3834112fe11ec6008a1b00ea06cc07e821a995b113c093893c94b716fc47643bf877e0dca3fec4d714b628ea1dfc16f03ca0dd4549831f194a03b428284d70a5a154c43588690f4a21845db81df03c207240bb89c3144e124c0c883bf0d4e1ff23f9c0ed06e505be0b7821e8b571874305856a86a3140c282837482df23b426a8ca50a5a079410d85050aa621bc6008cad02de01f410d8ca511da14b426a81e50a0a154c4378c01195a1a0418f837310ea1e640b78a3910d223643a9886b12b619f431384e30dca282434f86b70d061c24387865306a21bac30e89c30ad627bc2e183b10b5505be4bf836b0d020dcc0b78297052a08f419b87f29803210c6004cad91da1354652852d03ca03b4282855310d621bc43487a5108619f43138bb703be07840e38177170e289c1d78195089e1ff409786ad120d254e3d289529957135410f4c2983be30a40f04c01876604ac6004ca9823e058a653c3810fe9329623d897e991f122c4bf4b418a322d02645c30d0e1d30a61858a268c9f0b8c3278678956b13e4097863905bd26ae26083af0d461ff22ffc83b113903f651381dc81e703cc07e44f9853630a224fc5290976154a242c7a503b90e9e297852d0d810d7e2f9840d17020aa2158c1131315082630d8676840f1f641614205948619ea064c31702120b4415682af001e15cc1d38484818f18dc31a814e817f083c10a8375017e2a4c1b9821101c2031c19a8339040e0bbc14c86e501920a54148805f044e059455a82bc818f0dcc549821506ea084407080bf06de0d9c063820519362dc2102c98f1659031e064898f018e17440148295052215bc02f83d30b22059423781430eea13ec17787d91915031e64780c702860bac24f8209056217fc4f840c785ea189c2fd8b57018e26aa064c5d306bd02fe1088a93042a03241ba8373017e083c2718c9b131e0bbc14a814307a503262a486f70e5e1adc272820e817f0dcc10a8375152602fc4c7833705d2032464d820e8193152439940bf819202fc17a40c985320dd41b980e106ce04440a1816105621dd42ff86010fb20b0c10482050c36146427c40bf853208541ba837301c20d9c2fd820f09c632943ba87d90586186c28c82990586186c15880c9017e322c1f7c3ef086d32960b2805f15ae0a52645c2b1053202fc06482c30c3610e23e0c52b1091079e62b884b0f82079a24fc111029e18d4522435f8692135c03b8ad717ce11bc1af8c8b0eee12c41968043140a1e4c24f81be9937038403b8ad712f61dec437889d193a327c6518ca5124a321c64d4ca58c5e16f45314ca38c2a32862e4867a993f18a43048676993b1404265855a9937038403b8a1f193312fc265884a992f0cdc2da866c992b05e41cf477182c2059401b813100da1cf43b849278a5618d451d8b5710ea21bc2e285b9141a25940b08165183219dc01b806d1242249a649c5b9124d32461e5800e991f0bbc17881110c4e2912646c06100da2482645c07709ae05940de87930eed0d7e03b84d7143d031e063835e97cf0d2403b828b17ce0592644c1110cce0bd2643c527109525164a28290990b0ba414949978286265a52cc063124115462a88a590b990cce125833299070f2c04583fa990326ec22647418e82080a63fc53d0ac52c2606d8b0881ab03543b54c7d84b6072c3cf87c0899b133445189a498f726b458ec14b16392e361e38b8d0d6531e651387f5072e212a63bc6b50ae531d637b89f098e708a4185828c98e31a1c1934c13819e1d245af8c1298df01dc26b898098db092c143491d823a2472635c16501ba2482096c12d049a0b8a634c1770fed319e032811b02c52c8e0428b2298cb067c502878702f6001a631c8311249318649d84eb15db10d4576887697ab2f544374c5f8a5e047c4e44c5d8dda) (ReplayFast.packedGroup 6 0x310c29785290a5a079406d80cf06ee0194003874910322d7c2ad886f12ca12144848b3c890b0f641e385a10cf10dde06680e31886079406d80cf090a2fec1bb8c7893c316a402389e086ef14bc29180e10a0e0ddc39989f10d6e1be41824c798a5214b42ad898110de04644b2800710320f1c2d085bb0cf12fee297852903ca174463c850117f62bc44c08b6b10de21b415884a112ca22e445789ce98f307944d282b102c61ddc41288b916d607942e889a51096204c4c588b107420ee42c28326967b14bc291885c890b033407180db188614a459e850117f60f7c251855b130221ac0f8848497f72094436855a967b269440982b117f524260f28af109a61744437886d12ca1d4c45c890907c6019433d8735000e160440888ab167a273a639c07b0baa14a465487770ef6209444e83e107c6131c425867b0cf216045b14c438a5a148c35e8c2c986b0fac21a4c2d88d6180c2334c2383c2077c0e381c9134a060c0c089db0fd60e0c1714a038c6a14dc22749bf83be07ec0ec850b140600044df4c018c1218ac33a4bdf8c2a30b25e3c3b1178d223e4478558911703fc240888a92c7135403e8349037e258c2ac4b7996f2008400e81d917b7072463c4b79944e2de42808bd296f3310c0ee4b1b8a5e14b43334ae98a06188c2154ae781c60dc2258c6a309621ca2566c9a510260e7a565caa715ad01260c88067049a04a40244aa5844e2f7a3d0c7a108192a7627a89f080570fec01583f294b706f40fb81629357018c4c5498780d62c1a49bc3cb14151df603387488e4b034c49043a780de037c0b240fd874e03f408f8724874f0a141ba84fd120e13f40f280fd050a0e9c3be852f146e21d45068bfd02b91f464c78294874f03f4142821700ee0e9c0f2877902ba25ec4378a3706e91e3633e84190cb11df60f2877981ca0dc232ac077195113f607e81e509fa03943e844fd850a03f40f287790caa13f449b84c7071e1df403c82168efb05743ba877712f624b4412886f084610ac1ef83e50aa617942bb859b0a5a2494418881d163610323bcc78d050a14a44d587790aa612e425e89c68ef31df407e46558f1a03f40f28a9d074e1de403c806100da25fc23a867d134a262c2018655130e211a3bcc3a714b603f43bc815c95470cf4566493781fa1e3454b897b10de079449b83510aad2a76142821694b70a1452d84d7042d296e142878d0972271e5b7836c93570d440f2478d83ca0d443c647d1850a0dc23bec77d10e91e362978ae701f917d624c81e089131414573447b870e329a158c11905610a1614284890a5e03f40f280e30a0a17d42ab8875141a11ec0b045f58a5e2a8a147c11900c62722142c9ab051e122429785f501fa0794071850500f61e340b287750eee25ec3d287d90f8e21bc38c8553093e131c0f089bf04520c2c63981df058e0a142e781c70c1e1fac4e3478d851e03f403d89ab091214bc2fa81e501c614143c687d110ea2834392815c943b12441c789588fa3079428285568f1b01ec297811f19520e243b9897b0f5e25b44378c55151a154c24f81c7098e1e344d2824d130a1f44171863d054d271e4d282bd0fa20aa24d5c28f01fa01bc244852f03ca038c282855710ea28340ae8ca90e4b048432c867c8d4f0e4c1f2428f81fa079407184890a5e1c94574828f052e089c392848901fa0794088811f024226ac32c823904bd0a3e0f280fd0a0a122429787250aae21d4506886b12b624b43ec87a50bea038c02f809302ba044408f81210cb20a3c148898f0d02188c4d5842703c21c2c00f86a69357048408f85050a5e155c435892d0fb21e9407187190c46109c1af82c4851f089c14782f705320ab431182c48fe7071c0718a11134a30d44c5431b823201940ae418d863606322c8c98f0d010eae2c883aa8e4b079407e8505091214bc2ab8875141a17d4071867d12fe1c9420c8c09152e2d82392ca970cb11c6e02f82968913079428287250fe6122425c8bab12d61c6a244c4b901fa079448f84d309122a94483491f8cfa23f448f86568fe703f40f280e30a0a1fcc0cd852d138d1fce3f980fd03ca038c03d816512f621bc2828a1c8fe703f454e811f18020794071807b02ca1ddc3e3877312da1dd449687a50e4a131c25d8acb0bea14143608c230a461ccc24986b50f0a2de452d8a9908462f6c1ed8393135624f43f9898503e6076a52dc003000a296a5bcca9d180203f40f280e300f605943ba87d90e4a131c25d8acb0ad2159c2ef8c530ae61a545bc4c2381fa079428280e300f628a25edc29f053a109c2118621056e0f6c1c98bda953b03f40f2850501c6300403d81650eea1e9438c892d0fb22b2c39284b90cae1b8c3118a9d084e0b0c1afc0b706bd3006565872509722eaa5f1c1c903f52eae42d86e4959703f439284d312fe11d409081e501c614140b0897b10de2b2a52dc76b0e912876296855693570e3c03d80e3051a0a2c529824d1422076a49bc52d03351c960f285050e4a156a3f9c30b137d1c9643a8a0d01fa07940718a97120d1c6e33e8297047a19221d3c3a70cf91c660e481de8da3076c0f781b88d4f17bc55445f5839e03f20cdc6c103351226296890288f704841dfc659033711d433f40fd81fa2ffc0f2816f043603f43f9819b043e0efc26b86a710ea1e644768bab10d61e9428281e103be)))) (q (q (q (ReplayFast.packedGroup 6 0x21745a5865b047a0b4411b8a848c03079431386370a8221722fec07903ca174426c8b750cf219ec1f1838d0c4e18dc30883ad086a2d8c56a8413124200d40a842b38b26079415982d1047a17f42b9884d0c0209422fec1e50c72047c110807902c614543b9843713760ffc2fc85fd13e61132300c89f141a1d82159c36303ca18e411b82b30c0222422c9c37308da164c3b0c9a100f208822c9c1e508da18e43b9877b0f5e25b44dd889d04a20d1460e84ab8c0a19da1a2c6810ac22dba128c5d1139908de08f8221053201e40ac81630ee625b416f82c904920a4a0ebc0e303ca019406d80e1019e03342c985d304a2075c11084ab068a08da363c4fb0ac517a62b589250e9220741e08048868b01dc33c8655195e18cc3bb87c716f908de0f285d304420d2403b82370eee1e4c3e388b9051609241a28679195e189c318856b05e20bd43a482ad006a054a1a2c3490a820d1211bc9a108da1504333873310b208dc19b85b504d908de2a0846d0cce216417882f5055a044400789df046d13361d2843289570d2403b889f112e28343cc87cd117226842a084ab068b199c399869f0daa1a14344834489570d2403b889f0f32288450689a10f9a0a2c4f0828d113a268c024824f1135075e032859303ae0d2411041d781c6079430285930ba6075c152c89911a508de1d285150905075e2c980e303ca18145d4856904a2174c0eb82f90d121c1c2f48673112e22e45f686d50956212c45886b283af038c0f286050ace019412885930ba6036c07081d7046e19cc44f87990f9a0d14110423783ca174c313862b0a82088403b84c50e66288434f8797117e1b6a0ebc59301c607943028ba90ace01942e980db01c2033c42589a50f76262c11b8063051a1f2c3e38797112e19cc1108b890322075a128c0e303ca164c2e980db01c2033c60d8895113e224c4ad87b50f9a236415285670c0a1bac3148ba90e0e1a2426686a30d8e26944d58250899b1c84391853518cd0946145828d046e1edc128873512520e0408c804315650d1603b8349196e0a343dc8236854b306c44b88b9113e283444980e30b26019406d80e1019e033465981e51342174c0b18ca902320ac439e89210f9e0a9465a84cd067e0d1451387f508f61bb43b04cb78692268c63c4cb58a2a24ea659c06500ee0882658c8ad134931e651089a49837038c2c980651835319e425847a83af075c0db4c1b83ca174c5b9846d0cf2189c4624a599442212a2c9c0e303ca01940668a590b26175403d8a6117cb11b45d84a618c6a29844d0459388fa202423e85150b25296603280e101c6033429f8a5896fb20043f587b70611296634086b70e5e145437284f50ac210da484c52310ef11f4404c51514a1190e0b18485948219ea190c11f0c7229a448482e080cb03841b980e303ca019430883210a0e155c437896510d6256c33d85790e1d019607181e50642141c2ab886f12ca21d43da886b12b6019408f8c55090a19dc31b862d0c661d0c46586038de61c2a242c0cd01c6033c07080db03ca0c84032811f0a0e155c43a8a0d02c62024242863916c62484633846b0c061af443b448583ca181440485070aae21a446c886f108621d45a1848505d615ac22785bb0b321af461686430a8920260f285070aae21a446c886f12ca210c43a8627168619dc30282eb089e12142b585bb0b321af423586430b3710d41d18b4a890b1f543a4803b09090bae2cd803d10fd019652c80e10d7620240328a5901c2038c19080db019e03342c881e50a0e155c437884310d6256c17582ef05a208f432f8b170222113453c844e962f181460d4a7996fa2c5a175c2eb055a0a4411d8a79001d202652c80e11012198c474c23d10a71644148480994b2038435dc591071723ac178406594b2038419085070aae21d43da886b12b6189c032885302220dac2c886bb0b2a0e2c4048b8910091aee31382f1055e2f942b9438b84c623a4182831f0d760cec0c781fd04060d3c1c5432984020ca40fe4b898bc22e22032c0e303ca036c06786290c5e15ac3a4811901c6079431a86270642141c2ab8875141a296407080cd00ca058a639c23b05260b9c168406580ca11ac1b5860304bd296619080e303ca036c07080cf019a31e459e850718e6155c435887510de256c50687cd12ca32bc52c828f0e6a1d243db8ca70c5218bc2b54ca783ca32bc2838ca700f601dc65885d30cf617842b5863108d63182658c4e11959329e0b1811105ea092418485d3194d0c261458289061208da52ccb6314b232a2657c5c90c2219ea656c6810d6e1cb424786e90d061c22653c9a10a8a217263cc0e3019e036c0f283210c4e2cf4639c5070aae2d0c43785bd0b92259433b86050ad60a3c3a44bfb8242047c3334b3d81c20dca4a4c695091d24262f982a6890b1ed43ac8c5505be179c15343778bca2dfa190c0e303ca036c07080cf019a14b4294852f06ee189c58d8b4b023e15d424289090baa01ec639816313c21dcc3bb896d0f8e0b8c144828b06420df418482370f72276a484c46b0746220a242c52d0a5e2d2c242846b046b0e8c21a8413046912160f28b1b0c4e14a424284d30ba219e444f889d141a25746338948890b14b42978b4b163608f414b81cf0522070c47743778a5e148c07180e1019a310c1bb84d310b90dde06680e301c2) (ReplayFast.packedGroup 6 0xacc416884b0c36103428584268ca3184c2e3857b09ba11cc363842a8a2318dc08f838902c21dcc4b682e30b3a0b843d78775125a060401c8a070ca214d42888ab303f60d4c0e5879b0f3a211441786130af610342124ab38b3a06440c989211792218e2e489248a23179c2f98425084e126c3f888630a21281e0c08389023e14dc328c20106a6194201dc74706e6298431b811f071200e43a387b70b3205843b9896d05c60b843bb879311b21ebc1bc8181053e2acc01d851d0b3a148c29a8537140e11b403c85c7166e158c49289a5097224840bc804303712ace01c821c8b3300e42cc43798e8e18dc1c4811f15660b843f4877b02c203441bc4ab3853a1d1c1b94a8d88e6145c5284a8582f231a24f7c9ef07c6201440c83c694c318dc33c4a078a3a11f426e8c7e93e710c41f980c11921177640288890bb9242626e810907960fec1f9853d13f210bc4d647478f6e060401c8637023e19e433b85770c2e181430c85930a3e042c484877302c232a402f80790e8e018423e80f1086e27860518b6c9213060431b8389023e1ebc4b682e105c61674402856b0f7a26ac0598909138b0cb40fd49ab85c60b843a482b300860d4c0fd49098b3a0e2408f80050d8a096c29b85d51275164e31b86770c32181433c857703020e2408f804d02c21dd43b987a512da0b84171859d124a164c36280b30a6a075c0ef47b7807208823c5ca4102bd17fe33b85ff08551b26066893a865f1a8c3db4181807218dc1c4811f13061dcc3bb877b0f5e25b444e82e105c60cbc29a818103f619dc2f3832d0f26000433c859d0aee1d0c402878b134a1ef40ce825b00da05ec13d8277037e125c0ab8599809a08720c0c32f0a6a18dc08f838913061dcc4b682e305c21dec44e87750f4a1ddc001803906a619e433b859d0aee179c42287430f361f3c4d281cb054e036c0c082b703c2088424d806d02ad12562f982a717021032197c637023e0e244c1877312da0b8c170877b113a23643d78003007708041a987270cf219dc48085f10aee1d0c42288cb0f9e1bc430c82a6807318dc1c4811f0a5e00e42cc8901065e242401d89830ee625ec3bd87af11b221bc44e82030e52295c33c84ad092a1b245a44983823e05840098ca8921314bc31b8389023e1b1417087e90ef61ecc0b080a715191b1605480b3140e058201dc11f071218dc2978599065e240401d824d000e1d243c386c505c2242433c888f113e28343da8655040612b40ce490984fa1724654856b0ef6179c44e86768d8b1fa44b6877b112632a413e86788b3300e429786370712047c32782e30fd21f9c3d9895d11c2080c52b8729095a1254364859906622d2201dc52f0c6e0e2408f8901065e2f2401d804319522714101432f865e0cb436249018b3a169c33c872911b2224a01cc52f0c6e0e2408f8b3f18be2d0c43a8869141a1ed43ac88d902c22a3410182e30e52004c053803904fa16741978bc891c706dc0df84d114490de6026837891bb2dbc18248998bce21fa448c53f0e5d21de11e80c8909f08e44c180c88ed3150462742ab8c6a213a064c2d105560a444c7826101920c1217bc1110242047c332826305ee1da414a485d8b7217142f2876398c6102a03fc7350ec601fa427c53714d106960d281c48cdf19e433d861116c5075e286884a83ab0d041a387f480cb06e45cf8191144d0136070806506e6213c0eb81d50b22088442e804d0ae20abc34082ef0cde0cec029c05303410136070806506e6075c0ea8591044221dc026857290ef03841b981d703aa23a2026c68105220b2417885ad009a068419d485d8b2223a433182f10a7e0abc3998ac70ae5216629983af1041213e0ea80e100ca0dcc0eb82378442164411b8291052a08ec050804b05920bba190c561165508de26e88591411075606680e301c201941b981d703ca036c06781d5046e0c84427485986e60a44480823d0d390c8631b8389023e14dc53089cd0c9e00ec44f88930e7a1ed43ac89bb0f9e3154190484f819a038c0328be485670b8417182a70f9e211412c873c846f08dc15945fd8a7e21da0eac0cd01c60384032837303ae033c06d823703aa0ace5f2853f05662b1c23e872f0a2a13d421b42b388fa079415982d30bf22242159c51508fa2a7421b41d5819a038c06780e101b601941b981d7046e07941c4863703aa184430285fd0b7221142b587cf0e920acc11045fd83ca18dc1c4811f09ba0884372869f12121ca447288e10eb22594171859d0b25075607181e50c6e0e2406680e100ca0dcc06780db03ae08dc23e811f0bfa137411086e514121a7c34181d50e52148c40441d591ba23944ad87b503aa1c3a3dbc535032a1b163948aef040517f607181e50c6e0e242fe86a30a6a1d8439445fd81c607942e285b90c6e0e24070806506e6033c06d85fd0f2e1edc3628ba90d96234a3dbc0e303ca18dc3b0c8e10d97259433b46c583ca17142dc88290e461b243658221134a213c300c061131517f647188d5175220a438386c50e4507560ea850d144a07ea2c9c6770c0a21142b587cf0e920ace08f80610322058c4d48773054e1ebc5f1423783ca047c1b985930566088403c81630ee61ddc3bd896d104a22742fe8601046e0e2433b867913520b8c30886050b760a64124856b05a20a543a4823b006a028211bc6010a82)) (q (ReplayFast.packedGroup 6 0x20740cc82310912212c0e3850b143a095e24c81da846314d41008203038e12b42598744833300142448535033108be0bc81b882af06540c8882500f6037c1c982a3124a173c118894702ad06761a9849482f706bc0d6807b0072079408f81630ee626ec4b687af0eee0e2429b8645148e04b4534844f040226a40d889eb08020ebc1a9893d054e1f3c3c487f105fe1cf40ce817b045e037c0ab42558c8a01ec072815f132a1dd43b983b10fb225b44f58254830b2774467856b02ae06144e1425586ea188c51541ad807203f40d641b1823e1b14069825705c106b60d881af035a01e410c41b1835e06b403c84a6835b00e40f281af0712047c12c804d02c61dd43b987770f4a1ebc4b6882503620bf417d81c918aa07ec29a8537137e07240f28191054607bc4d2881b04aa25640d681d884ab0e4449e8939046718f461941ef8a1605e40ed41b1823e0e2412c803903ca06bc0b187730f5e1ddc412896d0eea24b43d281b1009a0de411984b10a2214d40f781fb0322064c15187f483df14d429184790f2607941c481c703de12243fa851f08360e4450882550ea20b8c1dc863d1249106e0f2841b0855147e27d81d3189606e2288c2010406071c0c9819509121fd2258c259094f06c4110441b83ca108c2f2847903ca0ffc206841b105a129c12a82e30ea2189c61f44a794e20782244c8311096142c1c7842b08461794206432f872218842124233823e0e2412c8039035e058c3b987af12da14dc3228a4704020b8c119832d065d0de608f838904b200e40d781630ee61ebc17c83790a6e1914523832f046608021bcc03904b206c415a432f835e047c0b18773137625b43d783890a6e1914523844f05c601141d8825b075e1efa175c2270521096601c825905730a8415a42a3903a212c2678a1c854300e407e41cb86a617cc3d081ca84b300e40f281af023e058c3b989bb12da1ebc1c485370c8a291c534844f040226a4171840307660ec41a9832d18f908ce0f2804d02ba1dcc4dd844f075e0ecc0e3893d076229a42008777104a1e4c3ba8193127e096415083e5099e1d743f98a25109608cc3fa42a1925a01340f282a10afa15dc3f9850b157d0a8640288890bb1096626c87c3173e275203fc9210fa5005649f801500fd074628786230e1506de28781e08363013401c81e5023e14bc24441af807203f401c8181890e25fa032c6a506461b6a021c50d094d00e601c837903020e2408f863700860b843f4877b00ca05820c0c389023e18dc02182e112da224c3f488070ef600ec0c089cd0556280c33b8ca902c217140bec0ab0bca0baa021c0430f6d0196066804d0a3e2662021c1af0076060431b82a105360a7c1518065008601dc1a487eb16f618543e388970ce5019608f83890c6e00ec19781810b72171455989250ad61e7c490806104aa270c03287950f1e25ec3d782b880cb0d1c0db817d1095010e15182a1053e0a6c0d7803b0c6e0e2408f81b100c2010c12c81d10f3e019444f8a0d0f6a0ae60ad81fb009a072a032c2a303620954021803b0c6e018401a82a10536047c1c4832f035e0de40c08039139a19cc30c82b90a3a056c4cc87730eee03e43d7879300ca07ea0e8c1d5124a1854339889f141a1e643da81d102b506c615182a1053e0a6c08f83890c6e00ec19781af0302248446681d50b2615942d381b10a22166446f84b1104a01e426c89ee8b3314dc48045938e9224841978bc9124a1a9430a86730926225c2688c3a89630a8c150829f05360de401d80390c6e15942d381b1096114461c48510836318640d8867312ca22f2258c1d5119a18dc1c484b111b2144637887228963147423e88b50db612e463f42a385420a7c14d81af0076060431b8389023e0b8c3f4896d0fce1dec44988e1054619cc30c82b90c2a056c0308921119a249437886a10e450a8e31b811f07120b8c3f487b30fca00ec19781810ba216e42e28805124a206449080610322291c1e087508543047c150877b05660582150c373113a164c1b84065950a238c03281d509a2212a0e8c1fb03a206da0d7c6370712047c05481af05c6095e3f4877b02c106be054811f035e1dcc0b041b183aa249412b85a70fea1a2436a41af81520a8405982a3053a00141bc803b030200e431b8389023e1ebc46c81fb09620cb40d78c250ece06c440282210b8a1a2c1a384d10dba22f44b286730c220dca0d8c11f015218dc2ce8a44835f0cb431b84b10f0e1ef40ce851102b601dc0d881a9035e096c2ce85a70db622dc3d281d906e1144631b87770ef61f1c45c889d0a22096c03b83490ba60a343398583108a24942b5888d1096270c31284d117d914462ce85a7147a0dca1bcc03b030218dc1c4811f06f205843b9877b0f5e25b444e82e105c619e433b85b90ba61714303861b100a15ac3de89ab000a02cc4e2825a86f30394159c04d06e100ee31b8389023e1edc01d889f141a1d6417182490caa10f4654403b8f6e060431b8389023e1d1c53083790b3205843ba8773125a1ebc4b682e105c600ec288865103f6080c29a82b28ca32894559850b0bce17cc21342b38712047c31b80390e8e1edc2cc81610ee625b4170835305c629841bc803b0a221ebc2ce87770f261dd44968181148e080c29186510566179c2f98a8d084a109c03c83db03a606e2159c845124a) (ReplayFast.packedGroup 6 0x5e43a886f141a259464f84cd0936249400b851101c204640b18061042d144600b80dd179d1336317832e802f005c0b08165003e00dc08984b180de2482253c62f0cf1126e30a85c50cf5005e0968b0d002d10f659d8467079603e421e449594862e12246c6db0dae17143bf448581fa0602211cc4d03f90bde4c584070e85086608c806102b907062c882f0810f08e411e8218802f007c04382f70c32005c59f8a5709fe12fc4d283610eea1dec3ec889d193e19dc33d862f03821d0a1b0c16102ca01b41584017803e005c0e7836d131e1adc5374017803e021c17b861914762c0c26b80170a462c6c2ad8add16a613ec07c837f167611ac1e484230d7e1cac21e846705e6104c2088360887b11ac0a38457099a003a211c46b131e0bd422b8aec86ff174403c823285ef073c1ba408790ea28340b081190226007c0b2806d0e92017c437896510d61f6404386190319021e33b867b0b2e021c0e0c57d058d021e2b585ed0585007e110821701fa0704043850705fa0bdc30c801710d621d43d287d912b628340ef81e1058e2ea40b081c7061e007c08c8780802f215430c8507084a0ae42ad84c9134a0a840b082b103e2005c0ef835d926a0b1a150c6190eea1dec4ad889d054219ea17eca9712f61dec437889d0572156c264884b05fa18443028b63065e249217bc853042e0884043850703820d745798af110ea283417b435d847a085c11080870a0e07042b982af0d02263c1778c0902222bc459088f4810f021c1b942198cbe097a0d2c50106f1021e0438875141a2a5c0b2805f031b2d8414a409385521f542b54087844203f40e082170572024c26984c912d6302414b835d0aae14144258219025a021c4c7818d024218d45278a450ef617142dc889d193e24920c6c96b09a612e42358717031a069210cc22101fa070404984d31812132415c821886bb0704110809309a6302426480fd057214bc10cc35d16c21dec44e83788127070411080fd0572085c52b855b0ab20d7428087750ef61f6444e837916362d8417882f50532030c15e809304310d7654b8a4f02c22d8464441c3949e058432f8ac48383088407e82170382070c096837f1526263c1ae437f8a5e186442a842500be21ac552829686bb22a459641c386ba070c0e0836f15261adc361802886bb070c11080fd0382085c21e885484b32a5c3ba877b0f4a1f644ad889d0845070e11080fd0382085c0e1835d16c20c5c12c435d83860c040e0822101fa085c54b87750ef61e943ec895b113a108c54941c386ba25ec43781c286bb2a5c52786670a8a0dfa0e1c22101fa070410b81c315260c14283842515ee0d742ad8523097227c458d88ef1695070e18186b704ce0dec36185730dee2d3c396872f0a5a17e427486e50972070c2708553052e22042468505086107061108217090a070454b897b10de1a041b986b70a0e27dc37241c18d02263c35b833b03821b92242c12d090a21344748572890b04b41b982210a5e1a04242898f115112265b08b2c85ef0bdc1318b0a890b088410b842510ea283443587a50dca141c0f081730ae219b44c7833915760714157805f17f20bba212c5070aad108e30c85870c6619da20dc1c708150dfe37089f086f32cd44d2884b05fa18545b18743065f16e433c42fd8cf619dc2e28b62857312f429485588543141c48886cd0e1d09ce3e8868084b31c6c42a425580be25ac50f409d813a0a5a119c48502c908c61b6898f058e086611382928397262c24d89a4836b04843c589b0836318a449241af8c6a19da0d6ca410ced066633d8c9f194605fe2de892482bf1094213849b073d055e0bf80fd024203940c0807b02be1dd449681570332188c55f81a78a1e08720ccc0e5025a03f40c0812100f6057c3ba87d9030a1dcc4dd81990e8614dc0d3822917fe276a0d3c0e5024201ec0af87750fb206145f588450f9e0394090807b02be1dcc4dd87750fb229a420182a90579066629b863b080229a20c2c22d0c420b1a0bfc0fd0a6e04840728641030205ee03d8c5082af03f409080e500c6057c3b98181137614dc601412d823e00e40d781ad00f6058c150877312da05ec096847902fe055c5ca89ea82ff11e45ca837e82af00e40d781ad00f60a840968479023e0e240bd8157053a2e544d44157807206bc0d6807b054204b423c81e5023e0e240bd80e502c61ddc41287930ee625b43d78775125a1e940ab85230a6a05fc19781a7084613ec11085630972087451c81990fe905fe0ab85350a4600e40d781ad00f60a84096847903ca047c1c4817b01ca058c3bb88250f8e1dcc4b6877507fe05fc0d381850b8619fc31389a9053e318c2064185830a316a0d3c393071e27744258232830b0f841f283ad08c2189c11082e313ba06d4139802482ff07942ba85cf0722069c61f83e082af00e4150812d08f22e541c4811f035e06b403d803903ca058c3b987af04060804096817b01ca1ddc412896d0eea24b43d289a905c60a7c126824f123605fc19789dd124a055c0cc821882ff24b43d281cb081a066441687f5124a1cf41c8817f004904b601c81e5023e0e240d781ad00f605ec07281630ee626ec4b687af0eea1f643bb85370c8a04b4534844f149a095410081b113d6246c20083af076228440c2862115b50866150821882f705ec01c82b88333))) (q (q (ReplayFast.packedGroup 6 0x18642cc4409843e021406680ff14ee1024271848e8813079464b840917b10c0e238892b04c22d520b3c083009611c4208830316aa059c5de8464881318644394303882202640428083043e08440f2847102e224ac5a2813d060600c421a43038ae21354463829304de0c0c1808337026e0dec32d41378c6e0d7204cc08308e20ea45cc8b448107012c042847103ca017c04c88e7010604dc209840908ca148c1d683cf0b662a4426a85d117aa28ea28fc191037913ce238804b01fe2d1445d445b89b22eb222bc5950ae510ce2e3878a8813012c2388137177d0f7630c866886ab2cd428089a510962cdc33c867b0c2a2d8a190c05b16a9012e04281e5009616b41aa85d10baa0c841ee8a9101310f7604281e506aa175402585b105290c8604281e506aa174402585ad0642157c3724321809616bc23883208753040c0b8432187520c8463f43a9810a07941aa85d5009616c42388b4508b6059c0b4843300620a4a1aac355043d0d76297888e86ab088c0f28627010a13540258661111e16bc29184710a5e04fc594428784ca2a4a12ec24f050d091e17182e1049e2fa2046c25d0e9615aa040c8650a71014628389b28097020412386bd0c4e021423881e5011a020c02580510baa2cac4d684d50a46223a046c081048e1af4313808508e207945aa851f086e13ec28a84e909aa26b42ad8b4510de023c4b2871a8103091c35e808508e202344a08081168a03d428f8b25086d091e10f8223048e03fc5a2810316aa1af4313808508e2079426a818f06aa151c4d683ad00b610c41c6888106ba1754149435d8cf20ea41ee43558c4e091c081808509aa2d5407f8b45031e1af4238835506ba15144d683ad00b610c41c6888109aa0794149807d0e360f7c1d4c75711390d760f286270cd6063c2b783a886ab02140f286bd0c4e11c458d888f031e17542188261183d091e35e8627010a11c40f2843709f614541238b45043e13542ad886f12ca1c6c28a818f1731091e2388170831f079427d85190ab6040630c89b6810b11c422b86bd010a0f2c1e4845f16aa10dc21a80af89de0e941d1800f0ae617ec065408588e202bc5a28084815f0244571408588e2021404d83f702e2040c1d183a501360a5c18b8246810b1af423889ad0a8a13cc27485470a7a148c22b821f0f2e1e7c0668b550206040404283f7071a0e8c32f838903ca00d43138355015e24540ff818f03761e443c787930fb2236443687270aaa14042838bdf15261f2418f85690bc628aa0c7c1c7071205e40e9893f0aaa0d7443a86ad066502be1aa865f006a189c0f2818f032a017412485b10ae6177c20485e91746076405781790b9216f44e945e98f4a21ac2ac4409832a064c1c481ed038e0724171893f08121f943f485c90b7a1e4c2f4807316010d5632f838903ca00d43138343067a1e740c781950356017412485b10ae6177c1aa8ba303b202bc0e485c90b7a27521aac7a30f4a25b446c886b05ba1c9c2aa835517ed1e761c480350f3a24540ff479d867a0d0c0e381c9144e246c0398175004a23423cbc47109720fec0428b550f39115e35e879708ae11c423283cb16aa10da3cbc4e908ae11c4610445788e22d1404880ff074a0fdc22e8457185918f60c8897886bb155443588750f4a1e640ef8bb70c79039e11580e706ba2eda39cc84b16c518f60e38a27144a17de0bb81ba8813246c14387cb0f2e257458081bb0aaa01cc2808a2481731f9c16e40af83ca00d437e8a930d060c7c2fb80af099612fc42589a5124a20bc1278409017224fc4c5807304560a2439c87ca815f0e240f280350c7a1e8c3d387a90f4a25b446c87c712ca21ac39386730aaa02bc280824911f21f2231ec38903ca00d4430863d0f921ec444986728c7b21840f28035031e065402e89a5049220bc20480b9144a2e1c039863c8f6321841c487c90f1e21a42aa87b111ca1ed40ff81d3037206ec0398343144d1ec61c487c90f8a1c9c39487bf11921bc41ab81d903fe05d43d887e7015e24e43f547c98f5e23640ff87270e52072437888c90f7f1fc43548844815f0b74171829b015e0adc3788289119201cc39e47bd886a11541fa47b7924a1d0c42588af18e11e8644a889d12b625745d4861f0aaa2f04492479f88e21e7635e8b2512751e56388872c8f1716ec49247898cee19e465786050b7a15aa3c0c9b7146d1dfe29786370dcd1d76296855310d621bc3d2884303be113c22681c714f11d1e4db8b3e8e8b17cc14e840a8cd3141c4b34245848a15bc5b4433b86760bd417786b90bf619a2391c67712ae109238dc5d50cf11bd6097844c8dcf175444746d78986212a36ac6931096229a363c6e711b91626010830f0b122f2a24cc505093207843d487a5107221ac21584970aa5126624c84a312611b163eb8893145616f44fa46c3880218fc226420b87a2015c02c820a830707840ef81cd12d21e6c0c187f08d7f0af462c82de8d4b01e454f89d907c5196e37a865b0e591a2e15680fb05a1194658982f08c7b17e411580e702ea18f43d4879503b206e40e4819517ed18f63ed87c917be0b1c15e82890c120a6c44345f9845217e231dc24b067a25dc55145f9868628e44ba828c8bb319ec4ab85588b4f1be43964599936e15622c9c0e302c1147e2d783ce8a23144406e898a8a2305840b280371861) (ReplayFast.packedGroup 6 0x18e44b847c581120f2c23583fa8a271fc428947bf85720de23d8caa10e65030e17a80c305e11e9e31a81ad0ead1c0e30d82328983143438181d7107e1304369476f8b26109408d886f0e9225943c441738c6e2d0c33c8a630a4e227c44e80db141a25740b94131800e1d24490876f0ad62d8c31881308f3f141c488896715fa21d443786110c0a033c06d8a0d12ca1d4c02086790f3e0f8a3d1c4af13491e860a182ad05dd01c6038802307c91e7e2d0887e8f3b033c4eb44e18046037416344df8972137c270807b15f51e5e295812312a232043b9478d92a225f45dc478181b6311a386c1e11572059234ac50501c6041631b8677112a227c44e892d141a2574215816502c2156c2ab8019092e149c08246698a0a186c4dc464d84520af2325c29f0de5188e29586350e4517062e08bac8933186c2828557093221ac43787a50fb2256c4b281e1058e0c3c4f142a192f621bc150420581c6185c102461993be290438d45938a0e10945a189c910ea21bc2de85c900c601bc13e8a0d0eb225940b082df0cee033c44c44c78c2e1e0220cc6270c6e27c21fcc6230c32079203fc07f05510d8e3138637047d0b6626b855b10de259443a87cd0ba601dc1a48c6f0cf20b64145430581c2295448142e9869e0b82167c12100f228040ae817911b50b2629e828588e6158a12ec84b0daa22c4114825d0d65090e34a8a0883c7093c2e0828a838b183c2008426836f1284386416f8a4a12fc2a9406b876601ac3a6409d813a323c04e816f042102760e2809d03ca0dc40718177036e14140f087a90f4a25ec435855b09aa254448141b7842a07141b8817703ca038c04e811f03c62b0c0ae87750f4a06dc1b941e3813a047c27e41c5841e03f411041738ab6058c2638105988e269207bc97b0b25027604e80f70cfa25fc24584870442192c11e864d052e0a440ac802711e103de04e81e5050a28544bf84870cfa189c32586570aea085403d8121044208741a180e302ba28043bb879304cd027604e828503ca05cc48181050cfa192c32b82430a5603dc16782c909c219a20b9c97f050a1e340f241058e6e240c04e828503ca0c1c33e86570a5603dc2708363060a1b9450483390d2a140c51b886b0f4a041416882ad012a07140b981e301c60782082c2cd09c215b418286e514120cdc2c682ef13f20fe402b83d081ef04142ab8875141a2b5c0718778813b0a140f2897f0cfa192c32b8659047a14ac20c809d05220c1c4c782e9060a0b441b48a7b01ee245c51b40f785d2098416880cd03aa03da279c5d709e502be0578466846308c41b8443d88d610f20c7c18f0a29114e23589f2817b114c05e478b88da24222d8c50b0b611dfe0908a028ec314ac607475b88da23123abc04d149d1ce623688ba8e63199c60a472788da2caa0cec0b30339173e1c885cf07c90a164bf848b04360a1410846ad8c4e18e415682f28d2f19ec33c86170c72012a335c31705a119a6504827105a1059e2ea8167195e1c6c31987428cc3185c4a5465b8c0e2cca327c605171219da2fdc5bd0c6219e2053c1e103ba029c0e645f78c721c6a247c69f091d17a60f081df016a24fa2f1c613142d16c61c784cf02f21fea2d7c04b0c3618dc33b889d12ba0d4459f45a78a5e169a2d6c1410cbe0bd22d3c6370ec22fc22b8c5450b4e1a542b845a797b21b7a05cc383049602e4041457196961ccc3988c7688e30e441c7873888b32abc49a87188813208c2104049825201241268b648667019c0948191049a1d32190c0e717be0e7a0eac17703c102161c1833d03260cca041c383067a064c125875a809711c4042804b0106075419080ff168a32ac204821f0a461564437875300fa07942ea845889e701f41a48a2113de0a2a204c32108e2012c07f8b4518410c861908210876f13fc42543218642002404281e503aa020c2388cab076e13cc3bf8141081205c22afc697151113ce04283210012012c23885450d7a1bdc230872b0b660f3a1dbc1d5172e07540f283210022021404185d50436087c26a807d0ab621ac43a886f12b61e643a983e507c613cc1db8191037205e42af44f3810602140f285d5064200440ea821b043e135403e855b10ea1e64437875307ca0f8c1d68aa314721ed4435895b0f4a012c2388a2709e614a40ca81fd022229d2279c1e509e6157e5e985558c2228c2279c17903b911661f183ad14e9102628c890a86432d140258471184211c435e8c0c8607135403e828797aa1562133c4cf02f206fa0fcc5411841075623884f31761059e31686050ce50266317862913a5020e10d82230096020c04c814106060bd204cc09901060a5209ec8af120a0c9c25089a4813307940428083043e084426a81670ba202640ea862d0c6604f430c85070f4219ea09ec1e5010a020c10f821109aa059c2e88137027a14640fc828716a907e6041847102e2116421b413d809607e45a2813d047e09bc2da85a711e60c1211fc3370e6507e6025847103f1075612481e5010a174426a804b08e22d7433c85230a52227c44e879912ba156c64e8b5f10960754327811103f305c4190846883ab0e0c1be81f9138607542fb416781320214041821f09aa08440f2804b08e2059c14b829504920c0c204817102222d14120823f0ae6099c2da83050dbe1a742d3852f0c6e0e2447f85588a73)) (q (ReplayFast.packedGroup 6 0xab40a082ef0d020cdc486858f0dbd136e158814108ee08444bf82230096086c282892b019a03cc1e583f7071a29d43338b3f10d624b4215861706e50ac623b804b0562026c26f829704762d1450784e102e10ac623b821112fe088c025821b05620dcc30b8505003e2eac25c8967122216f42e4886b10de1e944ad89650cb61d0c26d81c903ba05e417d89e289c30f2c07944df813608f414b44db919621ac4ad86028563012c31b82110436088c2978505098e155c4378965056219da264c33d068613e21a6c5bd0b9215aa17cc2e3069a0b7a12ec25d05f21b5225ec86f10862a0a25dc4d50dcd12ce2e98b568953007c26a80fd0a720dd2232c47f07ea119419e89c288ff0df44914465851a0a2c116822b049627741be89c287eb0d0c588439d845a2b8219fc52d0e450cd61fc870e861b14cc4f242e58bde274a12bc86f1086113a110c74b0faa087c172804704b5087e05b82a6842f18442e28670803f007c10f420f830e012c0e9c52d0c72223a0c3c5050c36259a0b3c52d111d018e33186e2803f061c12b816700c6083c11080fd042e013400f84df061a21bc4b2833503a60dca19ac167041e088410b804d003e018c0c3825709be0c3443a8a0d0eae090c32f86e2861b2cfc2ab8b1b0dc5095e0c3816700c6083c11080fd042e013400f84df00de2cfc2ab855b0a4614a458d89f10dd2095c46b8cad07f21c2a12bc04d141a1eb40b084bd03e2095c4d2406f809a21ac43a886f125a28344b2816102ca32bc08c811300de1f443a48789061a185c213867b0bd605fa186c86f12ca013443a8a0d02c2044c08c816500de1d243c4862700f604443ab846b0d7a119423383cb05fa074c2a242fd88d60424576418782ce018c107822101fa085c026801f0ba630ac17e867b0cf2061c30886050c4e0fe430b830d10d621d44ad8a0d0f9a1d5c0b081650232044c03787d10e921eec49284cd08fd0c362ab855b0a5a310c25c87c502110bf644f889d141a257425e87e6830f083c1108217009a007c07e80631856174c33c8627030e155c43a8a0d0eae058408882fd08d60c3400b87ea861b083c1108217009a007c07e80631856061c2ab8875141a1d5c17e846b02c204442e986790c4e103a17ec20f042e013411080fd003e174c158867a830f083c11080fd042e013400f85230a5e061a158c61b06e5061e2e986790c4e31d20b3c063041e088407e8217009a007c54b897b0ef621bc44e816705fa174c57882b90aae156c3f3867b139a19e429184b909921784313863306f21d0c309846b0c9a310c2308469085e27e41fa4167841e088407e8217009a2a5c3bd889d12f621bc0968063003e0ac40c3855f084a2444294830d134a1d9c0b384da861b013454b897b10de24443ba87a50be9061e107822101fa085c0268a970ef622744bd886f0ee625b43ba87a5025a047c031801f030e109465785230a520c3433c86770b7a18143a18c22861b189c3708418830f061c1b942b1830e083c11080fd042e013454b877b113a25ec4378775125a018c00f837304b310944888caf0c2e19dc2948b631096125c2154187841e088407e8217009a2a5c3ba892d00c60964158861b030e10aa170c29f0c5a0b820c3c7d9041e085c026801f1516018c3d2871915260784270831f0946061a158c20f044203f410b804d003e018c54b87750f4a1c6412c897b10de1dcc4dd896d0fb204b408f8a93168203545ef831f0ab614b431c86bf089a113c14f8745095220bc61141c387920fea031c30d0562088410b850700c6141427d820f01fa013400f836f15260ca40e9889f113a28344ae875702ca295c02f807b09721af42358b3916b610c40e1802f066a2a52194cc4515121adc3318794861b0ac411082170a0e018c282820f01fa013400f811f025a2a5c3ba87730fb21ebc4dd8a9316822f7c18f852d0c7229a42278c55061a12cc1dd81fd1456071c3048762861b14042828b5f134a270c41782290e8a0af2158c221042e141c1b940638442085c2838373041e088407e8217009a007c2e98501056219ec18687bf00c50ac644f889d141a257425e82b91349018e107822101fa085c026801f0ba6140418682b9134a12f43bd889d0cf2083c1108217009a007c07e8501061a0ae44d284bd0ef622743bb88b90f8e1dd43d2884b1162229c30a86090e862d7c3c285d30a0e18bc2cf85a3073a153c0318c4905120a2c529833f0975018e1078221042e013400f8501134a12f43b987af16be202c037806305621d245f781c7065112f60b0816500de0ac2186c6150c12174c2838501009a21d4437886d141a1f344b288b902c2059433c8119022601bc34982b10fa212f445289250b3e0c3436947eb8c9a29d23f3c2b9135e156a349c50116be26943a4874300de08ac2d182888c9b0f2c0848b388977270c256c1c903b10e764e7830d8db60c3434941d38a5e01346518c9f0f96211440089250e861f3c408864d02261f44037822b02ca287c3ba877312f61f643d7886f167e141428089a5097612b41ce802503a607fc15e8381055119363e58ca3193e21143e787430a5e01340b087750ee625ec3ec87af10de2cfc52b8501134a12b410181fd07020e1c0e382a90c9a276a3e8c1190226248223fc47f194d1f2e2de84a688c711ac23144d389a617444b347c98a5a) (ReplayFast.packedGroup 6 0x5943c0816284d718dc2c98425022a21d43b78a0d01b605920b4c677195e1f2c302892480df12e426b8bab013a135403780f306e6025c26584bf04d61204081816902e22c8c048868b04e228220b4c481044a05a438b426b8c6a14ac281861704de21ac437886912b6259446c86710b7a172441487050e421a0c247406f8972135c5d58373012e027426a84cb097e01dc135806f051e11ac35e83fb07fa0f2c1d1865f05f9050e2978503028628da037c09700ee02741b984cb097e09ac037828f855e0dc20a1c28f098e272443a886f0c5e18a40a142af8c2e140c071816504661dd42de85c912b6288a135c52b0c6a0dc4083c50708a616f45a1406f86e6025c04e81070a5e0dc4283806f0849041e26a846b04d6025c03b84b906e60dc4283810707460fcc1e58c391105041e2b9865f055e041a135c097013a12e41b984d5099612fc2ca856d08520dc4229865f163e11ac1e4826b0056027a229c6230c2218144e944298b2a01dc26a84b908520e743088605006110a62b6800b0cbe11ac1e4814714e90e9e32f8b1e873b18d40908a5d0ced051e0f58b2708d60fca0a1c113141a25941d38caf10fd041e4c982f2812f025c08384d504e60f4c15680fb0b220bbc0a18105839e0dc207dc09b04e5025e25c84d709aa041c5d58105012e026c64b8294812f041408384b909ae2eac04b80fb028e0a5419b8680828f017c53e8c0a820b12e426b86e4812f041c26b84b9012e0a5c14a8239047a03ec340833714d503ee0838372812f041c1b9809d09aa041c07983d3012e0dc407d8147010e214a07dc4d500722c74082846b082609b41f580fb086909b62a38462820b141c07186170209041e26b84b9165a135421484b909ae09b4083839d013a017c42a8a6c835f0fe40d7889f141a05940b180dd123910a625c84d7070a09b21cec09b070b0a5c504831d863a163c34e410784da0fe404e81070c7219dc44f8a0d073a132c25f89a5060e0842083c39d020e09b2183c30701a20374623898b00c2058a083c09d07f2135426584bf09ae12e45048683020e153c29d86370cee1d3c44a430782ca05840368c46820f282434183f9020e271c21285071319041e372869f141218dc26386771126227446c895d0e521c842128557070a13ec62e83070d3a163449d810708a50e7613684d709720e7437243ab899612fc44f89a5141a0cd21cec09d07f2135426584bf09ae1a7c2d386b5193226941ce8677113e283419a821b067e00221cec6270c722d8c2a285750b6e27c219aca97165e260c068860084db135c25c82b0830700e45b8409d89aa132c25f84d70972079407e8a090d0608344bf8475013a060c48f826d05632cc4244426d8a0a0fe44c6826e813b19f431386e50d3e07945d5852b06e609bc04e886911b21c844e88c5c8307135426b88ed00ee25fc23a867d0c4e079407e820d01c6141425f84b902ca1dd43b987a50fb224b44b6826d048623f40c1873684df14ac51b4183824629343cb89eb0806060a136c50509aa132c25f83f901ce0b1c1168acd08550966408839e82db0fd4146839d0515043e4bd886f15b902164bd886f09aa2b72006c0f30012043c00f821b009603b428783f9001a05b404288950f4a1f64496895b0e3203541618ba903a20d7c2f8842905520c8440a87d282db00340a080f30012043c10d804b01da11dc11184990a4614bc58d846905ea0f241e5823f04d9021607983f902da0022006c0f30012086c025810f01da00343ee87d91076257444a8085044505b62e9867a810b143c12c400d81e60024087821b0096007c0428223001a174c158400d801a32643344085821e086c00480f30096021400f410f88ee25fa042c0ed07f20b1c116860d124a143c22c89ed0fea23345b185bd01da0fe428784590ce6225444f895b010a074435586f2801b140c00687dd0fb62574469855b1932043a006c6330c5a140c00688d311aa25944ae8ca30ab600c664c8924801b18cc316800d0a06186c08788311932156c4b3886b0b9224b43a188cb114a0cd40188691094210ac21080d9081900c617d8030821f18b4281861b16c60cd4651868d0b0a225444e892d12ba10ac210855701b22a62018c2290e16192c15f400d8c6e14bc26340098436026c23b8009009603cc108897f044600340188295052e098c4c7822714ee0eac02580f30c361414076847707fa12e4087891110d621d43ef87a5058a1c641af8a12821f2af42b8403192fe186c28280ed003e135c2ad886b125a10ac1c68c10801b012c0798477013600245a2897f02e2043c060800d0446007c01884d70cd2189c31b8c3680630a5414b8a77005b1b7c19b85b504dd002604d80f308ee0024481816d006200b449581710422088c1fb83c908be117414a826f0b5e08fa158c4d7041d05b604d829681e711dc025801f0436088c4bf82b109b603cc0b68171168a2e6423b801f0096086c111897f0562136c28284d70ab621bc4b285d30d2e0dca0b6c50509ae156c437896510ea1f343cc805f01362c8c1a485d30146259c32d81e3037e184c0ba8b7c81e7088c23b82b1003e05b407944db8446012c10d850508ee0844158801f09ae156c43a879909b624ac079c93701e5136e26b805f01362c8c1a480a314422b4c0de42b18562050426d8b23055a138432f82f289c3))))) (q (q (q (ReplayFast.packedGroup 6 0x20603b804d02b5002e31b86390c4e007c18584190a82088c03b804d023e056c3ba8777125a2094229808105ae185c287842708560ffc1c682a308e6137423384610796054400583fc85470c2c31c841904460134229801f00ee047c0ad87750f4a1ddc3c9882501020b5c2878719125a185c21587730c6618b42ea8a190ad62d8c15183d508bb28e455189c285470ccc1f184c3054510b62338461075a015c1998c1702a10b5e31b86390a82007c23682d7085a313a16bc46d10110206229801f0c7218dc1858419044601dc026811f02b61ddc3e387930ee61ebc319862d0692174c4d18a2105160a3416b824d01022ecc44d44538c4e18e431b84190a8231d2216c4b90c7211b403b86370a82189c2ea83e308530eb456c42858a820a1220cc30b003e18e4018841900961414214800d0c2e17544b344298c72106402585050c6e10a42b8886f0ea6259443a87cd0f3218e420c804b003e00c4185862d0692174c0bf81870c7a13cc0794429803e00c42ad4419803e00c4185865512f621bc488833f8c6e18e42a2833e861718dc31c854b08320c2c37b43ab8c6e18e42a5833f8dee1062185c01f0c6e085401882110c72152c20c86e91222141c123830b16c50cee00f803110922f0c4c041af803e01dc65781af0e3619dc1fc86170c0a249419f810b067621d45068163024629fa19fc1af195e19dc30289251062185c33c85d30e36007c03b830b09ba11f410a8039009a047c65487750ee61e944ad87af12da0abc27d81d70ac60654291854113f607f405a840a855f32bc0d786770c0a1d0c33c85d30e3222944658c2303c2124437982ae8617007c03b80310a0e24444c08875022a046c506892101b60c2a19dc01f02160874018855b0ab213ec27f893b0a4a212a19cccaf035e15ac3168788861705840b28115023612c2142c517050903261fc82330cf6259c2ec80d1113e225c27f8a0d104a01041f185110f45013e2b6823d052e0a44064804f02110c1654986b70e5d043e299844c81670d4c0598968810b0c2c072808512a2007c04e810e810b0c2c00f80fd041a25fc182808508e90c2e00f80fd15ce00c4281855b10d61e9418581b303c20832185c503003e00c42ad8875141a2b9c0b242cf928a0a5a0d3c5370de903de185801f01ee08542818031041a084407181e10f4a21ac56e40f78616069c19c80f7043a088c07181e10f521eac41c88d5059e185c64542cf843a038c00f867d090a2854483862714320b3a07bc33901ee088a19cc01f034e00c419c80fc81ef007c0d3830b023e03dc01884fd0673185c2ad8919191503de08f821d01c6078407b87a8834f140c0d343378f4a07340ef4321822205840a0431980ea1a9a104c6350411037e06f872486030984045829485fb18ac25542478c22091a172c27102ca0584036811712410abe0bb894c851f15ac31887888273004400981630902026c09c83a881df1db4077874904e301844e0426d8c6218ac3a14259933e1dd2123c86b10de256c4b287050af219ea121c65b0cf619dc31985dc8387148c2978c7a835f16f4319867882ff184c6504169809607945a5803b0cbd00ae23583f300562c742a389ad085a10bc49d4145828a09b20a3c5f3058224a41158258827f18d43a3410182021092083c50512e5025e072870280df1854116858b13e9018e28280e3145100c604b809d09ae12e4037806300622dc41ba8c9b042100c604b809d00de135c25c83f90062041c2838a090d061c3c46989650385041e018809d00de025c26b84b9138e086c1fc86350cee22743bd84cb097e01dc60c81ae806302740378063012e1354018804b08d601dc42a8107019a2142083c063013a01bc04b8031009601dc42a83f909ae12e40b2877b113a32640cc89c6806302741fc84d5099612fc26b85030062086c09f847701da12642918107112a19dc313846707fe109c41e88390fbe234c4f689e2820f03b43ec892d08562f4419040318a060fe403b80e5153e08cc3ba877b0b7a1724496889d084e19dc2f5803080c7025c04e806f09aa132c25f84d70972041c03183f914121a0c0b4800d00ee21540a380e5153e140c11987750b7a1724496895b084e0b94382416982d2135c25c86e50d6a28240318097013a01bc26a852d0486086c0bf80ed0931090e1fc80770242058c3bd889d038732646518677030718c4315892482ff1204556831907461a720a3c51b028e0f2c0b5c0f91275051e23583fb07e6002c0a383a30cbe29d20b4c09d00c601bc1fc8107012e135426b84b90dca282409d807710aa0e740a18169060219b426a8077028611ac25c8429038505a628d8c3d0d3904ee00686230435018e083806f013a135426b84b904861b94031816915260ce435c83370b5a0cec0b5822502760f4401541698972135c031809d012e326c1ba410780de025c04e84d70972041c0c184b909ae025c03781070dca1a7c04e84cb097e2dc431b852f0712169c5f8861b0c2a23940258759025e091c4d24107813a13541fc8107001a086c31c833e820f0eac0bf406f812e027403784d5099612fc26b84b9020e09c401c820d02d20dca138c4b909ae2eaa135c5bd10c505fe6578c9916c619dc33c860502fd041e079821104362eac31c852d020e0dca0b4c637099612fc03b826b190e26940b4889f141a) (q (ReplayFast.packedGroup 6 0x276c0f68685072a29ca1dec01f06820d1c3f78ab6845f08bc1de408f820608940478c72895f14b40188558895b1f440b044a7934a276c0bc84ac8943249421984a688cb00c457243a78b76171c59b86470b3219dc294889d134a257427f855a807f00fc10843558b220b5a188c069160d0b5e47582ee807f00fc10a41738d7a1cc208dc84f094100fe10681e5003e00c403c83a7007e174408d80e114aa11bc3bb897b0ef61404412886f113a0f8c51d84af06f1046e0f2820d007e007c03c80310ba21e7c1b9403f83ca0e9c00f8079006208340b9803f06e62d04070812314aa0d5416b403f80f2141c488803f130221ac4378175023604544ad89651242193c25f417383ca0e9c00f8079006208340b985c70b760c4423283728623141c01f8311130205d408d84c7822a1d220b9c3a703ca18dc00f8079041a05cc531850716790e9e00e820d03ca007c03c80bf10aa1644018804f074e141c488886b0f4a2c24437875312ca21d4506895b00f200fc4c0864f139605e408b8921131626942198c56897f10cc33744a392be128a1ebc12307ad128e42f870e86230c442b544a1829e097c32f866510ed0d56424877b0a4a22741aa446581c229544bd877b10de22742ad85590a4e0d521ebc01f00621f021d7c3f90c6e19dc2cc889f113a149c506895d060e0e865c8855a86bb243c4e743298c5a18cc2b543118c0a0f5c31489b6842713e416f40998a5618d4447407190f61892020c583051900863e3882506120a2401183e0803b01c411180710096007400f809906921364020807d03ca17542968a3b12c621bc436875311722dac36e8021094616141898ba680e3007400f80990692136403e81e50baa084c31e86550c761dcc3bb896d0f261f1c41281bf051a2dd4038830f151e128c1d08811102a1cd43f68b631271084e00e81e5003e02641a484d900fa1754109812102c61ddc3c987c7104a2a8c0df828d05162dd450d898700e22a3c2518bf484270ebc10980410a3a007c04c846d0a82139a109c01d03ca007c04c8349008201f42ea8373042606d431a839d057627a2109c01f0082026428e846d0a7a139a0e5c8c1117e0c0c4ae8a3a803b01040f280bf003a012c31c801f01320d2426c807d0baa27a42fb889f112e1f3441288b916d61b7454780230395007600e821483970c442508ba6803b01040f280bf003e026426c801c8133010400f807d03ca175404c83290096072c109821b06ba2a2434187550446007c097863900fa1754018852d0c76216441083b108ca300433a86150e86276c25dcc55128611fa232c89f113a1f343ac895d08ca2d7c2a9435d8096079431c8223003e00c41ae42138082084c258ca890757152438883048427007c19482130132079402586390a5612ea194c1e50132010400f8329042a00ec32a877b168222742fb43298396079404c8041003e01f42ea8031065200ec32a811f0c761dcc3bb877b168225b43e38825113a18e423f83f507ca0f8c600867513b616041d887428653007c018809903ca010400ec3ab0039072e0208372803b01f42ea84bb0e3618645c18897113a046c08a882512ba0f941f1855b003a12bc0e54099808207942ea80990096088c0f280bf003e00c40bd81e786522a4a0bdc63506b9026602081e5017e007c03e85d5013201340b287730eee1dec3d787930f8e209444e83af06e60fd422f81211802123c31a853703ce19d40bd873f07ca16043a189db093307241c08200891f3114331893283cf133c0f285d500fa01340b2877b113a30043bb882502421f1c3b989bb03ce280a22fc51d08da117c25c83e50d7a255222fc46d0a3a31fa1d7c1e5008202fc00f81cf01330dd4020c04104460ebc0f28041003e01f42ea821d009a29543ba87770ef61e943c98825113a02645518a3907ca117c1f1446388da15043338ad888bf01340f2823314c632bc30285a10e8624944ed88150e32072428681d902ea0e8204cc01f075e010410e804d03ca29543bd889d00fa175425c84c3099e087402681e50466298c6578605013217ec4e9409988da1da40f28caf01310ebe0208214860728343cc8a5a8083007c02081e5006201f42ea845f009614b42ac830310d621d443783af07661e944ad87990ea62a8c1f2821b1472141c0f2855516f1117e00f804103ca00c403e85d501920412229c24b1535010622981e50422007c018807d0baa03241b88507007e24440ba898112ce21d443786050c2228343a981650082033c098445383ca007c01885d50cf20f5644e895d122208321e7c2a3037d009e066801f00f208cc463802701410d5e3138635018e119a192cb23074a08940b8409588d610d4209862703ca19e444e895d0ab612e401880950f790c2e2358436848f327c266849b0ad507b6314862f0e85076e35a83ce833f038c52a40a78d060794283891110d621d4437895b0eb225943e9870f0c9e18444928b630cf2167417c82a705bd00fe2838981014e00fc00f40a78f2621b4488403f8a0e06e401f81f712a6076a01fc1b9007e06fc192850703da036c07180cf12421cf40f28007114e1e6c488878710d621bc0cf87a512b6259424881dd014e193c17d83570e12253412386cf026219e20f6c5070e19076e02681ed03b50b5e00f803113010a8e0c484a31311056e12680670515) (ReplayFast.packedGroup 6 0x87465487730eee1dec4b68793104a22745cf8b7507c60e3408c847f0cea185430484310876104c0868011159e04ae4e1856b077216a4109411983ca007c0258079019213642e8803f003a32a43bb882507c60eb45ba838d005e009c027821d0a8211b428e80430c4e11a4230841302a22d64228404f803a00fc096804e819300bc00e803f019204b411140c9804e00bc029c6f717b22242027c223005f079400e801f007e00c402785d103a6079402785d1005e007c01f8031008600740258079023e190c5438a351952185430486330a521ddc5b18743104a22e440e813c809f009c017801f15261adc548402f803e00fc01881e50086007409686370a5e04dc0258b5d009e12a200ec02f044600bc025801d004e007c01f81e50a5a014c047862716b9023e5b0818d0186239a029c027003a007c02184e30911013e0f285bb0b8e007c018803f177221a446c886f12ca21d43cc86350a5a010c64f84a1166e22bc0278127025624840ba80750372064c0ca81f51735013e0f28043003e00c401f8bb910de259464f8b37115e232c2e384a1106216ec43488d9108621d43da87990c6a14b40138a03061a11341ec8b4d0e7e0e0435886f10e4100be0138043003e00fc0f28079009e08740268a550eea1dcc3bb877b0f4a1ebc3c98825117222740298121005e174426c8b9f1436315c0da83e31802023c33a86150e862a4c18f84a6811f1744600801f09b2111439f849b0ad6201440089c3115622841ae8718805f00fc0298121003a013c013821d003e0794021804d14aa1dec44e877313761ebc3ba87a50a3a123c31a82ab0efe0c341ff83b1011e12242b0802e811f00fc29b81e50c6a010c00f8c010cea18544928831169a0e041c38a85010f106c0ec4053809e11b4013821d003e00fc0268a550eee209428e807908be1af4017c043003e079421b843116b200bc44080a1118d013e00f803f039e009c1ba4017802e295a013c0270446007c02784d903ca1744013804b00860fe401f84af10d621bc3d2895b12ca1d4c33883110436141c5db80d50c3e24840c1404f804e088c013804b00860fe400f803f095e21ac4ad821b0a0e1c3c34188fa804f010c1fc801f007e079403c804f023e32a43ba87730ef61e943ec89bb113a021c01389f50c72171c2dd830d00a601345d78c5280a7014c10e40878ba2190a013c02700a6013c02183f9008600fc00f807919521dd43ec821d009a0b1c1138541007e0874026801d03ca007c03c8ca90ef6227411986770c4e0a441b1808680a7014c027c02703ca010c00f8079007e0fe400e804f043a01340b287750fb20b0c1638299044e0dfc047801f00f205943bd889d046619dc463862702b207ac179408f803a199c2a0846316a6076c399404f803e01e41fc803110aa2c540648667074e177c1b2836d131e1942013c1e50086007c03c803f07f204b41ce804f08da00740f28043003e01e401f8515043a01340b287750ef61f6444e82c3058e19dc14c82270c4e015414b82f3004e05645938482809f007c03c83f90062295c29780c910ea21bc42485990b8e28344b28113023218a463584a080870dcc027804b03ca023c31c803f043604bc00f804302d206ac11141698086007c027822309c62eaa021c1690086013c11141698d020c7c01f804f00960074047821b003e07941118537071218e409784250a0e21ac43a886f10d2256c3da87591086236458b8c55161e069c5018729076205a20d5c4d90ba214b4212805110de21b43088605108622e4186844f07621eda021c01f09b207942e8804f009600fc29b808f0712086c31c812f084a0144435887510de21a430886050f6a210c3a988d913fe08040d3831102f2010c1cb8c4c82d31ac411088b2811f00742c8804f011e0b5a027c37303ca00fc00f8079009e32a43bd889d007205a412883710d02073c35b884d17561574399872f0df60b4a0b4c1e5007e013c01c805308da08742a081ab0d02145435b873302d21af46028430835700fc02681e50072014c2a0846d003e01e46548777104a174426c8b6707c6189c2144087803a11b40f2803f0072007c46382cf02b207e4134815080a7079401f801f00f232a43bd889d12f621bc08f80310ab2156c29484ff0676269433785c7166e2d8c255404f86e6007c03c803f03ca021c0908371009a05743ba87770f4a1e4c41288b90d020c7c0d5804f0ba2136450d8b7518ae0c445cf8bdb1742129c0ec81d7102605d44588bd7064d013e00e8591003e00fc02786b716ee014c4c841ab809a048403c815d0eea1e943bd889d0ee623644dd86350a6e280c18681ab07620ecc5d0850d03ae2d2439086eb0e0210cc33842b385660572043c01d0b220c6c23680870cce0bc41668bb0810f0074340831f03ca0e2c01f83710b22007c1ca81ab0222021c14841ab89b21744026807902ba1dd43b987770ef61e943d78793104a22e444e8b9f07c6085c338860508b606ac4ed87f50e8613041dc83b517410e563138ac50c5213642e8804d00f205743ba87730eee1e943d7879311722e7c22d839503570e040e481fb035607621c5c01d0b2200fc027816907150c6e01f8371009a007c01889110a0e21ac43a87a5141a2c240ef81e1063605dc4e88a26872b18a426c85d1009a01e40ae8777104a22e45ba845b0682))) (q (q (ReplayFast.packedGroup 6 0x5ae01381e50c6e04b410a8091003e00c401f84fb0ab621bc4b2818f0a3206bc0b98109003a11ac35e8297086a08ec0078547028a0f2405740918122088c048804b004e079431b801d0a56007c0b58389025e12bc0bec87510de21a43da884311b2080c5878a0317e2064c0c885a5188105ae1088091804e0794096801f042a00c4048817d19360ebc1ba4091804e02440968215003e00c40d3801d02fa05ac0708547035606d40b081110d7a02f623380bd135906d6013812d0122079410a801f0062069c0be83af003a25ec437855905621af421883a507d2070a0d5c01d127505f6013812d0122085400f803102fa069e295812303ca18dc3c68bb9019a12f20d0c92104d505ae0b9801d02d505f60b9801d021224ea0b9c01d1019024601381e5003a11f4235803f824614ac31b801f00620f5c08c80990f1a2ee4036857710de210c227802f82fa1132013c02f0a2a00bc00e802708fa14fc5284027805e007410e80270342013400f84dd08fa079401f851d14a2148c1b9809100ee14f40908635132a0eb40b98b5918720fea0b9c01f034200fc1b9809100ee009c017801d043a079423e851d14a214f4026852302e500961158175004906860178222807f0794017821d004e00fc1fc87a70a2a00bc00e84dd0591063646c87af115e276c0e486ed03fe06544a74169870e276a048c02f003a13743728c97165900fe0178515003e05a403b81e5005e007410e8027009a11f45288523007e042401a8091024218d44d089fb150e26543d387730b7a172430287af124a1cec41881950816000c211403f803a00bc23e8a510a460874013803f009a07940b9c1210c6a2a044fd4169805e007426e859114120c741484159820600745da4091803a00bc1e5814d0e4d00fe3c58cb4805f00fc0f3802f007e0dcc0f28027003e012c257886911b221bc4b2884310ea1ed43cc821b0a5a00c400e86350122328c2fd8c9f0ad62494402881d1156040403380730e92049c0e38a0303fa06541e241018a5a28e455189c30702072432981ff096a1ac2048c02f004e00740ac403f83ca009c00f802f009612bc437896510ea1e64435895b0f4a086c29680310a0e02441fc80d5176e1c3c0b48ca3007e04041368749114a06440338837037105a6017801d0902012c04d8301052a2d5413183d102e20fdc1d2822482b3026c1808b55026d0246017801d0902040c04881590cc60e8c5c5854c82b30244065c68106d61adc370872c8123007401780fb004e007c02584af0196044400e8103090205c459182ad0122012c0f2868b0cd60912065c02f0096079431a801d020621bc42180270a5a120422683ff02b202445918225055a032c277843682b300bc0818137004d04f643a87b510d61e9400f805f00ce01cc0b887490222071c0fe81a903b904de00e8481009607940b88111026a280c1928ade805f009c00f81cf004e007c018801d005e01dc58a81371682148429786c9143d04de013801f006207941b8802f00ee2c541fc813714ae15642ad86670a4614a427f89f11096269437488a7165e1dd43bd87d912b6227465186770cf609ac2f682bf0e0e08a43484137803a009c00f803103ca0dc40178077162a11ac43a886f141a259406e81630cee04443e886270332103a017c02f004e007c0188bfd162900be0138137005e0dd209bc01f0062295c2ac86670a461ec2017c01d0602007c013802f01a30db40d086b7132100be1b883f903ca21bc4b286770cf6165c00f802710ea283406e886b12b61f6464f802f0a5e007c43a8a0d01ba21ac3ec83f9006221240b0813700be018406882fb052e1cf411387cf05520afa09bc52f10ea283406e886911b21ed4424816100c20344490847b0e8100be08987d10fa624942bc857d0e0e0afc015c6ed0551009e10a8211003e00c40f280bf005e189c013802b07f219dc2cc889f113a1494506895d183209c406e8b930ab500ae00f803103ca02fc01383710236244443a886f141a2594015411b803a164414a87a107a500be108802f03ca02fc1fc801f0062009c08c820d122225f406441198c6a14ac2cc40c987f200c460c827101ba262c49087490192232c08c8bdd0a4a16642ec85590c56060c43586f30afa1f643f0411992ce156c435886f12b6259438786770af2060a06ec06d01ba0592064c04f12421d245ee85250b3217642ac818310d615e44ad8706809f21c42ad403f99460bf4147402f83ca009c00f80bf006208441b8891110ea21bc50689650d7600ae03b82fd0bf632bc13881650f3a2492013c01d029e009c26e87390cbe1454015845516b5009e00e846b005e009c0b9402f83ca02fc01783f9003e00c431383d50ced009e0f280bf005e0fe400f8031003a11ac013803f0b3100be017801d0cbe0e8c02780c8805f007c017803103ca02fc025801d08d60dc44888875141a05940668c60819300742358b8b1275013e406810880872d6c32f403f8d7a1d82017c04b00be01dc08d8aeb0211009e0f2801d08d61af42a38356803b079401f801f0086007401780c9009e009c1118639025e13642e88079195221643b987770ef625b43c988251172227423f8a1b13ea300430a856b100a22ac56789c30d660d1c0df83130db1009e00f80c909b207942e88027005e1474021801d007e012c2368079023e) (ReplayFast.packedGroup 6 0xfa41f580a7001e0f3402d805900ae146c28c83a909d213bc0578031122221d45068757041502be5338a94814f13ec02081e5014e18e405783a9022204cc29682570aad02be27d801f0062156c437884312ca02ba019c01f0062007424083e707da0eb402081e5087213ec2ad887510de28344218965015e00cc31c812312a209c44c086770896004c0558376806701bc12f8057001e08ec019818b03d102be02081e50146029c31c8123012a112a053c2ad038102560f280250cf2217433b40898c72048c227406f84720a5a020c1e5004a0074025846b00de174c04a80cd02120f2c02080890d7a029c31383fb0cf212e444f888f141a148c0b081111359029e00e83cb014e02ba020c095019a00940f2806f0ba6012c03b834914ca2f9c2378165046617842d18a7b0eee01c43e38040815f00742358856814f00741e5804b08d6041453a4095804a079403785d3003a11ac05380af16960e8c5dd809480df007423580ef00de042404583cb029621e45a5414b803a0f2c617406f81de0074235806f046a2d2a037c0ef0d7a01ba077c02501de04240a584e5003d052e00e846b190504160a6812d029503be05380af8d7a0074235804b061610d41d283a30cbe04b42a38b1d135a0f241e580ae814f1af400e846b181a30b2048c03f005901be00e8545185900fe2728024805b0074235841108260f4c38a4027803a146c1854025807e00742fe803f003e009c00e81e50062024402584810c7200b45448683014e0eac296812f01de041454987110dfe0c7c18284bb03ae13c40be8431019a2d541c6803500de210442389bb100e1f643cc87590d8a2f7c30481d3004a28e457081c280df0244016803f15121bfc0eb8711060a0074278817d16aa00d401381e5009618e4053801f075614b409780ef09760414018844f089a063c03785c90b7a069c30484af0e7621d424881b480df063c016803f1512007404884810dfe1c4418281d709e210c41c6817d019a009c0f2804b0c72029c00f83ab0a5a04bc07784bb15260c7c0828683006201bc2fc87f5138620c40d7852d089a113c2b5840b0776000c5af875c831f02440258027007e00b454483ab025e14b40f28639089a113c082801f006206a42de81a1031e25bc2a941a9805a00fc544801d0122120437f8711060a075c2788431071a05f40668a93063e04140778683004e0794025863900de06a40d7c5690c122d420d4c01f020a01cc048804b004e00fc0168a89075604bc29681e50c72113437f81d70e220c14278817d16aa00d406680a716fe071c0d787e30fd21e943d981d90352108a0d7c0ef004e075c048802d007e2a2437f8711060a13c40be8b55006a007c082807300960eac097852d03ca18e42268b7f053a113c05384bb0d0606bc16f819515c209e413a842302ee1ecc18a41d7807e00b45b841d3825e18e403989dd03860b5413a82bc838704bc31c82df156a0adc2648177062906be08281e5004e03bc048804b003a00fc0168a89075604bc31c801f00ce01cc60341a7814e007c0188091009600fc0168a89075614b40f281a70aa614040828027025e18e4227844d03861f943f487930f6631540d741c38122012c013803f005a2a241d5812f0a5a079431c844d089e029c00f8031034e154c280810501de11fc0d787910f1e1f643d781d304d6070c4258003000a065421141d3853e0b7c13b82be83870794613826a835f28e455181ae836b1e643da873f147206be3fa89c310960d340ca8407045d068608281e5004e03bc048804b007e00b454483ab025e18e400f806700e609f40d788470eb20b7c14f829d034106be048804b004e00fc0168a89075604bc29681e50c721134227801f020a01cc03380a70a0200c42e4818f05060bdc3f287e9134a1e4c3d981951109069e08281e5004e03bc048804b007e00b454483ab025e14b400f80a70c7200c443a886f0f321ed43ac884312ca3154227844d13ea063c39f8a390fea270c418834d0e8a101c16f827b1601063e08281e50b92009c0778091009600fc0168a89075604bc31c801f00e609f416f829f053a29e2082c0ef007e00b45448091003a026c14b86ff111629da077c373005b009c0f28091009618e400f8031014e05ac048804b004e079431c80a7042204bc00f8031122221bc421852d089a21d43da8c5512ca1d643cc8a0d10d6256c3d28507007e00b419c82af0d2e0bf43ea80ab054e03bc16f8175002609ec0df402d803a009c04d84df052a1a041b5869d04ca00b2053c21b0123007c04880a7039e04120bec01d07de10e2082c03f0961029e1ba809183ca009c00f80310122029c10681730c4e18e4082417387f219dc2cc889f113a14a4506895d066a0e82082c01d08d60794013801f00620244053803f0d7a151423083cb01f229fa053c3f9122205ac43586330f4a1f644ad85868123007c082801f00620dc44888875141a00fc0138091024625441388681019e1e7435b80a70dbd05ae1fc89b71221051617e826a812300fc2a58173003a11ac08486bd0b3630b201fc0910a2a007c0a2803f0096009c29b812f0712024427d81e50c6e00740be8b3e828b084401fc01f012213ec01381e50c6e04b410a8031007e156c43789650a32063c0d781730212051414b816b04762c720a2c01d08d60f4c0a284131869)) (q (ReplayFast.packedGroup 6 0x227c44b889d0f9a22e44ae86dd0db63274425825d116215941168c6d0d65006e0f28013002e007c01880250ba608341ee80e114ca106405f4017805a0794012801d002e012c240809b0a5a006c0978639003e12bc4378843004f01bc227401b802e007404d8481004a007c00d802701fe03d45aa822504c200cc17a4027803a005c240802d003e026c0b88135064a0444025852d095e21bc421843507fe2b7c224401b805a005c025801f095e21bc421801b16aa0074180401b805a007404d8136802f00b400b852d007a007a00bc017005a004c0f28025003e00c400d804d152e25ec3bd886f113a0ae40d2855a803700b409680270122148400e801a804f00c4016801303ca05cc3138091005a04b401f80268037006c07c814b006f2d6c5a5401b8a42006a00bc02d003e005c296803c802f07940168013004a007c0188017039e0244333801d006d00fe0a580f8806f151428d843c805b00b410840338cba2e3a016c01f0026083407080330082007c1068033006e00c4016801d08d6004c070803f02222c740b083a512f621bc5e2855a807f152c00e846b002607944fe89ad0c4e015c5a54037802603840f28025007e21d44378a0d12ca03740b08165048e00dc263403f804a28ec64e8527007d016600e846b017900ce10681e5003e00cc00e846b005a1cc4106801f0062151c0a7801d08d6004c0f28467135a0d5c32f805782d628fa020c03d12a214944bd803f10de3272019c0bf0026038401281e5124e0a84064402d806600b201fc1e5002600944d2837914820c1a01ec1e5002600c40128a3b10ea21bc506896501ba3064138849b1242060c2cc8c93111d00ce01f801e8037007418540138082004c06681030036119400f401b83ca00940208013019a040c00d85d3005e007c03b846f14f602fa017c9511482273200dc01302060334020801f08ca007c00981030216033402081e5004a007400d863902462544019897b0ef600bc437889d0a4a32744e68677134a16e42e2803c8037042400e808b04c2052416582ee802701040f280250026189c00f803100b2006c02b8041003e14b409780130c4e0094018855910de210c227802f003a026c240806f875a282a02bc0130082079400d801f0c4e009400e80570421006e00f80310026189c02081e5004a006c02cc5d302ce007c012834903ca174c01880130c4e01041088077096619e45438525113e225c08b811d0f3222e40de81bf0db60cc4632401b80260164020811b0242007c018801b0cc62ee443a8a0d04e6017c1594059803a120404d83a905da089411d82928037007411e868b05a20f4c642401380820164296801d002612040f28025003e00c4257887510de21b43cc89651172006c2e98349096617ec3fe80990bb21b74315857f043601c4147826d14fa04f4457805b9546023200dc025003e004c00e84810036026c50540598422004e0208025003a01646218121002628bc00f4013803a0164621801f03ca009402084af10de210c43a8a0d02421194516875704e2004c07880ab089a18e42c88ac080b301040f2802500b2174c02d863902462a1c03b801e80b7079402c80250ba6010400f80310692016c43a889f118228ec2ad86790bf619ec36e85250c5612742bf89d280b701dc012834903ca174c50687cd02c60a2c088824905e9016602081e5004a007400f80470c72015e0918033005e149402b897b0ef621bc44e89cd0cee16e42e2803d134a32741064057808200cc017852503ca048c012801d04e2254409c805b10de25944e685b90b8a1cec17e8372805f048c0f28639006200945ab85590b3221242e2887510de01b45068843005e2542019c0410246079431c8031004a016429280330ee625ec3bd89bb10de2274225855b139a19dc2f285b90b8a015a019c04103ca00c402c81230c72007413889510272016c437884312ca00cc225405b808214940128c1306e1016604489bd0ab1011e00e859101860f4c14a403d90361d0c1e285e7007a011c0b189a705bd015e03883b7124900ce0558094803701040f28025003a0eb400d83ff00ae1204019852d003e28ec4378843088e112408881710d5a2c8a02bc03300b6007a019c1e5004a010400d80330ba6007c018809909e213dc27a872b0b66082a019c01b003a00cc240809b0752015c062800f003a13ac4454033803e00c400d83ff075a01040f28025003a016401986390246112c42389bb141a21a4138895102c628ec2ad801300be149427d8c13087603c41f489e08067006c00e859101860f4c019405b80360ffc1d68041003a310c0908bcd095d016600e83ed003e006c1ff83ad0082079401280330c72048c2258847137628343ac886904e225440b18a3b0026149460980f101520b7c1248ac0806701bc12f8057018a31cc007401b8066006c00f805900b5023651086b280b700c401281e50ba6010400e8435086e0fa41f584fb02b218e44da4059803e006c019804103ca009401880770ba60d2421b84fb05b2259c2ad89810a32184443a886f023a18143cc87cd12ca06f414585fb065a023200dc01d07ce10e40f28033003a120401285d3008213ec00f803100ee0d24237855b12ce260458a80a510ea21bc08e87990f9a25940df828d0cf2006c2c1862b026100ce01983ad0082007421a8437074a) (ReplayFast.packedGroup 6 0x15c194417f953a119a0bdc17b042905f631c81ad12a105ee0bd8373008e2a4c1b3836f131e05f43138677052a227c02f8a0d01c105f6328856f005105ee0628a970ef622741b98047067e19da007c5ff001d03de07b800e80c7018c007417382fe003a042c085001d05c6573800e81bf037c007416d95d2003a0b5c961001d059e121800e820f041c007416384de003a0afc209001d056618c800e812f025c0074157833e003a0a1c143001d0556204800e82a719a4007414f830e003a0a6c5cf001d052e2f1800e8293196c007413d88e2003a09cc5b1001d04de0e2800e826b19840074133840a003a098c695001d046e0f7800e821b1b0c007410b82be003a084c185001d04160e8800e82071de400740ff8d4a003a07cc157001d03d656e800e81e3286400740ef8ff2003a076c5ab001d03ae1a8800e81d32aac00740e5904e003a071c9ed001d038654f800e81bb2b4400740db960a003a06ccaf9001d035e519800e81a723dc00740cf90fa003a064ca01001d0316071800e8187039400740c1883a003a05ec50b001d02ee284800e815f0e3c00740a981b2003a053c0d7001d0296201800e8133034c00740958722003a048c405001d0236200800e811703ac007408981d2003a043c39b001d02061c9800e80ff0e64007407181da003a037c503001d0176282800e80b3188400740578c26003a02ac60b001d0136307800e8097181c00740478c36003a021c421001d0106215800e806f143c007402f884e003a016c61d001d00ae30b800e804b003c00f821500620834071850517e6156a00ec07918ae124a00dc6d70fe9005e163898f05d5004e1aa899704760b441738290801f004c111801f004a003c1a481e50ba600ac01b802d00260854097863900361d5c03b87730eee1dec4b687c7113a11fc600816c801f004c11181e50056004c10a8039002e00b40f2802b0036004c00e82150eae1dcc4dd800f025e18e423e83ff085e030422583ad07a60fda00bc013005e147400e847d004a10c41d186f70d35003e0098223004a079400b85c50b7200b401580370036004c01782150eae1dd4026851d001e182414f8206802f00b40f2802b006e006c009801d005e08543ab877b113a147400b847d13ea300430a8437001e105422b403786e600be00982230056079401780250ba6007c0168639024601dc543402f806e004c28a802e806f004c11181e5005600b431c801b0246038424a402f8026088c016802b006e04bc00f801d002611f400d81e5004a18e401c804d02aa1d5c01787730ef616e42e2896d1376227417e856b0e961f540078109006a022c020853f0ac60fa402182df05f2087c225810f0e75010e01a824904b6017418f81a2801f00b40f2802b00361d5c3b989bb002604bc31c801d08fa10ec21b83a507fe105c225810f001e00d439d4041805a07940158639003a004c23e80588057004c111802d003600dc0f280430eae009402a85d300ae00ac00f804d17ce09243b989bb0026010428e8121003a11f40238b591872012c33183a300b310c41ff8adf0895011e00980410a3a00ac00b8663008d015e01580130082189c49940558026010428e802b003a11f402386630746005c2188b61052a03041e9404b95ea0bd2023c01300560104499404386e6010601b801f003601340168121004a079402083f90eae1dd43b9877b0fb2256c3d7889d05862ea45c282fd09360a64313863104da0154179856b134a054c3ea81950a66028c0fe81c9055101060f28025005600dc00f801b009a00740208a65008e164433186991335010601b81e5004a007c00d804d005a048431380470ba60d2403b8081134608cc3bb86110f2609b463c403780260852015c0130056088a019c06700e62482015c02d0066004c015851d03ca18d4012801b003a11f4090804d06e629143d387570b721714304877313760aac1ff8431086e0e9408680a30ec500ce01580bf03c900ae0098223003600cc1fc802d03ca18d401280e1170a225444f8893003e1f644ad8a0d11b209c41618ba9183203740b082e50532262c08887d3134a2da429886a30bbe00ac39040338066004c11140338066007c016853700360134090802503ca1e9c3ab86110c0a1dd43b9877b0f4a1ebc4dd889d05561334492874310622d341c0838713b605dc0434033805a079431a80250036007c08d834900ee174c5b98a6513462a1c44b80db019e047445c898b196100b6020804b003600cc009853d0a2a06ac01b8b590059010600e801308fa145429e81ab0d7a016458e83a5086100ce00986bd0a2a00ca01fc1c9038e01fa01ec1fd0e3e07ea01bc6bd00261454025801d08fa04241e5872708c2041401b4033803a010c009875a805b02ec009801d0a2a06ac35e847d0179006e009821c802f0074009847d074610ea009c1e50026005c01285d3003600b4296801f00620d24257817b0bb221b41fc88b90dba1a0c544402d803607940098017004a174c025801f00620d2403b81cb0dba00cc43a889f005a0ae42ad8ca30bf2244a019c077006228343e6830315ae0a3415d85d8805b00940f280170ba6007c01883490036004c025807703961b7443a889f0572156c33d849d07f2144a00dc1e50026005c01285d3003e00c41a4820d07ba006c0258099017e18e425986790a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x137423985410ac613b44f84057802200ac33b889f141a2a5c0b081650eae0c845fd805f00ab0a5c179835506b60c5c1bd40118022007a016c0990bba01042bc811680230044015802d0c460852016c011005600dc016892d005e01041ff805500ee05944bd877b10de227433b8627018e015c018891080af150c239846680ab0e3400080550ef6227433b867b0c5e18a404c4055800205840b280b100be1dc40988054805b0044015803700021dd444a816102ca19dc33d80770c5e18dc3148771013202b4020883d0f5a077a008c01f00561e9c0158037005a24b4020838d0f4a000402b862f0c52028c03b8233028615ec13584dd08e620541f983fd00060f2c04f801101b1028e1c68001013219ec119889d00be257459f8054813315ec2ee4057805600dc016892d00820e340008677113e2274506895d02ca2cfc02f805588e62ac201ec8d3107200ba016c001006e21ac59f84dd0eea059402f80770709001e20680038006001a00ac62f03da05a45ce400781320e7a000c0850146037c02b801f002a00b4015800104320d840b08165022601b464680070e7a068440c882d112a2274496803d0aca159c1e1840d005e02ec4d28a25098a1a8c29a84b6807b00b405180df0002059400f8161022632340d0889512b624b43ec821900da1cd440880150056042c087803d00a9043e06f802d003e000410c816500da058408987351022028c64681a1112a24b400a802b1552042a02ac02b0be60b0c1b8403d806e0154020400181be00b4051801f002a00ac3ba87730eee1dec3d287d9125a1ebc44e867b0cee13340d085c50c5207b440a80010006044c08580b5016e00f4161819506e2046c4254001805a171406f8057003e0054015881d1062036400083c3021e02ec41f89a5032a131429a87fe821f103401740d9902a20c4206810a8147021406f801f005a005406c80a302fe0582051c01500ae00b400f80df01b2087401b854108e600ac3ba877b125a2274017867b0cee0ffc2f585b90b8a062c313846708c2191c41883cb02a2028c20640d9805601bc018816301b211bc4b3887500da062c50684ac81bf021406f40558dd60244382874900a9037e00a802d003e083401b8057005605d410a8161006204540d280b10ee10366015803102c6069443785eb0d9503362b4862b02420234017883d106a28343d689bb0432057408e810f00da0f1440c80070ece02660e3811a80af007c00a802d01be015c06c80cd006e087202bc099018a08740188b03162a21bc646896500ad0336090802b01b205843ba87730eee1dec506821d0f4a24b43d78793113a1c64099802f05fa015c33b81a70b8a029421f826d191a232c06686890d9a1cfc4e1402380460b0206fc01f002a00b406f889d12ba05c206fc05701be05d64bd886f02e3058c10a40df84e2037a0b1c03101e9037e06f82e4823b18ac046844a822f20e4469870e819b00ac44f88d70cee1c1431a86f2810b030c0b84055902e2b22016c9030302005401683f9018604740d48485003e00c40378163034a21ac43a886f10d221b4046895b141a210c46c88b900aa187c0c280a5011a19042218925191a057202ac1a9002a058c43587d9005a0fe406180850a56047412a8230805b121410a8485023a02141b88013019a00540d4816310da22e443488d910de210c43a8a0d10d614ac00f811d090a018c138816100da045c3a48175005a01540768641030905d600f80150352058c43a8a0d02c221a446c886b0f4a01bc018848502f60692042c0150352058c43688b910de210c435895b0a5601bc00f8031023a02143228123019e06aa08ec11d002a0604061801f006201bc565411d9206060400f8077069206a400a803100de058c295855110d621d4436892d141a1e6445c81a306e203140b7817502ba045c08e8749102e0e7c02080550b8203b20d5c44d089e02342ed8bac835306040d4801f002a00c407a8875141a241c48180c512a106a610e80fd0419068e0188077037d067e01881bc80af068c02b819f03060cba0d3c67b0cee16e42e2862b0ad506962ad892f005d068e33d86770b8a060a0bfc11102422fec2a0847302fd0686266819f0cf619dc2e281b0833f015c0258924802b00541ba418f853a0b0a0c3c92d008105be0bc84d1037d052613689da802b00540a4805d018a007c0188aca8293060400a85d3003e01dc04bc09706e502ce243867e802b00540a48485120619f43138123003e085402e80c502c21dd43b9897b0f4a25b4437816f152607840ef8861063e05dc42580b305d21fd200ac149077e007c2428215013a01742ad886b10ea21bc434886d141a210c46c88b9002a1cdc33e89070aea189c0c2804d06e5061602e87a5161203140f0852b030a0574227844d00c206cc2ed88ad0bd10616062805d0f4a077c08e811712421cf4492879b0d42194c1a78336802b05244838149077e121410a805d018a007c04e855b10d624b401780a5008221b445c886911b221d450687a510c20784584817b02ba01840d980150e6a22b4408857b073d05ee02e8b09018a077c052811d088617a439e86a30f362f84329414982f6061c062805d022b007c018846f0ab601b4030887510de28344b28161029204543a48921030a062e2dc85c51249061e0bd801f039e02fa0c2c6790cf6) (ReplayFast.packedGroup 6 0x2f1c1298750804b001c0058001123e00944bf80fd0ac100a60108001004a19f409680570cb1008601b800b003e0fe4061800100f2001c07087750ef61e944ad889d10cd002e1b983710002007c005803101ea21d45068156801708541b8801f000200a401a86550ef622743bb8775125a1e9403c80c5001625fc23c8373006e03c402c8719067a0d0c4ed80550f72170c12783b10041016600086550eee1e4c03c8267018a20943b98775125a1e9408f80370e3201640ea801d800203c44e180550b86007202cc0370326092c551806b09862e82005c00100161c6a01ac21d006a2854483837300af000400f8079018a04840ae87750f4a00dc5248056806b007c014803506860cf410e80c5000201e452a87750eee1dec3d2892d0f8e22741b980010baa031401b80f100561c6401780410cea276c4e180810bd61ee42b585a3061100d610e80c50002007c03c8035142a04840ae87770f26099c483837300af0004062801f00f204840ae8775125a00dc0788beb019100d610e8029003e0dcc00080c514aa1dec44e81348053001c02b8215025a01641b88057042a00a41b98001003e01e4062811f02ba1dcc4b687af0eea24b43d28007006e03dc0158719005e00d40c98383064607ec16d82e30c720672014c057000e0dc400f812d06e600a402cc34512fd00a60008079018a047c0ae877b113a1dd44968037005600a402084c307b604f433a4057800e08da01ac7ed10060d2a014c037018a000403c87750eee1e943c98719037e099c0de8177032606543fb4007800e009400040078052007c00080070bae01ec02f8ca90eee1f1c62480c3163220943c987750fb21e9426c834902b2056c51081bf07ca078c1518a2703be0304515402980be001c000807b0bae32a43bb87c7104a1e4c00f84d9069205641f2814d144206fc14680af061e297a003c00701fa017c000806101862a5c3bb88250f261dd44968773000e047c00f821d00f2136415a8057173e286c549836f063e00a402c808113ce1f0c1ef80bd02d601345e34029800201e401a83b303221d341248029052a0a4412080a080b3000403c80c3152e1ddc41287750fb21e9451384f90236077c161804d00b203045e383de80c3001c15a801f043a031402b837280bf007c042800701fa08740038907000201e400382b5024205743b987af0a6e126400382b5000201e4090815d0ee61ebc3bb879300be136429b873f173e1fd4412806118ae0f94057884a80c3001c0008079056a04840ae897b0b961b3c33e81390c4e032202fc00109b2048403c85370e7e2e7c3fa826714b1015e01b800109b201e4090815d0eea1ddc3d2892d0f26209438c80f1173e286c567805593b6270c3a180ed00770234017400f818230a2003c001003e01e42e88097003e003c0818006802716843234011837206440ca83c6801f0314003c02b06fe0006042801f0076003c0098001000e066c09180570062004403b898100ba0dd2008c001001e001c0098057002225f402a405789ba02cc3248bd9129100ee0098007120d004e00783750026007c018800f007602fc1b9833f02a5008e02381370e3200bc020826b069a11740528497102a024c011839e8027003c003800109ba1b1c37c801300ae05f4023836880af1c4c28b86fc80271374142400780be001c02b897b10de03ac009405780ae2b5c00f405780ae25ec437800700be015602a805d0025017e003818080af003c00380118002240c4a8897f00222d841f88294800f001c007805706ea007c01880bf0c6e054c1b94057842a001e003800f06ea00ee0e7801e800f0874000800f00761374008801f00ee05943bd889d000e057c1b940078002003c01d84dd0022007c03b81650ef622740b98775125a1e941b98047193e06644188815000e13ec16440078082001c017401189120dca007c011001e0156242820c8023003c008801f00ee00f610e801f00de00c457d40118022007c015800f0002087403780310ab621ac437892d12ca010401e81670af6259a01ec01f06020344106402d803e00ac01881188023000400f802b001e087403780310ab621ac437892d12ca01041b889670cee327c2cb8098801f00440078037003e01dc0b2897b10de0604009c01f013a156a008c01f001e00dc242801112fe0fe42438475002602745538950802719f4009835513f20bb414a40118002003c01b897f090e02742ad886b0f4a24b44ad80411612078443080d70e1e0e7c5d28836801f004401e800f003e00ac01b8077046605942de85c90eea1dec496889d005e19dc2f5800b0c8e10fc0318214801f007c01e802b006e000400780550cee00b433d4055805600dc44a889f113a24b4506895d005e058422084250429003e0008011007a152c0078627005600dc4f886e90e1600b4152400f805600dc0078677112a227c496895b141a00bc0b08165016201b4030873d0e6a20b4408840d0ace17bc0db839e807b015400f402d807a165c016403d8bd600f45c44055802200ac01b805500ee08cc0b285bd0b921dd43bd87a5125a227438c802f0cee17ac3a188cb0de6096202ac02b006e000402b8055024203343ab8631026602640c3877480ab015c313802b013e08cc099805f0222047c02a409f80ae004401580370002165c04f8031034a17ac016409f8c4e)) (q (ReplayFast.packedGroup 6 0x24b43d2800b124200d438c807308ba0d3201ec017005201bc07e80310ab621bc4b288750f3221ac4ad87a500560cf41a18283094600f2026c86f12ca04d2025c86f0ea605342ea898701ca002c0c1402786e600a400b804d009601bc07e802b004e013c31c84d3007d013e003801701fa00c4488886f12ca210c43a87b5005601bc10b86710ba216e4006812f0a5a043462a874311961bcc0274027802e012c02680fd006224444378965108600ac03780270c72134c0064027802e03f401586710ba20034028812f0a5a009a026c017009600c407e8017005601bc4b385d100ad012e00380171756012c36f831d052e138c028404b800e216a005c0890015011603880470f4a1f6449687190296008201ec1b903c207740c88089144d003e00380350de5001e01c801701fa007c018802900ba001c31a85370ab221bc421806110d223644b288750f6a1e64007803d027e223c3e5817300960d3440288ab020201cc3be403b853e01341614007807a001c00f80530076175403180170062053c1ba403b80a6007c0148059002e00c402e8047007a01c4003814f02a6156c2de85c9083218a443580bf0f4a1f644968719004100d6025803a801f001c1ba801700be03f400f8031007a0d2402e80350bae01f4578887510de21b43cc87531172067c0b783e31146003c0228a04806b00d402fc01f00c6005c018803d0ba6053c014403d807201a402f803c80d301ac0348637002e14bc0838062800b001420f4069802e017c034806b800e0dd2034c063002e01a431a852b020d01a600380bf002e01740318071008e001c59f801f006221ac0d287a50fb224b438c80411526078418f835f0b120b12032c07103a9018e003837280c30294030402d87f201bc3878071005a035c0b64007802e001c02f402d80e220dc0f04007800e00b400b403d807a25fa030c1270899017e07e8038800f001c014403782522612010c2c3005e02dc04940078072008400380fc8043014c10a800780be001c01b807107f2007c006807d1296039c44a889f113a1e943ec892d12b61e640f080d50e32038c5ef802f0e1e2c5c2528a25133a008429a86a909860ed425b405f8052002400f800707f201c401b80170062013c2ad81a50dd61bb4435886d0f4a24b44ad88b910c2077c0f080f10e1e02d40bb840d105a203c17f88450d2216fc00740438156010a000c001011d0036000800c80b3000407940098002002202bc00101f50156000820e80a7000465240518002026a01fc00108ed00f6000848a807300041084035800223b2014c001043500760008140803702bc26783e4802b01d40348920800f0dc40008211002e007c018806f01fa2cfc015886b10ea013c3d2895b0f321bac38780150036001c31b89b30b8e10cc59b88a5106e07740f081c70112248403481910371001e00d8015003e005c018806f01fa00ac0278b3f10ea1e6401480510c6a1c7400e800700fa28e2014c0fd0baa04fc00ec00102820d5200dc001002e03f4015813a802b000400b80fd005601bc00f8b3f10d6256c3878031009e1bb4375886d117221a446c886f12ca25742978ba9019e1a24525801b0c6a18bc00a871d01e603bc0ca85d1068201943af401b805619c44ff85b90d9e0e1c24640178002088a007c34115fd002e0538920800f00dc59f886f0ea621d43cc88690a5e01f40038aa30319001e015807d0baa05340f68050800300741ba800b0186000400f8079000e05944bd886f006201742ad4007842a00741ba8007003a005c0148039023e002c0618001003e01e401a81650eea1f640848777104a1f1c3b9896d0f4a006c026803d0b86093c229828b051208ac15b82df0b420ccc00783e0807b002c0618001003e01e40b287770f261dec00e89250ad61d0c465803d017a212c37784c308ba0df414d81c906b100f600580c30002007c03c81650eee1e4c3ba87a512f61c640ea803c8037001c00e8017005200e408f800b0186000400f8079006a05943ba87d902121dcc4b68aaf00360a7c160822b007e277416f8383049a246c0488764807f189c31f84790cfd006e00580c30002007c03c81650eea1f645578a8b023e1ddc3e387930ee625b44bd801d000e2b8401e85c308a60a243f6822b11421a3c09c801b0b4204aa00dc01f0016030c000807902ca1ddc3e384530eea1f645578a8b003603fa01ec00100f2001c2b5874313861174457808309861aba01cc657126500d648f856112fd00a60038017003a002c0618001003e01e4096821d142a048429b815d0ee61ebc014849901f100a64bf85610911005e10a8007003a005c0294025808e10cc418818f0819005e000800b003e01e4070877b113a011c4a580010072002c00f807901c21dd43ec801d0186011c00b8a92804324942b5884b1386130c551401d803a002c0618001003e01e401e401d80160fe40618001003e01e401b8029004200940b280e70eea1ddc3d287d9125a1e4c0f081df0586038c0178179016a0d4c00e80fd12d2073419e879b033e1fc40cb873c803b085400580c307f2007c0148021004a000403c81650eea1f641618037125a00bc2f987a503be0d4c05a81e102f2038c0848777104a1dcc0738a25155200d401f8059067a007201fc3ff08f21504360840d085a20ca01ac5f306a602d41af8093007e) (ReplayFast.packedGroup 5 0x1c6443789650fb2003401a80150cea18c45ef8017001601c402e80470041005600b802900ba002c0238071002621ac496802f014a00d443a87990fb21e94008800d0b7a1724011803304d5004e00b802900ba00c42a989110a4614b458d801d004a0bd2008c0170016003402380310baa01f40098015004e00ac00d887510de1e643e689650ea60fd433a814d07c60f943198b630f0620740c48010805703ac00b401b802e009c2ea807d0062002c31d80470aa6127c00d80db015e04f42498675113e1e643e6875907ea0a8c4e181b903ee11fa00dc017004e175403e80150062002c31d80470152022c00d86750c5a04f41f28155105610343e68759105a0fd417f873d06fa0a6c01b401b802e002c04580a900fa00c444f88970f321f3441283f500360f941518a250371009e00b85d500fa00c4005863b008e017403885f90832036c22c8675015e1fd444e895d093e212a00ac0150051004e00b8007001a01f42ea800b008e00c4014805d00e20f7406d8095002a007433382f5004a148c2a9886b10de24b44b28753005e19d41f185eb00250096003823f1525005600b800b00e2017402380310a5a03942a9400f802e01c402e803b0fae1f744b687ab03be07cc0f882e0801b005c005802900e2017402380310ab621ac3d2892d12b61c64006800900a20a543e48b61020a00b400788c31141003600b800b005201c402e80470062156c435886f12ca1f640d2800d002a2cd4012814e802b005c003800b005201c402e80310ab621ac3d2871912b624b402381a5003a199c17a8b61020a00b42f788a111861bca006c017001600a4038805d008e00c42ad886b125a0104057814b034a14b43e48035014a2f1c00685bb0089003600b8031050e26cc00a818280170dcc00b8027006201bc07e802b0ab621ac43a886f10da24b43cc8965117200f41a485d30b9a1b6c36e80530ce2167c343800b009600340c1826d102a22bc026807301ba24841cf8042809b005c00383490062016a025c017006201bc2ad886d11722fb41a4886f0ea621d43cc807d07ca28841e7400b802e03f4015806f0062156c43789650ba619c443688b906921b6c2cf88750f32014c2e6886b125a1e94025800d030618ac005856b0e32010406e801908b9012e00b80070b3e21d43cc834900a6174c4378753006201f45108aa300962e341f1403d802e009c07e806f0062156c026800d10de2594015803d0ce2189c00380ca807b005c014806f01fa00c42ad886f12ca21d43cc803d00a6013c0a24053802e00c4033851e809f005c015806f0062013c00580a50349013e00b806f0062156c43a879910d6))) (q (q (ReplayFast.packedGroup 4 0x1c402e8047000600c42ad886b125a01043d2871900ca21d43cc85c50b72062c3a1881513b60d040c98b010376006464a4001802e001c005807100ba011c00180310ab621ac49680410f4a1c64032886f12ca21d43cc895b0ba202044d980d30c4e000408280d50de6232417f873d06820012001c029002e004c005800d008e00c402e807108321164001855310ea21bc3cc89650cea005414e829f04d60d34019845c8007005c005800d0026011c02e807108b2106400880030cea225444f87a50fb224b43cc8759008200bc007801b00ce1dac074401b802e14a4005807100ba00c422e86d102f2124a007c01700160174032852900e211642b48567053e02440a382c10036046c13a801c8007005c00385290a5a002c0068013008e01740388459083200442de85c9001e15ac13588051062205445586af00420104017840d053a000c05c87a913861f6c5454021802e0174005883d10721eb404180651385003e005800f002500760f982dc8037005c294852d00622a8c22e87f5103e124c1e0807f0092248200ac01700160174038845900621e643ef8759058209dc13f828105be04945804013802e001c008800b008e00a402e8071002621ac496802f07fe005401f801d0cce30da00ac01700520174005804700e2004c435892d0f4a) (ReplayFast.packedGroup 2 0x22e4437896510ea1ed40d28001001214b401a80a5000a19c4221800d00322d1c1de87fd0dba0cac2c28148801b005c0038001001200c400580470006017403881a50ab621bc4b2886b125a00d405280050ce2110c318852d00821e9438c806510ea1ed43cc8b010e7e0ef44e18b47010e15aa002c0170016)) (q (ReplayFast.packedGroup 1 0x17402a84d30f92174c00440018052005c001800b006200042e9814e8003001c00b800b00e2017402380030062156c435892d00821e9438c806510da) (ReplayFast.packedGroup 0 0x7c01c801701fa005c0058031000600040148017008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.filledC 14 (by decide))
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
  intro h16 h24 h32 h40 h64 h80 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u95 := (R u96 (R u94 (R u80 Z1635 80) 94) 96)
  have u92 := (R u96 (R u94 (R u80 Z1644 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u128 := (R u96 (R u94 (R u80 Z1648 80) 94) 96)
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z748 u16 16),Z1874,(R u113 Z2726 113)⟩,⟨⟨Z172,Z3774,Z172,Z172⟩,Z1005,Z2069,(R (R (R (R Z2892 u88 88) u116 116) u118 118) u128 128)⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u89 Z1272 89),Z2342,Z3166⟩,⟨Z477,Z1569,(R u49 Z2528 49),Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 (R u80 Z822 80) 96),(R Z1945 u40 40),Z2753⟩,⟨⟨Z189,Z3842,Z189,Z189⟩,Z1056,(R u41 Z2125 41),Z3004⟩,⟨Z309,(R u25 Z1342 25),Z2375,(R Z3232 u64 64)⟩,⟨(R (R Z560 u73 73) u107 107),(R Z1737 u33 33),(R u49 Z2587 49),Z3449⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R u1 Z101 1),(R u1 Z101 1)⟩,Z925,Z1992,Z2804⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1118 u24 24),Z2231,(R (R Z3051 u107 107) u121 121)⟩,⟨Z336,Z1404,Z2416,Z3323⟩,⟨(R u80 Z598 80),(R Z1786 u33 33),Z2637,Z3505⟩⟩,⟨⟨⟨Z146,Z3726,Z146,Z146⟩,Z968,Z2024,Z2830⟩,⟨⟨Z261,Z3884,Z261,Z261⟩,(R Z1172 u24 24),Z2269,(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u89 Z1491 89),(R u80 Z2479 80),Z3347⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1841 u40 40),(R u49 Z2682 49),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u80 Z759 80),(R (R Z1892 u33 33) u45 45),Z2738⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,(R Z1012 u24 24),Z2075,Z2959⟩,⟨Z292,(R u25 Z1290 25),Z2346,(R (R Z3181 u30 30) u64 64)⟩,⟨(R Z484 u9 9),Z1573,(R u49 Z2532 49),Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1949,Z2789⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1068 u17 17),(R u41 Z2172 41),Z3016⟩,⟨Z317,(R u25 Z1353 25),Z2389,(R Z3236 u64 64)⟩,⟨Z567,(R (R Z1762 u97 97) u106 106),(R u49 Z2591 49),Z3455⟩⟩,⟨⟨⟨Z113,Z3697,Z113,Z113⟩,Z936,(R Z1999 u40 40),Z2815⟩,⟨⟨(R u65 Z239 65),Z3869,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 Z1126 94),Z2235,Z3060⟩,⟨Z343,Z1414,(R u109 Z2424 109),Z3327⟩,⟨Z621,Z1797,Z2641,Z3512⟩⟩,⟨⟨⟨Z150,Z3758,Z150,Z150⟩,Z972,Z2028,Z2834⟩,⟨⟨Z265,Z3896,Z265,Z265⟩,Z1187,(R u109 (R u105 Z2303 105) 109),Z3105⟩,⟨(R u80 Z384 80),(R u94 Z1535 94),(R u49 Z2495 49),Z3372⟩,⟨(R u94 Z716 94),Z1846,(R u49 Z2692 49),Z3542⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,(R u96 (R u80 Z811 80) 96),Z1900,Z2745⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,(R (R (R Z1037 u88 88) u92 92) u116 116),(R u41 Z2085 41),(R Z2970 u57 57)⟩,⟨Z300,(R u25 Z1297 25),(R Z2352 u45 45),(R u94 Z3191 94)⟩,⟨Z517,Z1724,(R u113 Z2558 113),Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R Z1971 u118 118),Z2793⟩,⟨⟨(R u1 Z207 1),Z3856,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1093 u81 81),(R u41 Z2183 41),(R Z3023 u57 57)⟩,⟨Z326,(R u25 Z1357 25),Z2399,(R (R Z3261 u95 95) u128 128)⟩,⟨Z574,Z1771,(R u113 Z2614 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R u65 Z118 65),(R u65 Z118 65)⟩,Z944,Z2007,Z2819⟩,⟨⟨Z250,Z3875,Z250,Z250⟩,(R (R Z1144 u88 88) u118 118),Z2239,Z3068⟩,⟨Z347,(R u25 Z1460 25),(R (R Z2456 u40 40) u64 64),Z3332⟩,⟨Z676,(R (R Z1817 u97 97) u107 107),Z2645,Z3522⟩⟩,⟨⟨⟨Z154,Z3762,Z154,Z154⟩,Z989,Z2060,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z272,Z3902,Z272,Z272⟩,(R (R Z1196 u88 88) u95 95),(R u109 (R u105 Z2313 105) 109),(R (R Z3130 u45 45) u57 57)⟩,⟨(R Z402 u88 88),(R u96 (R u94 Z1540 94) 96),(R u113 Z2511 113),Z3385⟩,⟨Z739,Z1862,(R u49 Z2699 49),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u80 Z816 80),Z1924,Z2749⟩,⟨⟨Z184,Z3829,Z184,Z184⟩,Z1042,(R u41 Z2121 41),(R (R Z2995 u106 106) u121 121)⟩,⟨Z305,(R u94 (R u89 Z1321 89) 94),(R u109 Z2363 109),Z3222⟩,⟨Z530,Z1730,(R u49 Z2577 49),Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R u1 Z90 1),(R u1 Z90 1)⟩,Z920,(R Z1975 u118 118),Z2797⟩,⟨⟨Z218,Z3860,Z218,Z218⟩,Z1105,Z2223,Z3034⟩,⟨Z331,(R u89 Z1383 89),(R Z2403 u45 45),Z3319⟩,⟨(R Z587 u16 16),Z1775,Z2633,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3712,(R u65 Z129 65),(R u65 Z129 65)⟩,Z955,Z2018,Z2823⟩,⟨⟨Z257,Z3880,Z257,Z257⟩,Z1167,Z2243,Z3076⟩,⟨Z353,(R Z1471 u30 30),(R (R (R Z2460 u16 16) u40 40) u64 64),Z3339⟩,⟨(R (R Z692 u16 16) u30 30),Z1828,Z2650,Z3528⟩⟩,⟨⟨⟨Z159,Z3767,Z159,Z159⟩,Z997,Z2064,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z282,Z3909,Z282,Z282⟩,(R u25 Z1256 25),(R u109 Z2326 109),Z3135⟩,⟨Z472,(R u94 Z1546 94),(R u49 Z2524 49),Z3395⟩,⟨Z743,(R Z1868 u116 116),(R u113 Z2719 113),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z749 u16 16),Z1875,(R Z2731 u118 118)⟩,⟨⟨Z173,Z3778,Z173,Z173⟩,Z1009,Z2070,Z2946⟩,⟨⟨Z289,Z3916,Z289,Z289⟩,(R u89 Z1277 89),Z2343,Z3175⟩,⟨Z478,Z1570,(R u49 Z2529 49),Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 (R u80 Z823 80) 96),(R Z1946 u40 40),Z2754⟩,⟨⟨Z194,Z3845,Z194,Z194⟩,Z1058,(R u41 Z2126 41),Z3005⟩,⟨Z310,(R u25 Z1343 25),Z2382,(R Z3233 u64 64)⟩,⟨(R (R Z561 u73 73) u107 107),Z1750,(R u49 Z2588 49),Z3451⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R u1 Z102 1),(R u1 Z102 1)⟩,Z928,Z1993,Z2805⟩,⟨⟨(R u65 Z232 65),Z3865,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1119 u24 24) u30 30),Z2232,Z3052⟩,⟨Z340,Z1408,Z2417,Z3324⟩,⟨(R u80 Z609 80),(R Z1788 u33 33),Z2638,Z3506⟩⟩,⟨⟨⟨Z147,Z3745,Z147,Z147⟩,Z969,Z2025,Z2831⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,(R Z1173 u24 24),(R (R Z2271 u106 106) u107 107),(R (R Z3101 u92 92) u128 128)⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u96 (R u94 Z1528 94) 96),(R Z2482 u128 128),Z3351⟩,⟨(R u94 (R u80 Z709 80) 94),(R Z1843 u40 40),(R u49 Z2686 49),Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3612,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z776 u95 95),(R (R Z1896 u33 33) u45 45),Z2742⟩,⟨⟨Z177,Z3806,Z177,Z177⟩,(R Z1014 u24 24),Z2076,Z2962⟩,⟨Z293,(R u25 Z1291 25),Z2347,(R (R Z3182 u30 30) u64 64)⟩,⟨(R (R Z508 u73 73) u106 106),(R Z1575 u32 32),Z2548,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,(R Z1950 u40 40),Z2790⟩,⟨⟨(R u1 Z201 1),Z3852,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1070,(R u41 Z2173 41),Z3017⟩,⟨Z318,(R u25 Z1354 25),Z2390,(R Z3258 u128 128)⟩,⟨Z568,(R (R Z1763 u97 97) u106 106),Z2600,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R u65 Z115 65),(R u65 Z115 65)⟩,Z941,(R Z2000 u40 40),Z2816⟩,⟨⟨Z244,Z3870,Z244,Z244⟩,Z1127,Z2236,Z3061⟩,⟨Z344,(R Z1416 u32 32),Z2428,Z3328⟩,⟨(R (R Z643 u9 9) u45 45),Z1798,Z2642,Z3514⟩⟩,⟨⟨⟨Z151,Z3759,Z151,Z151⟩,Z981,Z2057,Z2835⟩,⟨⟨Z266,Z3897,Z266,Z266⟩,Z1190,(R u109 (R u105 Z2307 105) 109),Z3107⟩,⟨(R u80 Z388 80),(R u96 (R u94 Z1537 94) 96),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3375⟩,⟨Z724,Z1848,(R u49 Z2693 49),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u80 Z812 80),Z1901,Z2746⟩,⟨⟨Z181,Z3826,Z181,Z181⟩,(R (R Z1039 u92 92) u116 116),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),(R Z2971 u57 57)⟩,⟨Z302,(R u25 Z1298 25),(R Z2354 u45 45),(R u94 Z3203 94)⟩,⟨Z518,Z1725,(R (R Z2574 u116 116) u118 118),Z3434⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,Z903,Z1972,Z2794⟩,⟨⟨(R u1 Z211 1),Z3857,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1094 u81 81),(R u41 Z2185 41),(R Z3025 u57 57)⟩,⟨Z328,Z1366,Z2400,(R (R Z3262 u95 95) u128 128)⟩,⟨Z579,Z1772,(R u113 Z2615 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3706,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,Z2009,Z2820⟩,⟨⟨Z251,Z3877,Z251,Z251⟩,Z1148,Z2240,(R Z3073 u64 64)⟩,⟨Z348,(R u25 Z1464 25),(R (R Z2457 u16 16) u40 40),Z3335⟩,⟨Z678,Z1818,Z2646,Z3524⟩⟩,⟨⟨⟨Z155,Z3763,Z155,Z155⟩,Z991,Z2061,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z276,Z3903,Z276,Z276⟩,(R (R Z1198 u88 88) u95 95),(R u109 (R u105 Z2314 105) 109),(R (R Z3131 u45 45) u57 57)⟩,⟨Z459,(R u96 (R u94 Z1541 94) 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3392⟩,⟨Z740,(R Z1865 u116 116),(R u49 Z2700 49),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 (R u80 Z817 80) 96),Z1932,Z2750⟩,⟨⟨Z186,Z3830,Z186,Z186⟩,Z1044,(R u41 Z2122 41),(R (R Z2996 u106 106) u121 121)⟩,⟨Z306,(R u89 Z1322 89),(R u109 Z2364 109),Z3224⟩,⟨Z531,Z1731,(R u49 Z2578 49),Z3445⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R u1 Z91 1),(R u1 Z91 1)⟩,Z921,(R Z1976 u118 118),Z2801⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1114,Z2228,Z3043⟩,⟨Z332,(R (R Z1392 u92 92) u95 95),(R Z2408 u45 45),Z3320⟩,⟨(R Z588 u16 16),Z1782,Z2634,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z960 u17 17),Z2019,Z2827⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,(R Z1169 u24 24),Z2247,(R Z3077 u64 64)⟩,⟨(R (R Z374 u16 16) u24 24),(R u94 (R u89 Z1478 89) 94),(R (R (R Z2461 u16 16) u40 40) u64 64),Z3340⟩,⟨(R Z693 u16 16),Z1832,Z2651,Z3531⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,Z998,Z2066,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z283,Z3910,Z283,Z283⟩,(R u25 Z1257 25),Z2329,(R u109 Z3145 109)⟩,⟨Z474,(R u94 Z1551 94),(R u49 Z2525 49),Z3397⟩,⟨(R Z745 u16 16),(R Z1869 u116 116),(R u113 Z2720 113),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u80 Z752 80),Z1881,Z2736⟩,⟨⟨Z174,Z3789,Z174,Z174⟩,(R Z1010 u24 24),Z2072,Z2957⟩,⟨Z290,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2344,(R Z3179 u64 64)⟩,⟨Z479,Z1571,(R u49 Z2530 49),Z3420⟩⟩,⟨⟨⟨Z61,Z3654,Z61,Z61⟩,(R u80 Z825 80),(R Z1947 u40 40),Z2759⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1065 u17 17),(R u41 Z2127 41),Z3006⟩,⟨Z314,(R u25 Z1344 25),Z2387,(R Z3234 u64 64)⟩,⟨(R (R Z564 u73 73) u107 107),Z1751,(R u49 Z2589 49),Z3452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z933 u81 81),Z1994,Z2807⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1120 u30 30),Z2233,Z3054⟩,⟨Z341,Z1409,(R u109 Z2422 109),Z3325⟩,⟨(R Z615 u92 92),(R Z1789 u33 33),Z2639,Z3508⟩⟩,⟨⟨⟨Z148,Z3753,Z148,Z148⟩,Z970,Z2026,Z2832⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,Z1174,(R (R Z2272 u106 106) u107 107),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u96 (R u94 Z1529 94) 96),(R u49 Z2490 49),Z3361⟩,⟨(R u94 (R u80 Z711 80) 94),(R Z1844 u40 40),(R u49 Z2687 49),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u80 Z806 80) 96),(R (R Z1897 u33 33) u45 45),Z2743⟩,⟨⟨Z178,Z3813,Z178,Z178⟩,(R Z1015 u24 24),Z2078,Z2963⟩,⟨Z294,(R u25 Z1292 25),Z2348,(R Z3183 u30 30)⟩,⟨(R (R Z510 u73 73) u106 106),Z1712,(R u113 Z2556 113),Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,Z896,Z1955,Z2791⟩,⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1071,(R u41 Z2174 41),Z3018⟩,⟨Z319,(R u25 Z1355 25),Z2391,(R (R Z3259 u95 95) u128 128)⟩,⟨Z569,Z1765,(R u113 Z2612 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R u65 Z116 65),(R u65 Z116 65)⟩,Z942,(R Z2001 u40 40),Z2817⟩,⟨⟨Z247,Z3871,Z247,Z247⟩,(R u94 Z1129 94),Z2237,Z3066⟩,⟨Z345,(R u25 Z1458 25),Z2435,Z3330⟩,⟨(R (R Z644 u9 9) u45 45),Z1801,Z2643,Z3515⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,(R Z986 u81 81),Z2058,Z2836⟩,⟨⟨Z267,Z3898,Z267,Z267⟩,Z1193,(R u109 (R u105 Z2308 105) 109),Z3109⟩,⟨(R u80 Z390 80),(R u96 (R u94 Z1538 94) 96),(R u113 Z2506 113),Z3380⟩,⟨Z735,Z1851,(R u49 Z2694 49),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 (R u80 Z813 80) 96),(R u109 Z1905 109),Z2747⟩,⟨⟨Z182,Z3827,Z182,Z182⟩,(R (R (R Z1040 u88 88) u92 92) u116 116),(R u41 Z2118 41),Z2983⟩,⟨Z303,(R Z1314 u30 30),(R u109 Z2357 109),(R (R Z3205 u118 118) u128 128)⟩,⟨Z519,Z1726,Z2575,Z3436⟩⟩,⟨⟨⟨Z88,Z3671,Z88,Z88⟩,(R Z907 u17 17),(R Z1973 u118 118),Z2795⟩,⟨⟨(R u1 Z212 1),Z3858,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1095,(R u41 Z2186 41),Z3030⟩,⟨Z329,(R u89 Z1381 89),Z2401,Z3317⟩,⟨Z581,Z1773,(R u113 Z2616 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,Z2015,Z2821⟩,⟨⟨Z255,Z3878,Z255,Z255⟩,Z1159,Z2241,(R Z3074 u64 64)⟩,⟨Z350,(R u25 Z1465 25),(R (R Z2458 u16 16) u64 64),Z3336⟩,⟨Z680,Z1820,Z2647,Z3525⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,Z992,Z2062,(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z277,Z3907,Z277,Z277⟩,(R (R Z1199 u88 88) u95 95),(R u109 (R u105 Z2319 105) 109),Z3133⟩,⟨Z470,(R u96 (R u94 Z1542 94) 96),Z2522,Z3393⟩,⟨Z741,Z1866,Z2705,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 (R u80 Z819 80) 96),Z1941,Z2751⟩,⟨⟨Z187,Z3831,Z187,Z187⟩,Z1045,(R u41 Z2123 41),(R (R Z2997 u106 106) u121 121)⟩,⟨Z307,(R u89 Z1323 89),Z2369,Z3226⟩,⟨(R Z536 u9 9),(R Z1733 u33 33),(R u49 Z2579 49),Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,(R u1 Z92 1),(R u1 Z92 1)⟩,Z922,Z1977,Z2802⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1116 u24 24) u30 30),Z2229,(R (R Z3046 u107 107) u121 121)⟩,⟨Z333,Z1402,(R u109 Z2410 109),Z3321⟩,⟨(R Z590 u16 16),Z1783,Z2635,Z3500⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,(R Z962 u17 17),Z2021,Z2828⟩,⟨⟨Z259,Z3882,Z259,Z259⟩,(R Z1170 u24 24),Z2266,(R Z3078 u64 64)⟩,⟨(R (R Z375 u16 16) u40 40),(R u94 (R u89 Z1480 89) 94),(R u80 Z2468 80),Z3341⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1839 u40 40),Z2652,Z3533⟩⟩,⟨⟨⟨Z161,Z3771,Z161,Z161⟩,Z999,Z2067,(R (R (R (R Z2888 u88 88) u116 116) u118 118) u128 128)⟩,⟨⟨Z285,Z3911,Z285,Z285⟩,(R u25 Z1261 25),Z2340,(R u109 Z3147 109)⟩,⟨Z475,Z1567,(R u49 Z2526 49),Z3399⟩,⟨(R Z746 u16 16),(R Z1870 u116 116),(R u113 Z2724 113),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3595,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R u80 Z755 80),Z1887,Z2737⟩,⟨⟨Z175,Z3793,Z175,Z175⟩,(R Z1011 u24 24),Z2073,Z2958⟩,⟨Z291,Z1288,Z2345,(R (R Z3180 u30 30) u64 64)⟩,⟨(R Z483 u9 9),Z1572,(R u49 Z2531 49),Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R Z1948 u40 40),Z2787⟩,⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1067 u17 17),Z2143,Z3007⟩,⟨Z315,(R u25 Z1345 25),Z2388,(R Z3235 u64 64)⟩,⟨Z565,Z1757,(R u49 Z2590 49),Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z934 u81 81),(R Z1998 u40 40),Z2813⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1121 u24 24) u30 30),Z2234,Z3056⟩,⟨Z342,Z1410,(R u109 Z2423 109),Z3326⟩,⟨Z620,(R Z1791 u33 33),Z2640,Z3510⟩⟩,⟨⟨⟨Z149,Z3756,Z149,Z149⟩,Z971,Z2027,Z2833⟩,⟨⟨Z264,Z3893,Z264,Z264⟩,Z1186,(R (R Z2273 u106 106) u107 107),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨(R u80 Z381 80),(R u96 (R u94 Z1530 94) 96),(R u49 Z2491 49),Z3368⟩,⟨(R u94 (R u80 Z713 80) 94),Z1845,(R u49 Z2688 49),Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3620,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,(R u96 (R u80 Z809 80) 96),(R u109 Z1899 109),Z2744⟩,⟨⟨Z179,Z3821,Z179,Z179⟩,Z1018,Z2081,(R Z2968 u57 57)⟩,⟨Z298,(R u25 Z1296 25),Z2349,(R (R Z3184 u30 30) u64 64)⟩,⟨Z512,Z1723,(R u113 Z2557 113),Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,Z1957,Z2792⟩,⟨⟨(R u1 Z206 1),Z3855,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,(R u41 Z2181 41),(R Z3020 u57 57)⟩,⟨Z320,(R u25 Z1356 25),Z2392,(R (R Z3260 u95 95) u128 128)⟩,⟨Z573,Z1770,(R u113 Z2613 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R u65 Z117 65),(R u65 Z117 65)⟩,Z943,(R Z2002 u40 40),Z2818⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,(R u94 Z1138 94),Z2238,Z3067⟩,⟨Z346,(R u25 Z1459 25),Z2436,Z3331⟩,⟨Z671,(R (R Z1815 u97 97) u107 107),Z2644,Z3521⟩⟩,⟨⟨⟨Z153,Z3761,Z153,Z153⟩,(R Z988 u81 81),Z2059,Z2840⟩,⟨⟨Z270,Z3901,Z270,Z270⟩,(R (R Z1195 u88 88) u95 95),(R u109 (R u105 Z2309 105) 109),(R (R Z3126 u45 45) u57 57)⟩,⟨(R u80 Z397 80),(R u96 (R u94 Z1539 94) 96),(R u113 Z2507 113),Z3384⟩,⟨Z737,Z1855,(R u49 Z2698 49),Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 (R u80 Z815 80) 96),(R u109 Z1906 109),Z2748⟩,⟨⟨Z183,Z3828,Z183,Z183⟩,(R (R (R Z1041 u88 88) u92 92) u116 116),(R u41 Z2119 41),Z2985⟩,⟨Z304,(R u94 (R u89 Z1319 89) 94),(R u109 Z2358 109),Z3211⟩,⟨Z521,Z1727,(R u49 Z2576 49),Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z908 u17 17),(R Z1974 u118 118),Z2796⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1102,Z2195,Z3032⟩,⟨Z330,(R u89 Z1382 89),Z2402,Z3318⟩,⟨(R Z586 u16 16),Z1774,(R Z2626 u116 116),Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,Z954,Z2016,Z2822⟩,⟨⟨Z256,Z3879,Z256,Z256⟩,Z1166,Z2242,(R Z3075 u64 64)⟩,⟨Z351,(R u25 Z1466 25),(R (R (R Z2459 u16 16) u40 40) u64 64),Z3337⟩,⟨Z689,Z1827,Z2648,Z3527⟩⟩,⟨⟨⟨Z158,Z3765,Z158,Z158⟩,Z993,Z2063,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z281,Z3908,Z281,Z281⟩,(R Z1200 u95 95),(R u109 (R u105 Z2320 105) 109),(R u109 Z3134 109)⟩,⟨Z471,(R u94 Z1544 94),(R u49 Z2523 49),Z3394⟩,⟨Z742,(R Z1867 u116 116),(R u113 Z2718 113),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 (R u80 Z820 80) 96),Z1943,Z2752⟩,⟨⟨Z188,Z3832,Z188,Z188⟩,Z1046,(R u41 Z2124 41),Z2999⟩,⟨Z308,Z1341,Z2370,Z3231⟩,⟨(R Z538 u9 9),(R Z1736 u33 33),(R u49 Z2586 49),Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R u1 Z99 1),(R u1 Z99 1)⟩,Z923,Z1991,Z2803⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1117 u24 24) u30 30),Z2230,(R (R Z3049 u107 107) u121 121)⟩,⟨Z335,Z1403,(R u109 Z2411 109),Z3322⟩,⟨(R Z591 u16 16),Z1784,Z2636,Z3503⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,Z967,Z2022,Z2829⟩,⟨⟨Z260,Z3883,Z260,Z260⟩,(R Z1171 u24 24),Z2268,(R (R Z3099 u116 116) u128 128)⟩,⟨(R (R Z376 u24 24) u40 40),(R u89 Z1490 89),(R u80 Z2474 80),Z3343⟩,⟨(R (R Z695 u16 16) u30 30),(R Z1840 u40 40),Z2681,Z3534⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,Z1004,Z2068,(R (R (R Z2890 u88 88) u118 118) u128 128)⟩,⟨⟨Z286,Z3914,Z286,Z286⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2341,Z3158⟩,⟨Z476,Z1568,(R u49 Z2527 49),Z3412⟩,⟨(R Z747 u16 16),Z1871,(R u113 Z2725 113),Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
