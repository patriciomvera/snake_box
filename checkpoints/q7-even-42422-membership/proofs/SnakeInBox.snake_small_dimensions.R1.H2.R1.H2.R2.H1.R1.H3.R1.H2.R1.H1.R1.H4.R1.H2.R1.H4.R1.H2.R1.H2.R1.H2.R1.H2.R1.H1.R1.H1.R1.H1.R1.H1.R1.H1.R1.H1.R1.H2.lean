import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700048 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135039062795190444) (lf 90119) (lf 90119)) (node (lf 10404369013426366930954) (lf 3547567) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 66524279136297) (lf 14631485652)) (node (node (lf 79791760605869319544422404) (lf 13798705064517816729654) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 99517413531813) (lf 3211631) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 136903762043081)) (node (node (lf 25839664226311) (lf 139104664395965) (lf 25839664226311) (lf 25839664226311)) (lf 96218878664843) (lf 1646665) (lf 52232909873183)) (node (node (lf 954862087250813060) (lf 3162395) (lf 954862087250813060) (lf 954862087250813060)) (lf 106114751766673) (lf 43435743043599) (lf 6912794663))) (node (node (node (lf 10000343173) (lf 16175194319) (lf 10000343173) (lf 10000343173)) (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 16443416773)) (node (node (lf 110512261243017) (lf 66528306077753) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144912193109417990) (lf 3342709) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 21475369016) (lf 9150562459341049888920)) (node (node (lf 113809185431691) (lf 3252619) (lf 113809185431691) (lf 113809185431691)) (lf 103915460059301) (lf 110514274869385) (lf 14967070879)) (node (node (lf 118207768879239) (lf 3195173) (lf 118207768879239) (lf 118207768879239)) (lf 168229171806260) (lf 122609439695047) (lf 62129454227529))) (node (node (node (lf 4764917767) (lf 202317723713640) (lf 4764917767) (lf 4764917767)) (node (lf 34636696870927) (lf 3424599) (lf 34636696870927) (lf 34636696870927)) (lf 1531963) (lf 14564384967)) (node (node (lf 11476787339) (lf 1121531563521802424) (lf 11476787339) (lf 11476787339)) (node (lf 57727112241161) (lf 3219847) (lf 57727112241161) (lf 57727112241161)) (lf 125907840344261) (lf 16846119115)) (node (node (lf 7600842263877932630150) (lf 3522823) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11142112669538808283150) (lf 50032947060747) (lf 1013431976714764496)) (node (node (lf 48932092846101) (lf 3309867) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 114912858317001) (lf 8255266859))) (node (node (node (lf 22541129293831) (lf 13724936101521842143284) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421510402190) (lf 3514795) (lf 87421510402190) (lf 87421510402190)) (lf 139101174472891) (lf 66526426882073)) (node (node (lf 5167620113) (lf 16846250171) (lf 5167620113) (lf 5167620113)) (node (lf 6789194545579406164104) (lf 1294366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655336967) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (lf 1071953480082866318) (lf 1053962173398212746) (lf 7047258149)) (node (node (lf 119309428007061) (lf 3522869) (lf 119309428007061) (lf 119309428007061)) (lf 3691307031) (lf 132506252353737) (lf 15772262573)))) (node (node (node (node (lf 1138823) (lf 62129856897103) (lf 1138823) (lf 1138823)) (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 5973385237)) (node (node (lf 92919001325703) (lf 16712130743) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229469349) (lf 3342703) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 136904298930389)) (node (node (lf 43433863553039) (lf 16846282975) (lf 43433863553039) (lf 43433863553039)) (lf 129204227498123) (lf 48933166964745) (lf 12913148743045081579550)) (node (node (lf 30238650343447) (lf 3293467) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 61028197523471) (lf 16040911015))) (node (node (node (lf 13221666949) (lf 16040943791) (lf 13221666949) (lf 13221666949)) (node (lf 121508719730843) (lf 3359055) (lf 121508719730843) (lf 121508719730843)) (lf 136902151184565) (lf 1761367)) (node (node (lf 7379454317793297612932) (lf 13872496543863466164280) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 100616656707719) (lf 3252619) (lf 100616656707719) (lf 100616656707719)) (lf 12953551024) (lf 6376087579)) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 119311039013001) (lf 14966972575)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (lf 12483739828) (lf 122609439694991) (lf 57731139051561))) (node (node (node (lf 10134560903) (lf 16174948529) (lf 10134560903) (lf 10134560903)) (node (lf 52228882882575) (lf 3359067) (lf 52228882882575) (lf 52228882882575)) (lf 3959775259) (lf 16577716439)) (node (node (lf 13624500363) (lf 68727732002907) (lf 13624500363) (lf 13624500363)) (node (lf 10920724715757726105608) (lf 3342715) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125907571875973) (lf 123709890977997)) (node (node (lf 149534722342920) (lf 3195149) (lf 149534722342920) (lf 149534722342920)) (lf 11142328850567594819598) (lf 12175328519692063694858) (lf 123709958062288)) (node (node (lf 10330573028832560988180) (lf 3457325) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12148056213) (lf 123709085573321) (lf 2056427))) (node (node (node (lf 40134925950983) (lf 136905641205973) (lf 40134925950983) (lf 40134925950983)) (node (lf 122056462221454) (lf 3228003) (lf 122056462221454) (lf 122056462221454)) (lf 106115557138605) (lf 66526426865737)) (node (node (lf 5167751173) (lf 208915598884980) (lf 5167751173) (lf 5167751173)) (node (lf 828759099802173576) (lf 1572928) (lf 828759099802173576) (lf 828759099802173576)) (lf 12027736550504854511622) (lf 9298167940976811344076)) (node (node (lf 10182981046451145187332) (lf 3326229) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 106114751783085) (lf 121510062301387) (lf 13134604255219358924836)) (node (node (lf 7969822186296669536392) (lf 3309881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639143) (lf 8855446076609906966728) (lf 16980517069)))) (node (node (node (node (lf 1409359877) (lf 61029808201775) (lf 1409359877) (lf 1409359877)) (node (lf 102815008776331) (lf 3375433) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023577) (lf 12544308436063486509076)) (node (node (lf 92918464454789) (lf 16577781975) (lf 92918464454789) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 3457393) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 11732417495893935570974) (lf 136903762026649)) (node (node (lf 25840603750407) (lf 16779165918) (lf 25840603750407) (lf 25840603750407)) (lf 1053944579064430763) (lf 57730333745161) (lf 123710025162959)) (node (node (lf 47830836371463) (lf 3473693) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320616) (lf 12322920480632667160590) (lf 1108016365720617126))) (node (node (node (lf 1006706695) (lf 131407143362735) (lf 1006706695) (lf 1006706695)) (node (lf 990895282651873428) (lf 3539279) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115288604825) (lf 52232775720983)) (node (node (lf 122891) (lf 13872496542763149099064) (lf 122891) (lf 122891)) (node (lf 127005338427527) (lf 3408249) (lf 127005338427527) (lf 127005338427527)) (lf 46734412161093) (lf 12765696389844702937114)) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (lf 34637770743847) (lf 972888033719779464) (lf 193520556818520)) (node (node (lf 1253401) (lf 3326247) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 131405532684431) (lf 66527500509225))) (node (node (node (lf 11208351879) (lf 68727597867093) (lf 11208351879) (lf 11208351879)) (node (lf 10551960965571011592206) (lf 3277151) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12685107355) (lf 16577650839)) (node (node (lf 5167521803) (lf 1702428286225432634) (lf 5167521803) (lf 5167521803)) (node (lf 10920940896786378424328) (lf 3441021) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1026937276964864197) (lf 121510733389981)) (node (node (lf 114910844559497) (lf 3244303) (lf 114910844559497) (lf 114910844559497)) (lf 131403519221927) (lf 120410282221707) (lf 194620672491620)) (node (node (lf 84122774184073) (lf 3506479) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 123709085573265) (lf 16040943787))) (node (node (node (lf 22541666164741) (lf 1135043461982748852) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472877) (lf 53332287234073)) (node (node (lf 9887797121270329458692) (lf 25502392436) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 25841543503883) (lf 1835104) (lf 25841543503883) (lf 25841543503883)) (lf 127008023060679) (lf 9298154428528259072156)) (node (node (lf 99516339658901) (lf 3277079) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 14832738507) (lf 16443547813)) (node (node (lf 17044376608779) (lf 3309887) (lf 17044376608779) (lf 17044376608779)) (lf 16577388711) (lf 8855446076609772716176) (lf 16980418733)))) (node (node (node (node (lf 303109) (lf 132507192090799) (lf 303109) (lf 303109)) (node (lf 981886983952629915) (lf 3490121) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 14564368533)) (node (node (lf 110512261111941) (lf 1117028512710705334) (lf 110512261111941) (lf 110512261111941)) (node (lf 56628003282983) (lf 3178869) (lf 56628003282983) (lf 56628003282983)) (lf 175926223028280) (lf 136903761928345)) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1417261) (lf 12101532535098123534344) (lf 123710025097375)) (node (node (lf 87421443301511) (lf 3473695) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827363070096) (lf 131405666967751) (lf 66527500755017))) (node (node (node (lf 1543626759) (lf 202317723713640) (lf 1543626759) (lf 1543626759)) (node (lf 1302559) (lf 3277139) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 7986667591)) (node (node (lf 1812062219) (lf 136905641107641) (lf 1812062219) (lf 1812062219)) (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (lf 11953868503918762827780) (lf 14832853147)) (node (node (lf 113811198697607) (lf 3358983) (lf 113811198697607) (lf 113811198697607)) (lf 34637770711055) (lf 50033081294923) (lf 23623114840)) (node (node (lf 31337759301641) (lf 3506473) (lf 31337759301641) (lf 31337759301641)) (lf 11363716797751741415444) (lf 8781587041621250719886) (lf 8255299691))) (node (node (node (lf 13356032135) (lf 68727329300565) (lf 13356032135) (lf 13356032135)) (node (lf 87421577519247) (lf 3408225) (lf 87421577519247) (lf 87421577519247)) (lf 16845856923) (lf 66526963769431)) (node (node (lf 1946296325) (lf 139105067163867) (lf 1946296325) (lf 1946296325)) (node (lf 101716705222823) (lf 3383707) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 123709890928797)) (node (node (lf 114361021636750) (lf 3457297) (lf 114361021636750) (lf 114361021636750)) (lf 131403384938639) (lf 129206509461643) (lf 15705358564)) (node (node (lf 119307280507017) (lf 3227955) (lf 119307280507017) (lf 119307280507017)) (lf 7986421815) (lf 114912724066449) (lf 16175161549))) (node (node (node (lf 40133852274697) (lf 2023543) (lf 40133852274697) (lf 40133852274697)) (node (lf 10773132750418941878276) (lf 3211625) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 139100905971869) (lf 103972048106303450790821912)) (node (node (lf 17043571204107) (lf 16980599005) (lf 17043571204107) (lf 17043571204107)) (lf 58827831894059) (lf 127007486173319) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3424537) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 990906280989769924) (lf 7047274567)) (node (node (lf 50029859659787) (lf 3440961) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558569) (lf 185823505596500) (lf 1135039063198040236))))) (node (node (node (node (node (lf 141837671120900) (lf 1957999) (lf 141837671120900) (lf 141837671120900)) (node (lf 10404369013426501148682) (lf 3178821) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 35737953542185) (lf 1744981)) (node (node (lf 84122371432583) (lf 1684411688424226870) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119098552453) (lf 3244399) (lf 95119098552453) (lf 95119098552453)) (lf 35738356244527) (lf 119311441666201)) (node (node (lf 43431850270727) (lf 1139548161054572732) (lf 43431850270727) (lf 43431850270727)) (lf 129204361732267) (lf 48933166964805) (lf 52232641437727)) (node (node (lf 954862087519248516) (lf 3195163) (lf 954862087519248516) (lf 954862087519248516)) (lf 132504104607917) (lf 61029271330891) (lf 108203214782563847118569510))) (node (node (node (lf 11074084997) (lf 16175194287) (lf 11074084997) (lf 11074084997)) (node (lf 156132597514260) (lf 3391821) (lf 156132597514260) (lf 156132597514260)) (lf 136901614297241) (lf 14295802005)) (node (node (lf 6198790635083801870468) (lf 66528305946681) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3162487) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 1794139)) (node (node (lf 87420906365063) (lf 3260675) (lf 87420906365063) (lf 87420906365063)) (lf 11611234469) (lf 114912455614601) (lf 14967038159)) (node (node (lf 118209782161559) (lf 3260709) (lf 118209782161559) (lf 118209782161559)) (lf 1499317) (lf 131405532717255) (lf 62129454227497))) (node (node (node (lf 4765048839) (lf 24696987752) (lf 4765048839) (lf 4765048839)) (node (lf 52228882915343) (lf 3211609) (lf 52228882915343) (lf 52228882915343)) (lf 4228341803) (lf 16577667287)) (node (node (lf 13624270987) (lf 136905708208312) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 3244411) (lf 31338833158153) (lf 31338833158153)) (lf 112713432342661) (lf 14698504347)) (node (node (lf 7600842271574514024582) (lf 3178761) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11142328850567594852390) (lf 58829979639883) (lf 1013431976714764496)) (node (node (lf 48932092846089) (lf 3326251) (lf 48932092846089) (lf 48932092846089)) (lf 12685058213) (lf 123709085573325) (lf 7181262891))) (node (node (node (lf 40133315338247) (lf 139104933028069) (lf 40133315338247) (lf 40133315338247)) (node (lf 999886538786652302) (lf 3539297) (lf 999886538786652302) (lf 999886538786652302)) (lf 103916399599773) (lf 53332287332425)) (node (node (lf 5167751185) (lf 16846119099) (lf 5167751185) (lf 5167751185)) (node (lf 828759099802173604) (lf 1376296) (lf 828759099802173604) (lf 828759099802173604)) (lf 56629748359175) (lf 121510330736797)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (lf 1071953480082833550) (lf 1679437) (lf 7852564549)) (node (node (lf 828746454143238280) (lf 3522871) (lf 828746454143238280) (lf 828746454143238280)) (lf 7986405415) (lf 123709085524113) (lf 16980517093)))) (node (node (node (node (lf 9262121092) (lf 62129856897071) (lf 9262121092) (lf 9262121092)) (node (lf 102814874558603) (lf 3211591) (lf 102814874558603) (lf 102814874558603)) (lf 66524279119913) (lf 7852433477)) (node (node (lf 110511187370119) (lf 136905775440087) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905424130181) (lf 3375473) (lf 125905424130181) (lf 125905424130181)) (lf 35738356146207) (lf 123709622493337)) (node (node (lf 25840603750411) (lf 137455464202462) (lf 25840603750411) (lf 25840603750411)) (lf 102816082649227) (lf 57730333745221) (lf 123710025195727)) (node (node (lf 47830836387863) (lf 3326235) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 61029271330831) (lf 16577781959))) (node (node (node (lf 13221798021) (lf 131407411798191) (lf 13221798021) (lf 13221798021)) (node (lf 121508719730837) (lf 3408207) (lf 121508719730837) (lf 121508719730837)) (lf 101716973658265) (lf 6376071255)) (node (node (lf 7379454317793767399558) (lf 13872496543863466033208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127005875314855) (lf 3277175) (lf 127005875314855) (lf 127005875314855)) (lf 12953518256) (lf 8255135819)) (node (node (lf 113810124972175) (lf 3326211) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 972891882211819716) (lf 8265145767599913156766)) (node (node (lf 963857191877664902) (lf 3211559) (lf 963857191877664902) (lf 963857191877664902)) (lf 1482805) (lf 131405532717199) (lf 66528037642313))) (node (node (node (lf 11208302727) (lf 132507124760752) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431767) (lf 3391835) (lf 52231030431767) (lf 52231030431767)) (lf 8254873643) (lf 14967038103)) (node (node (lf 909820593553129611) (lf 68727732002875) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 10920940896786378440740) (lf 3375485) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 97316511015049) (lf 3244301) (lf 97316511015049) (lf 97316511015049)) (lf 91277957943849737030778894) (lf 120410416455883) (lf 123709823844560)) (node (node (lf 84628054252196339615170568) (lf 3506477) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16443154597) (lf 132505178595529) (lf 1925323))) (node (node (node (lf 13745036271621) (lf 136905641205941) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351717) (lf 3260771) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 48933972287513)) (node (node (lf 5167751197) (lf 208915598884980) (lf 5167751197) (lf 5167751197)) (node (lf 828759099802157192) (lf 1638472) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393167559) (lf 8265136760400524181660)) (node (node (lf 10182981059645284720644) (lf 3162391) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 97318524526737) (lf 14027432139) (lf 2007269)) (node (node (lf 972878684850667656) (lf 3211583) (lf 972878684850667656) (lf 972878684850667656)) (lf 12416639127) (lf 8265082710607389065360) (lf 16980517037)))) (node (node (node (node (lf 2483101701) (lf 13503516619794991923246) (lf 2483101701) (lf 2483101701)) (node (lf 120407194820747) (lf 3408201) (lf 120407194820747) (lf 120407194820747)) (lf 66524279021593) (lf 14832836821)) (node (node (lf 110510650499205) (lf 16577781943) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (lf 11732412989545260630046) (lf 136904298930377)) (node (node (lf 43432789794823) (lf 16510730462) (lf 43432789794823) (lf 43432789794823)) (lf 1053937981860438154) (lf 12101532535098123534404) (lf 15101321431)) (node (node (lf 10256777044239291973655) (lf 3490077) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 8855234388183685070992) (lf 12322920488879339945998) (lf 66528037642343))) (node (node (node (lf 1543577607) (lf 16040714415) (lf 1543577607) (lf 1543577607)) (node (lf 120958896808090) (lf 3162451) (lf 120958896808090) (lf 120958896808090)) (lf 136902151184553) (lf 6376054855)) (node (node (lf 221195) (lf 136905775554777) (lf 221195) (lf 221195)) (node (lf 1035923583082487942) (lf 3424633) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530505183301) (lf 14967087323)) (node (node (lf 113811198697611) (lf 3482023) (lf 113811198697611) (lf 113811198697611)) (lf 61026049810471) (lf 972891882211819656) (lf 193520556818520)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (lf 3557072917) (lf 131406606491791) (lf 108807751488355205487820840))) (node (node (node (lf 13355835527) (lf 68727597867061) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399830) (lf 3293535) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16845873339) (lf 9076798002144061472918)) (node (node (lf 3020136459) (lf 16980599019) (lf 3020136459) (lf 3020136459)) (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (lf 1026932878649892996) (lf 139103053766813)) (node (node (lf 96766755192968) (lf 3375377) (lf 96766755192968) (lf 96766755192968)) (lf 131403519221903) (lf 129206375243915) (lf 1892581)) (node (node (lf 101715094462613) (lf 3522863) (lf 101715094462613) (lf 101715094462613)) (lf 4228325431) (lf 132505178595473) (lf 16846250187))) (node (node (node (lf 40133852209157) (lf 1135043461982617780) (lf 40133852209157) (lf 40133852209157)) (node (lf 29139809902597) (lf 3424613) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472861) (lf 66526963769369)) (node (node (lf 9887797121271134765060) (lf 16980599029) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 58827026571307) (lf 1966192) (lf 58827026571307) (lf 58827026571307)) (lf 127007083520135) (lf 9298167940976408625308)) (node (node (lf 117108525703317) (lf 3293463) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 14027432133) (lf 1892455)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (lf 16577388695) (lf 712789) (lf 15369609389)))) (node (node (node (node (lf 565253) (lf 16175194343) (lf 565253) (lf 565253)) (node (lf 981886983818403978) (lf 3539273) (lf 981886983818403978) (lf 981886983818403978)) (lf 106115288719513) (lf 14832804037)) (node (node (lf 92919001391241) (lf 2039929) (lf 92919001391241) (lf 92919001391241)) (node (lf 56627600613383) (lf 3195253) (lf 56627600613383) (lf 56627600613383)) (lf 175926223028280) (lf 9150593986187843240136)) (node (node (lf 81605370723245044522893318) (lf 3195139) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 3020251173) (lf 12101532535098123517960) (lf 15101321375)) (node (node (lf 100615985504407) (lf 3490079) (lf 100615985504407) (lf 100615985504407)) (lf 450613) (lf 114912858267791) (lf 66527500754985))) (node (node (node (lf 2617368583) (lf 202317723713640) (lf 2617368583) (lf 2617368583)) (node (lf 17044242358287) (lf 3293523) (lf 17044242358287) (lf 17044242358287)) (lf 9150449853405433594024) (lf 5839052823)) (node (node (lf 2885902347) (lf 136905708437720) (lf 2885902347) (lf 2885902347)) (node (lf 31338833174565) (lf 3539321) (lf 31338833174565) (lf 31338833174565)) (lf 11953940565910847266820) (lf 14967070923)) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (lf 61027123585063) (lf 58829174317131) (lf 123710025212113)) (node (node (lf 48932092846103) (lf 3522857) (lf 48932092846103) (lf 48932092846103)) (lf 12685090997) (lf 8781650092566125297806) (lf 7449960523))) (node (node (node (lf 7305658333200028598407) (lf 68727329300533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 122606218076311) (lf 3440993) (lf 122606218076311) (lf 122606218076311)) (lf 1126003273486385306) (lf 53332287348761)) (node (node (lf 3020038149) (lf 139105067163835) (lf 3020038149) (lf 3020038149)) (node (lf 97318121824393) (lf 1179664) (lf 97318121824393) (lf 97318121824393)) (lf 47834058006599) (lf 139103322218701)) (node (node (lf 114361021636744) (lf 3490065) (lf 114361021636744) (lf 114361021636744)) (lf 792729753094504590) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 119309428007063) (lf 3277107) (lf 119309428007063) (lf 119309428007063)) (lf 4228309031) (lf 132506252353741) (lf 16175161517))) (node (node (node (lf 40134926016521) (lf 66528440279095) (lf 40134926016521) (lf 40134926016521)) (node (lf 10773348923201055662084) (lf 3309929) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 139100905906333) (lf 123709622509769)) (node (node (lf 25839664226315) (lf 139105067049149) (lf 25839664226315) (lf 25839664226315)) (lf 10994736881380184383498) (lf 963883583378350214) (lf 53332690001999)) (node (node (lf 99516339626117) (lf 3473689) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 1695823) (lf 7047274535)) (node (node (lf 50031738740763) (lf 3473729) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 1761493) (lf 1080992568731861164))))) (node (node (node (node (node (lf 1106053) (lf 62129856929871) (lf 1106053) (lf 1106053)) (node (lf 87421711769739) (lf 3260741) (lf 87421711769739) (lf 87421711769739)) (lf 35737953542169) (lf 5973385285)) (node (node (lf 92918464454791) (lf 16712130791) (lf 92918464454791) (lf 92918464454791)) (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 136903762043033)) (node (node (lf 25840603766799) (lf 16846348527) (lf 25840603766799) (lf 25840603766799)) (lf 102815948431499) (lf 57729259987013) (lf 12913153249393756520526)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 52232104534031) (lf 16577847527))) (node (node (node (lf 13221568645) (lf 132507191861423) (lf 13221568645) (lf 13221568645)) (node (lf 103914386186389) (lf 3457357) (lf 103914386186389) (lf 103914386186389)) (lf 106115288703145) (lf 16443416725)) (node (node (lf 7379382255801213173892) (lf 66527500640313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196615) (lf 3211639) (lf 96218610196615) (lf 96218610196615)) (lf 106115490054320) (lf 6376087627)) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 119310502125705) (lf 122609976598687)) (node (node (lf 100615985488007) (lf 3309861) (lf 100615985488007) (lf 100615985488007)) (lf 1532085) (lf 113813078204559) (lf 66527500738633))) (node (node (node (lf 79187223900077411688054791) (lf 16175194321) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 52231030431771) (lf 3277145) (lf 52231030431771) (lf 52231030431771)) (lf 4228341787) (lf 14564384919)) (node (node (lf 11476885643) (lf 136905573990584) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999397) (lf 3277179) (lf 57728185999397) (lf 57728185999397)) (lf 125908377215173) (lf 16846119067)) (node (node (lf 1187857) (lf 3260681) (lf 1187857) (lf 1187857)) (lf 11142328842320922066958) (lf 50033081278475) (lf 123709958095064)) (node (node (lf 10330428896601853558792) (lf 3375405) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685058197) (lf 132505178595533) (lf 13355992209000575352874))) (node (node (node (lf 22541666164743) (lf 139104933028053) (lf 22541666164743) (lf 22541666164743)) (node (lf 122056462254230) (lf 3162467) (lf 122056462254230) (lf 122056462254230)) (lf 139100906021037) (lf 66526963769429)) (node (node (lf 3020136453) (lf 1135045110511911098) (lf 3020136453) (lf 3020136453)) (node (lf 792726454291169416) (lf 1409068) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027736550504854519879) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (lf 1071952929991475342) (lf 5167996997) (lf 7852564517)) (node (node (lf 972861642219094152) (lf 3178809) (lf 972861642219094152) (lf 972861642219094152)) (lf 7986405399) (lf 132505178546321) (lf 16175112397)))) (node (node (node (node (lf 1089541) (lf 62129856700463) (lf 1089541) (lf 1089541)) (node (lf 120407060603019) (lf 3293511) (lf 120407060603019) (lf 120407060603019)) (lf 35737953443865) (lf 5704818709)) (node (node (lf 110512261111943) (lf 136905775440055) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517413499013) (lf 3408241) (lf 99517413499013) (lf 99517413499013)) (lf 34638576082975) (lf 136903762026697)) (node (node (lf 43432789794827) (lf 16779231470) (lf 43432789794827) (lf 43432789794827)) (lf 129205167055019) (lf 48933166948361) (lf 15101321435)) (node (node (lf 30238247673863) (lf 3375389) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607889) (lf 12322920488879339946054) (lf 16577781927))) (node (node (node (lf 882795696851320965) (lf 16040911055) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 103364630364308) (lf 3457359) (lf 103364630364308) (lf 103364630364308)) (lf 136901614280873) (lf 5973401671)) (node (node (lf 7379454317793767399556) (lf 113643491687329514818043960) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 127004935774343) (lf 3309943) (lf 127004935774343) (lf 127004935774343)) (lf 106115490054320) (lf 6107521051)) (node (node (lf 113811198713999) (lf 3350935) (lf 113811198713999) (lf 113811198713999)) (lf 846773498580123812) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 963870386017198214) (lf 3260711) (lf 963870386017198214) (lf 963870386017198214)) (lf 3825639461) (lf 131406606491847) (lf 66528037642281))) (node (node (node (lf 13355786375) (lf 2007157) (lf 13355786375) (lf 13355786375)) (node (lf 52231030431759) (lf 3211615) (lf 52231030431759) (lf 52231030431759)) (lf 8254873627) (lf 16577650887)) (node (node (lf 1946296331) (lf 68727731871803) (lf 1946296331) (lf 1946296331)) (node (lf 10920940888539839889416) (lf 3391869) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747289221) (lf 123709890977949)) (node (node (lf 114908697059465) (lf 3293453) (lf 114908697059465) (lf 114908697059465)) (lf 97318524510375) (lf 129206509478091) (lf 876645)) (node (node (lf 10330573028832560988168) (lf 3522861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16443154581) (lf 114912858284177) (lf 1925291))) (node (node (node (lf 22541129293829) (lf 136905641074869) (lf 22541129293829) (lf 22541129293829)) (node (lf 29140078370853) (lf 3309923) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 66526426865689)) (node (node (lf 9887652997286160580612) (lf 208915598884980) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 1400875) (lf 1671244) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 9298167940976811344028)) (node (node (lf 10182981059645553156100) (lf 3211543) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 132503030849709) (lf 121509793849541) (lf 1876165)) (node (node (lf 972878684850651272) (lf 3244351) (lf 972878684850651272) (lf 972878684850651272)) (lf 16577405111) (lf 8855378520966094717072) (lf 16174915757)))) (node (node (node (node (lf 4630585349) (lf 16175194347) (lf 4630585349) (lf 4630585349)) (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (lf 94298575369917379513745432) (lf 14564368581)) (node (node (lf 92919001325701) (lf 16577650871) (lf 92919001325701) (lf 92919001325701)) (node (lf 30239724216359) (lf 3506545) (lf 30239724216359) (lf 30239724216359)) (lf 1581121) (lf 123709622395033)) (node (node (lf 43433863536647) (lf 137455464202462) (lf 43433863536647) (lf 43433863536647)) (lf 1053944578930204810) (lf 12101460469257547055112) (lf 123710025162911)) (node (node (lf 10256777044238889312262) (lf 3522845) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8855301943827497320592) (lf 12322920488879339913230) (lf 62129454243913))) (node (node (node (lf 2617319431) (lf 8855513644349823500462) (lf 2617319431) (lf 2617319431)) (node (lf 990895282651873428) (lf 3195219) (lf 990895282651873428) (lf 990895282651873428)) (lf 136902151184537) (lf 7986733143)) (node (node (lf 352267) (lf 136905775554745) (lf 352267) (lf 352267)) (node (lf 1035927981128999046) (lf 3449251) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 42336097181701) (lf 14832853195)) (node (node (lf 96217938911367) (lf 3514795) (lf 96217938911367) (lf 96217938911367)) (lf 61027123585067) (lf 972891882211803272) (lf 23623114846)) (node (node (lf 31337759301653) (lf 3424553) (lf 31337759301653) (lf 31337759301653)) (lf 7852171301) (lf 8781650092566125297862) (lf 108807751456828358694338600))) (node (node (node (lf 11208417415) (lf 66528306044981) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399822) (lf 3318163) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12550758555) (lf 1777753)) (node (node (lf 5167620107) (lf 16980599003) (lf 5167620107) (lf 5167620107)) (node (lf 101716168335525) (lf 3506557) (lf 101716168335525) (lf 101716168335525)) (lf 1026937276696404100) (lf 123709890928845)) (node (node (lf 114358941237384) (lf 3408145) (lf 114358941237384) (lf 114358941237384)) (lf 96218744414351) (lf 129207314800843) (lf 1925349)) (node (node (lf 119307280507029) (lf 3162419) (lf 119307280507029) (lf 119307280507029)) (lf 3825655847) (lf 123709085556937) (lf 16846250155))) (node (node (node (lf 40134925950981) (lf 1117027413064843444) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528894308389) (lf 3359079) (lf 55528894308389) (lf 55528894308389)) (lf 103915996946589) (lf 66526426767385)) (node (node (lf 9887797121271134814212) (lf 139105067245789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337163) (lf 2031736) (lf 58826892337163) (lf 58826892337163)) (lf 127008023109831) (lf 1826911)) (node (node (lf 99516071190661) (lf 3326231) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 14832771277) (lf 7449944167)) (node (node (lf 50029859676187) (lf 3375425) (lf 50029859676187) (lf 50029859676187)) (lf 1107986675685179542) (lf 745557) (lf 16980222125)))) (node (node (node (node (lf 4630683653) (lf 132507192058063) (lf 4630683653) (lf 4630683653)) (node (lf 981886983952621706) (lf 3244363) (lf 981886983952621706) (lf 981886983952621706)) (lf 136902151184567) (lf 16443482325)) (node (node (lf 110511187435657) (lf 66528440393833) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724199943) (lf 3277173) (lf 30239724199943) (lf 30239724199943)) (lf 21475369022) (lf 8265118743802991411352)) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (lf 164929764409380) (lf 114912455614661) (lf 14967070927)) (node (node (lf 118208171548823) (lf 3522847) (lf 118208171548823) (lf 118208171548823)) (lf 483381) (lf 122609573945487) (lf 57731273269289))) (node (node (node (lf 4764852231) (lf 202317723713640) (lf 4764852231) (lf 4764852231)) (node (lf 34636696870935) (lf 3342675) (lf 34636696870935) (lf 34636696870935)) (lf 9150449853405433594008) (lf 103367511432038939215052822)) (node (node (lf 5033517067) (lf 136905708437688) (lf 5033517067) (lf 5033517067)) (node (lf 22542605918217) (lf 3162491) (lf 22542605918217) (lf 22542605918217)) (lf 11953940565911115702276) (lf 16846151899)) (node (node (lf 6420178585566483398790) (lf 3457287) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 61026049777679) (lf 43435877294091) (lf 123710025179345)) (node (node (lf 31337759285257) (lf 3244331) (lf 31337759285257) (lf 31337759285257)) (lf 12416622757) (lf 8781650092566125265038) (lf 7449960491))) (node (node (node (lf 1122313) (lf 68727329169461) (lf 1122313) (lf 1122313)) (node (lf 122606218076303) (lf 3473761) (lf 122606218076303) (lf 122606218076303)) (lf 106115557187757) (lf 66526426882121)) (node (node (lf 5167521797) (lf 139105067032763) (lf 5167521797) (lf 5167521797)) (node (lf 101716168335497) (lf 1245208) (lf 101716168335497) (lf 101716168335497)) (lf 56630151028807) (lf 123709890863261)) (node (node (lf 1220629) (lf 3522833) (lf 1220629) (lf 1220629)) (lf 1071953480082866342) (lf 1053955576194228362) (lf 7852597349)) (node (node (lf 101715094446217) (lf 3309875) (lf 101715094446217) (lf 101715094446217)) (lf 4228309015) (lf 123709085556881) (lf 16980467917))) (node (node (node (lf 40134926082057) (lf 66528440148023) (lf 40134926082057) (lf 40134926082057)) (node (lf 10773348927599102173188) (lf 3342697) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9298023808194401697964) (lf 136904298930391)) (node (node (lf 43431850270731) (lf 16980549853) (lf 43431850270731) (lf 43431850270731)) (lf 10994736881380318601226) (lf 1035945575462789254) (lf 53332690001951)) (node (node (lf 117108525670533) (lf 3490073) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 52232104534087) (lf 7986864231)) (node (node (lf 10404224882845128286218) (lf 3506497) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 66524816023607) (lf 1794261) (lf 1135039063197843628))))) (node (node (node (node (node (lf 1138821) (lf 62129856929839) (lf 1138821) (lf 1138821)) (node (lf 102815008792731) (lf 3293509) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 7852466261)) (node (node (lf 110510650499207) (lf 16712130775) (lf 110510650499207) (lf 110510650499207)) (node (lf 99517145063557) (lf 3309935) (lf 99517145063557) (lf 99517145063557)) (lf 35738356211759) (lf 123709622493385)) (node (node (lf 43432789811215) (lf 16846348511) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 40136939708425) (lf 12913153249393756520478)) (node (node (lf 17044108140551) (lf 3277083) (lf 17044108140551) (lf 17044108140551)) (lf 106114751733905) (lf 61029271330887) (lf 16040911047))) (node (node (node (lf 11074183301) (lf 16040943823) (lf 11074183301) (lf 11074183301)) (node (lf 121506572230805) (lf 3539277) (lf 121506572230805) (lf 121506572230805)) (lf 106115288703129) (lf 9003002018649834291348)) (node (node (lf 7379454313395251101828) (lf 13872496543863466164312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 3228023) (lf 127005338443943) (lf 127005338443943)) (lf 12953551032) (lf 8255168603)) (node (node (lf 113809185431687) (lf 3293443) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 119310502109321) (lf 14967038111)) (node (node (lf 118208171532423) (lf 3326245) (lf 118208171532423) (lf 118208171532423)) (lf 1532087) (lf 131406606491851) (lf 66527500738601))) (node (node (node (lf 9597689991) (lf 16175194289) (lf 9597689991) (lf 9597689991)) (node (lf 34636696838159) (lf 3293529) (lf 34636696838159) (lf 34636696838159)) (lf 8254906427) (lf 14967038151)) (node (node (lf 13624369291) (lf 2056315) (lf 13624369291) (lf 13624369291)) (node (lf 57728185999369) (lf 3309947) (lf 57728185999369) (lf 57728185999369)) (lf 117111478853765) (lf 9224371956933029609626)) (node (node (lf 1140973577) (lf 3178765) (lf 1140973577) (lf 1140973577)) (lf 11142328850567594852366) (lf 12175328519691929477130) (lf 123709958095056)) (node (node (lf 10330573011789929414664) (lf 3391789) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16443220149) (lf 114912858316945) (lf 1958123))) (node (node (node (lf 40133852209159) (lf 139104933028021) (lf 40133852209159) (lf 40133852209159)) (node (lf 122056462254222) (lf 3195235) (lf 122056462254222) (lf 122056462254222)) (lf 139100906021021) (lf 53332287332377)) (node (node (lf 5167620101) (lf 2072701) (lf 5167620101) (lf 5167620101)) (node (lf 828755251310133384) (lf 1425454) (lf 828755251310133384) (lf 828755251310133384)) (lf 12027736550504451858438) (lf 139103053652125)) (node (node (lf 10182836931263069331460) (lf 3293461) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 97318524526761) (lf 182524098199620) (lf 6778560549)) (node (node (lf 972878684850667668) (lf 3211577) (lf 972878684850667668) (lf 972878684850667668)) (lf 93696104730989123407757334) (lf 132506252353681) (lf 16175112365)))) (node (node (node (node (lf 73733) (lf 61030076637231) (lf 73733) (lf 73733)) (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 7852433429)) (node (node (lf 84122371432581) (lf 136905775308983) (lf 84122371432581) (lf 84122371432581)) (node (lf 1026919682362613892) (lf 3441009) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 34638307647519) (lf 119311307448473)) (node (node (lf 43433863536651) (lf 16779231454) (lf 43433863536651) (lf 43433863536651)) (lf 129204361715851) (lf 57729259970569) (lf 123710025195679)) (node (node (lf 30238650327047) (lf 3391773) (lf 30238650327047) (lf 30238650327047)) (lf 7084346957107568115856) (lf 12322848423038629232654) (lf 15503777959))) (node (node (node (lf 1105927) (lf 16040911023) (lf 1105927) (lf 1105927)) (node (lf 120956816408724) (lf 3490127) (lf 120956816408724) (lf 120956816408724)) (lf 136901614280857) (lf 7986683991)) (node (node (lf 1138699) (lf 13872496543862660726840) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 3342711) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 8255135771)) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (lf 1433647) (lf 936859236700815496) (lf 193520556818520)) (node (node (lf 963870386419851398) (lf 3309863) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825639445) (lf 122609439662223) (lf 62129453998121))) (node (node (node (lf 10134610055) (lf 68727597867109) (lf 10134610055) (lf 10134610055)) (node (lf 10551816850382935736334) (lf 3244383) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12685107371) (lf 14430036119)) (node (node (lf 3020038155) (lf 1702428837122228282) (lf 3020038155) (lf 3020038155)) (node (lf 10920940896786378440712) (lf 3416479) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 125907840311429) (lf 139103053766861)) (node (node (lf 114910844559503) (lf 3211535) (lf 114910844559503) (lf 114910844559503)) (lf 97318524477583) (lf 113813212455051) (lf 876647)) (node (node (lf 10330573028832560971784) (lf 3359023) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 9002857885867424645268) (lf 132506252353743) (lf 16846282987))) (node (node (node (lf 40133315338245) (lf 1135043461982748884) (lf 40133315338245) (lf 40133315338245)) (node (lf 24741763391493) (lf 3342691) (lf 24741763391493) (lf 24741763391493)) (lf 106115557073053) (lf 66526963769417)) (node (node (lf 9887797112474236436484) (lf 25502392442) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 32438747504683) (lf 1687630) (lf 32438747504683) (lf 32438747504683)) (lf 113812943986823) (lf 9298167940976811278492)) (node (node (lf 86321931657349) (lf 3227927) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 13758980293) (lf 1876133)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (lf 12282290327) (lf 8855446076609906966672) (lf 16980418765)))) (node (node (node (node (lf 172037) (lf 132507192090831) (lf 172037) (lf 172037)) (node (lf 981871590655615114) (lf 3457353) (lf 981871590655615114) (lf 981871590655615114)) (lf 94300641405253634983526424) (lf 16443449557)) (node (node (lf 110511187370117) (lf 135805189939383) (lf 110511187370117) (lf 110511187370117)) (node (lf 25841275035655) (lf 3539313) (lf 25841275035655) (lf 25841275035655)) (lf 175926223028280) (lf 136904298930329)) (node (node (lf 43433863667727) (lf 3162371) (lf 43433863667727) (lf 43433863667727)) (lf 1053944579064422538) (lf 12101532526851584983048) (lf 15101321423)) (node (node (lf 10256777044239291965446) (lf 3359007) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8855301943827497287824) (lf 100949364644899552838074382) (lf 62129454243881))) (node (node (node (lf 4764803079) (lf 1974385) (lf 4764803079) (lf 4764803079)) (node (lf 120958896808084) (lf 3227987) (lf 120958896808084) (lf 120958896808084)) (lf 136901614182553) (lf 6376054807)) (node (node (lf 614411) (lf 136905775325369) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 3473785) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55531042086981) (lf 16846135515)) (node (node (lf 113810124955783) (lf 3547567) (lf 113810124955783) (lf 113810124955783)) (lf 61026049810447) (lf 1663051) (lf 193520556818520)) (node (node (lf 48929945346069) (lf 3457321) (lf 48929945346069) (lf 48929945346069)) (lf 7852171285) (lf 8191291231262545068174) (lf 1925227))) (node (node (node (lf 13355901063) (lf 66528305913909) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777367054) (lf 3375457) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 16845856939) (lf 53332287348809)) (node (node (lf 5167751179) (lf 16980598971) (lf 5167751179) (lf 5167751179)) (node (lf 92919941079177) (lf 3539325) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 139103322218709)) (node (node (lf 936845489248256136) (lf 3440913) (lf 936845489248256136) (lf 936845489248256136)) (lf 131403384971431) (lf 120410416439435) (lf 1925351)) (node (node (lf 101715094462601) (lf 3195187) (lf 101715094462601) (lf 101715094462601)) (lf 3825655831) (lf 132505178579145) (lf 16980517099))) (node (node (node (lf 22541666230281) (lf 1135041811574325428) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528088969221) (lf 3424615) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971885) (lf 103971162662587912732344344)) (node (node (lf 1171471) (lf 139105067245757) (lf 1171471) (lf 1171471)) (node (lf 32438747488267) (lf 2064508) (lf 32438747488267) (lf 32438747488267)) (lf 118211393151111) (lf 53332690034767)) (node (node (lf 117108257235077) (lf 3408153) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 14832738501) (lf 7986815079)) (node (node (lf 32437673615371) (lf 3408193) (lf 32437673615371) (lf 32437673615371)) (lf 1515577) (lf 745559) (lf 1135039063198040268)))) (node (node (node (node (lf 4630814725) (lf 132507192058031) (lf 4630814725) (lf 4630814725)) (node (lf 1286173) (lf 3260747) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 14832803989)) (node (node (lf 110512261177481) (lf 66528306077785) (lf 110512261177481) (lf 110512261177481)) (node (lf 10847144912192706764806) (lf 3309941) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 175926223028280) (lf 9150593986187843240088)) (node (node (lf 96216999387275) (lf 3227907) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 119310502125765) (lf 122610245034143)) (node (node (lf 100615582834823) (lf 3178789) (lf 100615582834823) (lf 100615582834823)) (lf 483383) (lf 131405666967695) (lf 66528037642341))) (node (node (node (lf 2617434119) (lf 24696987758) (lf 2617434119) (lf 2617434119)) (node (lf 52228882915351) (lf 3391829) (lf 52228882915351) (lf 52228882915351)) (lf 9150418326558640242840) (lf 14967054551)) (node (node (lf 10403045515) (lf 1121531563521802424) (lf 10403045515) (lf 10403045515)) (node (lf 31338833174537) (lf 3187075) (lf 31338833174537) (lf 31338833174537)) (lf 117111747322053) (lf 14967070875)) (node (node (lf 7600770206283894702214) (lf 3490055) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 61027123585039) (lf 58829979623499) (lf 123709890961617)) (node (node (lf 48929945329673) (lf 3260715) (lf 48929945329673) (lf 48929945329673)) (lf 12416622741) (lf 8781650092016033906830) (lf 8255266891))) (node (node (node (lf 13745036271623) (lf 13724918087123332661300) (lf 13745036271623) (lf 13745036271623)) (node (lf 122606218043535) (lf 3490145) (lf 122606218043535) (lf 122606218043535)) (lf 106115557187741) (lf 48934106505241)) (node (node (lf 3020136465) (lf 16846250203) (lf 3020136465) (lf 3020136465)) (node (lf 101716705222793) (lf 1277980) (lf 101716705222793) (lf 101716705222793)) (lf 43435608825863) (lf 139103322218653)) (node (node (lf 15944596496389) (lf 3178773) (lf 15944596496389) (lf 15944596496389)) (lf 8781442908838841073806) (lf 1053962173263995018) (lf 7047258181)) (node (node (lf 119307280490633) (lf 3326259) (lf 119307280490633) (lf 119307280490633)) (lf 7986470967) (lf 132505178579089) (lf 16980467885))) (node (node (node (lf 79790579942186610048679940) (lf 1684412239321022550) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10773348927599370608644) (lf 3391851) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9298023808194401697948) (lf 123709622509721)) (node (node (lf 17043571204103) (lf 16980549821) (lf 17043571204103) (lf 17043571204103)) (lf 102816082665643) (lf 1035945575865442438) (lf 53332689936415)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 61028197556295) (lf 7449927719)) (node (node (lf 10404368998033204142090) (lf 3522881) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 31339772715033) (lf 1794263) (lf 1135035764260307116))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313e1328267024606b25edcc4917b530c6578815d04422b7c0f7822d171a2bdc11780b3002e2b7460089c90472311c32a86130c021a8c6188445048a0804399898114b22464497895f159a31360b38c4b876e23c2618cc3118930ebc1db849b17ab2f544784c4783ce07b402481ae988b12744fb892f159a23bc478844d17931abc5e44c438caa31063998c3f94be24d44fe849c987b126c61dc9fd187324d452f8738986f126c61ac73313fa30ce5308a5e9863059c4af8919130208042268c21984223ba617c843185b1274615ca9118532a4c4fd4c2793f2309655a89789847183c4788c21959a24bc60fc9f709392f6e5788adf02ba180c371816d15da257c48c898117b607f40ff844d0d5223bc566892f13ee296424d81c10e6530763898c1b921e244c3e788e498332a5c1678c17926e26ea607c88f1185301e0ae8adf03de08bc116847308d6117c1d485630836303c0f381e30c26027437485ff0d3622246034c0f82ba2b7c0f7822f045a11cc235845f07522bc420d83f3180e2bd46058c0f09553056499880318272a4441f4c1192662a445e14c0f871a0e1c5798ae3181b1eb45fe4c0b8caa19bc0f68c09813a2baa603c5631186184c5f786e8980b2a34601cacf159930064a3894b123224844c0896302ce05a41ce85f50401024e0498aea97f307bc2558375071a0e1c5738af315c61eb45ff826507e62fe25ffc6f517fb210c3978bfb95222a4c52e4bf983de099c0958aef101a20fc5468bf7925e2b345fac8ef118e243a5f9cadf02ba07bc116846b08be0ea44448adf02ba07bc116846b08be0ea420e822f1186184c5f8c60117df1acc35b890e965f2cbc5664bed925e29643974beb8336106c13281e717d31acc309863f0c012f8e0cd8be30106048c0f2863f04c52f8e0cd8be317cf18fc1324be5811e002a5f1c19b03ca023c130811d00152f861fb840f179e078a5eec88f08461a1445f49c995b62b8456e8af111ce12540ae822115be07bc116822f0166005c07780ed0ac60c645ed891912be059c0b4839b073a0eac1d783b7076617cc30186090c1a07f423e88f10dd2260c4c283a708a62b2c5668ad30bfe1acc48e892104ca24ec497893304ce2a9448f8185009e24e44fb8a59151a2ac44e48a2501ee04a408e812b00062b9c0058aef011e0c7424c872f0ace0cc419a857d107e01145798bdd15ea22c4455877711052f76487888509fe0adc5ee88b70d322bac0348bdf95c60e2c1744bdd83da10dc571806915d617942994bdb8632158c56e8af111ce12544c081fd03fe110422686a30d5211f447786e907760f1c566861303da24bc04e8a5915d61cbc3378bd9918a2bd25ebc92f159a23c25eacacd159e27da5e9c92f159a23ba5e8c3f707f207b45e7c09b15c52f3644388c29797137c28a4bc98c1e2f1e100816d178b260455f895e97871ebc4214bc1898614d25dfcb7511852ef61f6890e97770e941d3843897732ee43a487470d962dd25dcc70f0e2a2dd45d1874a976f1d243a386b916e92ed60038283050e0c541d48889170d2ece38b8833025a17442de4bb1865a2b920d9c1b3036e146a5d7cafd175b2a3441f4bab90ca218c3008b6d0e26221c4894ba99726240a5bcc71316f12e9e57d856101920d923eec90d110a1f745d2c7ef0eb12e4646a8b9097471b5c365860097431c4c5cfc887121d2e4e4318b9316da221c4864b9d8e2e2e6e419891097331fc45724b97957e267a5cac8d7121d2e4e43288630c022db45c8c70d12212e3e38b85d10e812e3623c846707512e2e0f18adc9713218c45e4b879052234c4864b8596ea1cf446a890e96eb19f45ba4b839206231446b8b1c9703121424b4b7f82be058c59c4b7d841a08ba5bdc4b509622ce60018b390bf12de6443865296ef1d1c3a5863f0e1a2dd6344860096e7049408f800a85ef0bdc085834696e3017403b807915c62bac1bf884b0fb61f9c3f68b5b0eb21e1c3c4852f05ca185401584d6965b0e2c59647d78fc61f5c3ac4b6f916a0baa5b6c829105e1d625b5c84f11612da654989c896cf14d429984c109861d64279800a96cb175458b85350a661d0425f86470c012d8e47888b116bf2d7c5664b61952a21025afcacf15612d76016800a96b71f1c29a85330eda2d663c3875896af2b3c5114b55825a055a5a9c99316a3298456a4b4f8ba61cc45a6c6ff15dd2d2e57b8b498fd22bb25a3caf31046212a5a2c6ff0e612d0e536875096830bbc1a34b3f8d92180259ecb3310952cee0018929124d2ce651c8b37950a248a59acaed0fba2bda599c7c705d60ba43b78b318f121d62212c419084a0ea2593c223164e1ce2597cacf14b12cb63eb87e30eb22cae40d884a9653088c593ca59131f2b3c4c74b258e6e2c8e4cb8ad914ad2c86177831c963f23144618867111a0ea258ec42d08420ea258dc7ab11612c663d688b0962f19ec3438600962b1f945764b1389062b9a588c5f9146a24745528882961f1a4c34b8aeb15ba01f40e74b0d890a1be40fd825304aa00e40ca4b0b87e6067444c48758c4a0f3443a4b0388222c0c0508adc96131eac33788a6960f2b8c1538ae6960b170426185b50a9e002a581c3f7081e0b9e1738ae296031eac337851295ff13ac262860095fb2014404875095f7030c2b04af98b6a16f4061855e87b322c445383d91105) (q (ReplayFast.packedGroup 6 0x32b655f89d4995701746294ca98546329e19582e2994b207c40c8758978b128424e83af088a2f12651c0a115c5314e0a48959126627ec52e849d048a1cd2526cac1149907fe5788ae904422b7c0ae81ef045e08b40768c9715ee07fc00b80b3194630ec0fec4a1093a0fec202844518a607f2651c667038212844fb892f159a32941ce83b703fa23b44c286af124228dc6514ca582da257c48c898118b207f2651c65b0cce17e2650cc290939327e2508c9d9856210a64bc47b0dce2b940718aec98fb10443398c658e722f9e52f893513fa12820ffc22115c22ba4076815d15be07bc116822f15e22b740ff8be707ee319457686d10c0212840ce8c7c97cf2bc407681ff15ba0884570815d15be07bc1178c9715da1b44300819d17ce079a64dc49d193330a40a44c9795e203b40ff8add15c205741108adf03de08bc632822c83ff2b74570815d04422b7c0f7822d045e02cc00b86030c261b8c0b48aed12be038c48c8ae5130231440fe81ff0336111435481e70e6a0fdc64aca631202126a649c5f902da324635783b711d9323e328864904c9323645e86431189322e1d0816d089a183c4764c898e72321e0a48c8594ba320e54989589903052463fc4a1185330a44ac4c7d93fa24d41328a5f18f71bd439a4873845e08b44398c658ac6038c3748ae50d6631440cd8264980330fc39c4bc7893a240649b89fe90e7184c3718aed01c62b9462884230336079a076c22115be05740f7822d01da117c235847315b608bc57880b3002e24045e388730bfe1ba42b180ef128e300448c89170006061c2ff83a918ca2bd43398c7b09560fdc20c83ed15c601940e689791262296c39986f50dfe2bbc5de8913104e239263dc375071a0e1c5738af315c6104c3d68c7980ca0a5c0e68c75859e31c64bd89b7952626da632c02f111e1074461864509560fd41ba838705661d4c43b88bc978b08045e2816690e7057456f81ef045a11cc1178bc70c021adc359845f08d60ea45788c6515ba31d434f8873177a31c263ac41d09560e345798c750caa1ce452e8933152220fc63bc803122131d620e816498e7230c57a4c6595be05740f7822f0c021adc359822d08be11ac1d4841b121e0fcc44481e703c6027434d4bc795be05740f7822d08e611ac22f822f15e2180c309861d178e0ea457b8c71083a2bd4339873914b224bc56688ef118e113463286f5177931c6255838d070e2bcc57188c515ea31ae3398c078f5a2fce6308738978f2b7c0ae81ef045e1b8c576860315e22b740b48c0712be1be437e8b51923228cc2fc490182ba088456f81ef045a03b42398adb045e02cc00b8bc701de158c5f6815d15be07bc11684730ac608bc22f846b07522b845a886e90d6609941f5890102ba07bc56f822f045a117c23583a917d62fcc34f4b5182ba2b7c0f7822d08e62bdc117845f08d60ea45708beb15ba2bc4301861316a224025fccb2f0e692d460f783eb083a099457a86f50ce63194399844d1633297c5a888ee920305740f78beb15ba2bdc578816515ea19cc5fc41659112230a076cadb02ba088456f81ef045a08bc578801715d205941d183a707a203b457b86e50da623ec480860118d62c64122848b15ce2254486880310462bcc637c83f18132fec39a4bdd902a1d6258ccae918d62c645ee83f707da126c4fe893514be1ce432a8673117722ec57a4bdd97ba27f449a8a5f0e7219543398bd897bb126c2088af5111e22f258cc62902ba2b740d18bdd15ea2f8424d89f913fa24c449a8ab314be31bc20f8ae3163205a44af8919146617e437c87330caa19bc60481e49633182430787331632317637a8c5d15e531be605873898db24d452f873498d707bc5708c6983521c9c1324bdb95b2273a076cae902ba088456f81ef045a02cc00b88e708fa0c640768947129630045e38919124226044ea896317b5319e048800a97b72f6c222824504020e8439a86af076e297c5a888ec97b72f6c1d0816d089a199c30788ed18b72cbc39c4bdb873a0ebc100849b0df227264ff8735126e298a0b2cae915e205944e4815d04422b7c0f7822d171a31441dd847d08820fdc57b8ae90166005c5e48489048a2f6c4978acd11de23c435783b70402314e1d08c49930a2aa44ec4bdb94b21cd25e4c49b189227dc4978acd11de2f2447849c982ba088456f81ef045a2e3457b8adb045e02cc00b8bc701de27242b181b117b62fb62fd85ff0dd10596574815d04422b7c0f7822d171a2bdc11780b3002e05942fd85ff0dd2158c0778947123226044ea8bc717da1114244820107421abc1d783b71863314c4764bed8166005c1108c5a978f252c4908963128e24644c081fd03fe0e742fa816c82cb088456f815d03de08b45788b8d15ee2b6c11780b3002e30c40d88bdb18b611142448245178e18043518201130a24844ec8a3707420edc0b288f10bf22b3432d8bec978f180c39a8a59125e2b3447788f10d5e0edc5e34c658ce61ccc52c892f159a23bc47886af10a62f1a631c73518c32fec4214c5f95262a4262dc15d15be07bc1168b8d18b62bda62ec6ff15de20844884c5b9892311262cc44d11dd315e577882115e52f6e56f8c5115ca2e3457b81ef15c2313c35986010c062f6c22281fd130224644af816d075e0edc62ac8f118a72b3449789f70941314623a84630751) (ReplayFast.packedGroup 6 0x222468986010d0a068c0f348bf875e005c0b389631242252c4af891913aa2b6c56e83f702ba306c342888703ce07b45e888bf0342023c1d0800b088202bc1d480ef10ce158c5f6416595be2b7411c83f702ba059435186b30da61adc57b8abd1a3722244874be581062f9255ec89b075e005c0b3896712522a7c4af8919157a2b7c6288ae502d234663b28a5882cb2f343008c1b0c2605925e6c6851799306e60d8c469a2f344456e4b1396262b6a68ac1230015319e0428c6697e30a0c0054be39a2208843004b1395be2b841fb8ae902ba2c4c11682050d72081c6348af517c62fc456e83a9081a22245718d130c021c9c0d4890f12260fd43e782ab11ca2e243ac4d138c26230a634c3f70822103c56e8ae317c2026c0ce81ed1837184c3004bf182ba08b410386b907ee08843008bf1045a1ae41fb822119ca18025f8c8870e4e306a5f1cd110c02184c0f381ed03322f92589cadf15c20fdc57482291626104457a8be31112230c3098c6917e12f8e0d88229171a344c5f186b3189d2f8e5f186010dc62bb2689c727110e230c322826497c7158c11086e896272b7c57083af07ee2ba400b815d15ba059c4af8967123224a44ea8abd153e2c4c44d8be1081e0674571809b03da184c30086b30d6e2c2a589c15d07ee08a456e8be318a22b945c68af7075e2bd46888b1302ba0fdc1148add17c631445728b8d0dc6344c5764765925e1d92689caf7075e158c5f68d071627180435186b30eca24bc4fb849d07a6099c1d0812916251d964e38acd11de23c4307885f0e9a1d94468844b06392f8e5f1819b03ce099430987210c012c2e48789110f0a2c2a688c6851a1f06740f34d0d869220fc685c9cf15b22a2a684c15902b604745f24d0795ea34161fb82218c2607f630e88c481db088407681fd02ba2b7c0f7822f0d9a1b7c1168c910db22d7c3004d038f5a20ea680cc5115c933fe3c0829e99fb114c4864cfb910a32fe3ec8cbe99f32b9c40cc819109533de3b5875899eb10446694cf3957225f6530897c99e3062c24d89f513f224ec498899712f2095c31581cc99df29544c44ced8fda2b92675c92d1541333646388ee9793041c0a441fd84422b7c0ae81ef045a07f4076822f0dba2bb40718ae518a21b6436686010dbe2d7e44a8ce69303178457541fd95d226041108adf01da05740f78adb045e1b7c57b86d90d9a1804314822d0166005c38981fd199a2bd42088ce917921224673835110f223c45af88aa99d3195433a87490bc62baa666c88719cd07f61108adf01da05740f7822f0db21b3430087130dbe2bdc0598ae103fa27dc4978acd11de231c647890e9793126c4fb892f159a33345e44ce78e26243c2298c1c988b27d45e2cad9132d26061108adf01da05740f78adb045e1b7c57b86d90d9a180457480b3002e2b7433f87130e92339c5708bc513ee24bc56688f1076e26046224ce7833a07940a6826299cb219c6464ce38dce2bb40718c9699c30fd466fcae305462b9a66ec2cf19b71d7442f4cd9998a2e3266bc2970681335645f88f71219247e48f800299a70524668cc29092d333e4998959029133361cf8ccc9973000c1008cb9123d205e40b881d0eb1321e64387369923117c23583a8931724b44c54c4d955228da4c0c4450912260448c895f189926064c089d5040232441d04ccd889a0d444764ccb90460d72664c32105c5331e222820082d305a437e8734942328a456c8a10998b22244894cc3995e05b2660c6710ce62bac57a85e5013e2c7459e4cbf8fca1d6265ec6470f2132ee03e81cc97bb206c5ee4cb995522612410c821109532de35788ee992b325439a4cb58bca2baa64bc7eb15c9324e47e8c8c991727541d04c6d8cce2cbe307823b8e7207fe59788f081db2bc4076823b03fd0d461db860f02da257c48c89d514660e840fd85f88477005c059822102ba2b7c0f7822f045a325c2378ae508be11ac1d480e315da31b45708af715be1b8c3688601196a18a41e8835115ea19cc39c8a5914b62974497893112662b344bc89590476017c0018917123e248c48c8921124a257c4c28a39192617d43078569040108ee0a480ff0476000c0e6891712460ebc48c892512be276c6454569889a23b21a8cadf0dc61b443008cb5083a223c60786550c8a18fc32086810e722bac52e8079126625640a480f7020a041c5738aef09560fd41a885bd0ad216fa65ac62902ba2b7420d81a303c6079c02e86850d06190c57a8aeb02d2296c52e8931126626d44ac8add0836052407f810500062b9c48b891907ea257c14982a302ce2b8c1d987b1059931b61108adf02ba07bc117822d08de2b940718aed0dc61b44300845f08d631a41d44c5392ca266e59b8002903f24d44cd42418e4620842da41ff95e203b457481ff103e31b439c8a5f126a27f4250849d037a09046294c6d838206fc2508c5313fa090c636481f83fe2bc4574822115be05740f7822f0166005c40f8aed0dc61b443008bc50c5227f449a8a5f02d132ce244818f04ad05a639c87350c121be40b48cab8bf2257c55f8a32903f07fc5788ae904422b7c0ae81ef045a03b4059801701c62b946558c509033207c40c87e70eb132ae56e815d178a27f449a8a5f0e721cd432a8243195632c60f283eb03d92f165e284a1093a17d40fd83af07a605a4657c3a112be))) (q (ReplayFast.packedGroup 6 0x3ac0698aed0dc235043008af312922f3457a83fd1a62182439c8a5d14be24cc49a8a9113fa127424588fb15cd252631f864b03d123ee47d81e90d06190c57589130f56200c42048fb8ca2068c4878913172a23ec47a8b6d07520a241e740f195b62b743b28ae301362b8410f8af101da2bdc69f8ae506fa1bbc5a686ed0bfe1a8c35986b701e20f4424483d712921ce452b893b132e094c12786ff01ee2bbc2e3815692932b741fb815d0caa07a40d7805505d103c65788563075e005c69c8949082e350c39c8a5714b224ec4978997159a310c076801702d6257c4b18919124228cc4a585f901e21bf405882549a87182432c8d3a929303b400b89e513ce246448e896b12922584078816b000202c42f981950de52d362b18adb15c62b941be8add01362b841d783f701da005c0ae85fb0c06184c0b581e912be258c0c28919124227544a580f10162350c1e88489035e093c027899702ae24ec2e38a57169a1cd26a1c3a1090a1bce622824e8ddf1bcc2fe86ee9a7f2bdc570821f075e2bc4076801701a634fc37686a30d661adc6a18d310c12183c4788acd159e27dc52c849d0e66122c37f8b9b95ce2e6c5774d43875e12241eb849d13ea27dc49d892f132e2b3412988f10dfa183c69d4d418716177c59e4d3f95ba026c57083af07ee03b400b815d0bf6180c309816b03d2257c48c8917000600bc0d783d11a61341e22083a88ecb0fe457083af15e203b400b8d070d661adc3b286cf15da03546988baf0c12122c39c8ae714ba2444499880310462a4441f8af29a7b182432b8d3b995605aa3b2cd070d6e1acc35185fd081e0fe410f83af15e22bdc37985630eca34e45d7c49d175e30ea69cc017090a122c1d08ae713aa244448c88031066251c4af8aef01e205ac37f80b70162182439c8c238b26295c514cad914512ebe24e89f51276265c07680170c1205ac698895f000202c448c896b0c611d96611848509160e8457389d513b2276c4888919124224945b6883310462a645618a6b0eb62bbc5798765175d308e00b80ed01a6308c6984d07881e2bd456e83f71a0e34de5e686009a6b000c4a38d33957e245a698c16b12be246448b896b13aa28cc00183a1090a0644622cc45093934be56c89f49a0f103c6834191890a064458685f89a5b18dc0ca4d2b8fda2bca318c24f04aa18c40ca41918dfa06441294d29893a122c5734d278f5e2fca68fc1e7188e346e1f988c298d303ac64b41fd95ba2b6c07a821f07ee2bc4574815d03fa2bd42078c6917c2302c57185fd0bfe1acc35c8199013607b434d8d1b0d9e2bb468ec0eb15ca0df40a9811d17e20baa68dcaf10de617646848d1f07160dc40958af315ce34165778bfb901a2f8e39c8bcb97f620fa0fecadd15b60ebc1fb8af115d2057444d8d1103fa0ae404d81ed0caa184c30086b30d7230041e98267082e04a44f28ae71232120c64541fd95ba2b6c07a83af07ee2bc4574801702ba2b8c1fc81fd1a362f8c35986b90d9e2bb406a8d050d322bac39c8a5b14be24c449a8a1513fa1274133812902562b9c5778483074227544ed8919124a257c491816b000618340348bca9a3707f4571815d07ee2b7456d80f5043e2bc45f185fd0d661adc35c86f31a0a1a645758d1b1a3a342468f836b070a04ac5738af315de2034692c7af1a472104690cbfb0e7134762ef873915e629743d78933152231dc4204d1b8d322bac5718d1b1a3a243a68fc26303b2055268ecd0904ce04a467d83909a37177c68d87af15e5346e2ef873918c22bca689c9331522210a684cd090106056a682c1e703da0664047800b023a099a5f1c15d07ee2f8c56e41fd82ba0fdc56e8adb1a220ebc57880170caa18240f6816b013a257c57589190cae28cc2fc86a303fa1802672c6d31927324c300430386062b9a196c28110d60cb460dc7cd0eb12c4e55f8a64917f32340b2c84d11e103d65748af1162605941fd81c108222bd42068ae31a0a06c456f8adb07ee005c0ae80f50bfe1acc36986b70d722bdc11688bf0d3a027c68d83af07ee306c22083a10e72275452c8919125e257c566816d1887183c4784c1b95d20ea41e182eb181f0dc4591cae7157b122c60048bf95ee2314426823a81eb2ba40b2841115ea341430083f719262ba45898165117e0e9c1d18af107f606d40e0841115ea10345718d050c0206f411c8adf075e0fdc0ae8bed181e158c3408aeb01ea11f41168c43043903d656d80ed002e0c641be80f5128e252c48c8921122e27544b183a102da12143068abd18ce054c07b824f16461ce255ec0af1836000a45fc3fb036a07042088af51a0a180444381bd15be0fdc0ae88bf171a08b4461863f19ca344c1d448bf95e23414300888704722b7c1d783f702ba2fb42b188bf0d0218fc5758abd045a310c10e8d1388b2243a621c0ed002e02bc077894712962464490891713aa258c00183a102da12143068c1b8e72295c52d893b1262265c50a824f007a14525e8c5b715dd2af64438c8d078e0ea4229890e917f0fdc4614165875e005c0b3895f1232275456d8adf15ba2c4c0ae816515e22ba411c83f715ea103c1fe8be115c60e8404d8441090a07b430986450c021a6c36986b9045a310c37f8aef0b9a056c0aa837d009e11f41d181ae82cb2b7c56e8b1304720fdc5788ae902ba059411686b9117e) (q (ReplayFast.packedGroup 6 0x29746a8416995ee2b6c5748b2f02d134660c883a0965f2cbc5794cfb99f6244a597cadd075e005c6a9849d07a635845708b2f15da177c684838b070a0de45718ae515ce103c24183a113aa276448c892112be2a64561816b0bea182468c8738965f2b7400b80eb15ca351459783a09a8b0e146a284831aba2b9a6b0c3af01ea2cbe4ea891912be05ac3048b2e9abf2ad450a4d5d8252054c1b0830117c9354e1d78d5299cb1a9c477416995d22b7456d83af07ee005c0ae8adf02ce257c1178237123227545818ae101ea127400b89fd126a297c0b44b0388a208141048be503da078c376c199033a066c0058601075218541e1802c81eb0f4c24283a081e32ba407880f50dda2c0c6724b9f89162e7c5704d4f86ce0d8c1b082a305fe0ea2672c41115ea0fdc6728ade961b200c41f46ed95e22ba407880f5037a070439c8a5d126625640a480f714be24d44fe841115ea0fec1d783f715ee34ac586821f093a088437686b30d6e1ae41338ae10916041c5cd4d33800634cc5014b0d802e22fa4a3cb0d128d33961108ce49a1f05944624ce3802e31b639c8acb9a5622fe636816c81eb2bc457480f107ee057456e80f51596338c57988bf15ea343c0708aed0dc21b3c3008d4f15d635263d58d489a9f028434181ec9a9319bc5f94d0f87fa2b741d783f701da005c0ae8adf02ce1b9437386d312be2bb4300891901a2038c687891713aa2b9452b8a5d00060e8449d8933005e265c4ac8a911a9e356c57580a10d0607a46a4818515c203fc1274d5b8f56210a45fcb0315ba0fdc45f8ade99c72c0c6714d5980c6355608181489a8b120c69bc82315cd17162e28aee99c7338c56f4b0381be03846a24acb95e20ebc076801715ee2b2c10f80df019a2b946aa83fd16061ce452c8a5f125e24d456689fd093a35641d089d51232257c69b4d5983fa2bda581c3fd0dde2bc456e83af07ee057432a86090cde350c0b58d3115d61a8c4af8ae101421bb448c81e90bf6186c4ea8199033614d429883a10b82110427f83a90f1e0a045814d578a36146430684df175d35565788af705720ebc4f383d3093a354e4fb89fd125e24d45668a5f1aa31ce439a860902d6257c48c862b146623bc35385f893cf0ebc20b89e513ce246448e89d512c20e840b586eb195b182439c4bcd882e0e8465689e495972bc457b8adf15961b8c3688bcd0c01353e2428ae1033a1c9c13481e301ee01740a44bcd875e005c0b3895f123227541fb8bcd15ea0ff41d086eb1a1f2b740ae873902d219546878ae09a9b018c28c803d02912f3656e83f717992b2e1d7801702ce257c48c89d5122e2b7c5788add07ee057457680d101c6000c572802f15962bd46a683fd15c20e842428c3f02d135365f68d490c261ba434d86b9014208b40f18d4b833631426a4c1ed03ce02540cd800b18a208141164d4787de06ba565c3af02ce258448e89e715be0ae41fb815d1136105c11083d10dd2314435c822c81eb03c4574801715c603d410f80df01c22b2c6a2caed1a831fd45724d3f8292321439a4acb95c60fe457883af15ee2b2c39c8a59125e2b3469ccd2b1a6f310c0b54d2b92be2c3648c89d51619324e5768d2b15c9314e28d85190292183401e8baf98a605aa5a6cd3312bd2c3637583a095972bc457b8ae3081e2bd41fc83af07ee18240b5895f1232275451983a10dd61cd431585f90d46088437640f5881e2bd456e83f715be03d445fc6e50da634da439cbc512a503d61d783f9002e059c4af891913aa0e845788af701ea1ce4375ca5914be24bc49a8acd13fa12740fec44711dd03d61d783f9002e059c4af891913aa0e8457b8af1146625ac56f840f15ea2b741fb815d0c1203d437186d10c0218a42fc88cd11de2b2c49d8997161a344457040f58c1219541d783f9002e059c4af891913aa0e845788441122e2b7c2078af515ba0fdc076815d15da03440018d31005e2b840f681e710e6066c10286b904520ea400586e9004618741e740f187ee2ba40768adb01ea03c40d88411036a10340e08af515c622fc57081fd175e2bc41fb821f15da03ac572837d0e72295c49d899704421bac2ff86b30d6e324c12780f702a62d3404f869c992708841be848b169a2444573869d16da027c14282ea83fb087c57b86ef03fa027c2ec815502b603dc1b88ae709161bca4a4c6ff04a122fe45f8baf12912e7e3938b9e975f1b843678c929293087c57680eb15ca0df411086eb0bfe1acc35b8b4d0d3a027c4a44b4d91fa231245fc21f04421bb42ff86b30d6e1ae445f48fb874224b44ef48bf921e222462747658bb2027c1748157023a04ac091800b098614bc3c784fe83fb2bc439c8a59125e2b3445f88f1109a2314309869c81e303d457481fd15b62b743b28ae301360fdc07888fb0d661adc3678aed01d62b941be8949966624422f9c25304aa00e400189171236246448e895f12da05ac2f9819491f703c456d8add0eca2b8c04d8ae107ee2bc40ae8b4d15ca0df469c86e11a8218045798949179a2bd45d7848b15ce34fc69088fa975f0ff41d78bae9a7f195433781e915d6193c2ec852d02ae130c5b94d3995c62bc45708b4d15ca0df456e809b043e0ebc1fb801702ba2bb437580d50bf6180c309816b03d2257c48c8917000600bc0d783ef05d12d3656e809b075e0fdc076801702ba) (ReplayFast.packedGroup 6 0x319c08e8c1115ce0c041b08c6905c61f7c3f88b3098d30b5c1ad4c11901a20fa592c3a10ea2276c511ca8514d5273e2068ae318ce02442088af5038206d41fb8af10fd20e2c57689cf15c2288c2e98aef18d21bfc076815d15be2c946be4a2390961fac3f187d70f121e1417188bd10ce0a424e7c40d15c61fa45768c6702ba05a46b149498a9e15342a58b6712431a3430047659a6a03ba2f2ca2315da17945798af115d2026c2068ae3038206d41fd841115b603b449089cf02c61ce452b8a5f127624d44cb89fd0eca2b84694815b02a6171c07b894915dd1d965748af70e72297c49a89fd14ba24cc5488a59125e2b345768adb075e0fdc47888ef118e1d941b8883f15ce200c40689110e522bba3b2caf5109a32343b28aeb093a210c22387a112c7258c1d049cf802e30424a5cd2f139d248651185e515e62bc45748af7013610345718411038206c456d80f1075e0fdc04f8c6715d602bc49081630e72296452e892f12662b3454888f1129633ac5704d2986e234a2675cc01108603d43d0896393be33ac42f494b95b6319c578873914ba24cc5488a59125e2b3404f808515ea23c442688c5117a32346a3869d0c2a2b6c08e8aed129605442bc80c704c1252e56d811d15da05642e38aef107e200c406826115ce03141b04921802e03bc45fc94b1242258c45f4b499266285a511caf115d22bdc04d840d15c607041fd841115b6005c39c8a59125e288c5668b4918222bd41d783f702c603ac47888ef15ca21341be88bd05d20bac1f8878d05020a141d4875908821edc1d089d513b224644908a991586217c46887630d56159a608cae915972b2c57b4b4995e22ba457b809b03821794579873914ba24cc5488a5b1262285452c892f159a10345718411037a0fec56d80f1075e005c04f8c6715d602bc6088ae11afe058c0758b4915ca2bbc1be8121180220fc245880315ce360618083609aff005c565c1c10e720fec1d78aca9823319c04f808515e2070439c8a59125e2b3457a81b107ee057408e816915be03ac4788ae5109a22f46468d4706fa35fa5a4c8ef11e22d241d08c1111961e843ca8b1390be1d445898a989aff158c0ac85e90fcb1ca413445e595d2026c2068ae308222bd456d83f70fca179457647e58716177c59e884b01221fb43f28cbf0f121e1417188bd07960a422f2cae9013610345718adb07162bc40e081b5075e03b400b873914ae24ec4cb85e515c235fc2e98aef0dfe0944129811301ea02c459bc003166e276a6bfc84b10422f7c57786ff04a535f611780bf018a05642e98aef0dfe0944129811717be2fc61b08ae68bcb2bc45748af70136070439c8a5b1262285452c892f159a10345718adb0716104457a81bd07f603c41d783f7002e05746be82e905d62cf42f285d315d62bbc5f88adf02c603540758b4915ca0e84140828508820ea41f888c3117a185c43b4bf1845e08dc0a98169040e0f0c0918bf108f935f62068ae318ce0474057809f15d6021457881c10e72296c4988a1514b224bc566838b08222bd40de83fb075e0fdc00b815d02b2174c577816915be058c0758ae516920e846bf8d7d02ca22f26bfc82306020d7c3f387db054e1d626bec4411af7221444482b707520a041714d4787e606b2608c51b0a32137c26d88ef119a2dea605c889110e06b41344b4993aa276c48c89251532248c00184df0a2a12cc4f2c85f11e105a6102822e813703c4574816916922b6c5788c1115c6302c576809b15c20ebc00b8d7d07a603d46bd89d51136105e48c89e5082d026e56e8ae301362bc41fb815d1aee35d40f68aef15ce19545fd4c139266304a605c15d07ee2b746058ae1013607b40f186451afe03ac572837d02a60ba40278d469aff0ebc00b8d1d82ce257c48c89d501ea35aa605c09b1816078c56f81991a3935f600b8d6a9af72b740ae83f7013607b40f18645075e03d424589d515ce24641b8895f02b605ac2ec86030d3535e640688409aeb026c69bc3711a8930462078af515ba0fdc69b8c111ae935de2e38d5c9aeb103c57a8add07ee05740f686550d32349c5754d73924e29545364c1195b62b7404e8aeb0f5e2f94057805d081e2bd41fc83af182235bc5704c1195ba027457583af07ee005c0ae8d11182218026b8c9631552252a6b7c0ed002e354c6988a5b0c1218344988a150a3530463518d3d1a4d2d3e6088a5c96932bcc0b480f115d22d3c5a44d6b987e354a6b2ca2913e934de348886511892d3e5798adb18d22d3a5efc48b1a6d2d3e6b28ae115ba0ebc1fb8af1002e057456f8167045e08dc4af8b8d08f624641e88ae5122e275406b800301ea2d3c0f681e30c8a0fbc1f98bdf15ba103c57a86910c021afc362890e969f2b740768017013a026c5f28aeb15c602fc6b58ae706f22d3c0ac4d6d952628b26b5c3a102220bbc66b8d69939e24ec4fa849c9acf183428a4b4f8ba62bbc37f811309be09544cb8999127624cc52b8a2d169e163c29c8d3c9acb2b741fb815d1816358e6348ade981708bc581823682d303c45788ae915ee302c0b44d5d82560552605cc0b15b5354e39a8d518e7218ac37c86091a75351609481529817005c5788add1aa612741e983af07ee05745978d4513ce302c11dc8a1047535161fb840f0f5e2bd4575809d0d3207b2597c843151a2a444978933159a)))) (q (q (ReplayFast.packedGroup 6 0x1ce457a83f702ba11043758af7181e31b41d448bf95e2105c579841115ea070402e8aed075e005c6058ae50fea1f843f98af70eb222fc07980b10292321c4ad86f5126a2a5441f8803110a244a605caf1082e2bcc2088af5038210341fd805d15da0ebc00b8afd19112e96605895895fb08e439c8a5914ba297c4978933126a271c5668a9113fa210c41f8803198a12746758443174a0c74577876115fa09f45cb8a6499d70e844eb891d19c727ac2494ba5888e23bc394891312222bdc44287c91749331619f849c995b276c1d04c6d91120a8c5c48b6d06c52c8e001811b12362b044a74a33897a05b46368a048fd3040424187f0882f2bb40c881b581be33b20c8c1c107f62bb41d78ce30fd22bda050c05d15da2ba41d7801715ba06d45708a3315e60644571808901420254575800b015e35ac1e980f51ade27543d584168c630ebc5918630832301741d780ed002e0fe40c88cad0002033405881670292321c4af89530dfa246449d896b13aa265c0ca80f5049d32b602e8aed075e005c5918ae51ad63584629c7f515ed2c8e1d7801701be059c4af8919122e275400180f501fe326a519caed164633b2439cced15d918c600b80f31ae2059a0c8c3f9075e03b400b860902d6257c48c891712d6275451980f5074218c400180ff10e60642318c001016218c4439c87302912c8e02e83af01da005c06f80cf02ce257c48c891713aa000c07a80ff0292254c4ac893b1266265c52e8d5104a92b2e6568d3a836b2b7457483af002e05740da82b90112028404a8aeb001605a456f80df15ca1fb457987f515ee2cbc3d589e707a612744fb89fd125e24d45668a5f11de1ce439a86a71a7906d656e805d15d20ebc1fb801702ba2b8c20783f915ea2b2c57281b515be03343f68af316461ce452c8a5b14ba24bc4988933159a28544ac8c5315d61a643fa8d0f15ed2c8e5918ae298a71ebc6294c6d924a2592591c60902d6258448e8a430fea2bdc6958b2f0e6a1ebc315867895972b741d783f7002e057406f80cf15be059c0b48d1112be08bc11b8919040e082448b860100061a4401781e70016066c01283a9078e189a2f2caf115d2026c07883af01da005c0ae80e101a2038c56f8ae50bca2b2c1fd81c116452cde084814895972b9456f83af07ee057456e816712be246448b89d500062cdc57080f501fe2b2c5dac0330de52cde0f18d4b046d2c8e6368af708f608da565c3af01fe05244ac893314ba354a2f2c09b01c62b940708adf01a203c45788ae901da005c0ae85e5046e11ec56547f1966e0e822f2c05d15be0ebc0ae8add02ce257c48c891713aa28cc001802f0bca2b8c050809515d6002c0b48ae101ea03fc6a98a5714b624ec4988997142a095412786fd0df201042fc8d3d1acd17961d7816712be246451989d512d62b7456f83f702ba103c1fc8af5036a2b8407f814912a6256449d8933132e29746568d18836b3444117823704123144300819b0d22079a04dc7f10bca2ba404d840d15c6070456d80f115e233ac57981b515da2ed45708d2f15de171c5918b5586e22d525dac40d15c607045da4c0f90ce0a0423b83ce929325242a7854d0d022d9a5dacadb176a34dc5734bb595b62bb46bb8d048f9f127411acc1313f506d65748af101e22b6c04d85e50fe233ac579840d15c6104457a81c1036a1f3c5708d2f15de08d4572837d02a62af40968ae6846b2b846078234969b000c5a6816c846b2b841fb80ed198a2b9c096883301d62b7c0ae82e905d60a941518b8d046a0d840628455176a002a662c3f7091612744fa89f713f60bac49d892f126609ac4cb89c715220c741278337107d1f3e5788af3198a2bbc3e7837117f62b9a3e7caf115e63314577856307ee05746b18adf01d61ce45728a5d12662a4417482eb05060a041428d1518222b9c15282a70546353c005875907521f3c1ab84651af7084422d4d15823a34526b1c15b045e08dc2f48209171a0ba41f888c30d022482662c3f702563314075873915ca29741be893315220ba41758281050a2c346a78ae71ac60aa415683a90eb21ca446d89109ac70cbc39489131222235c6bd4cc582ba2b7c11b8b8d18d21ca46624d2f8dfe07040da83af01da005c69487370162298c128899d926e2672675c40d15c60fdc1c582e90fd22bb40ae8d63046e2e3415587d6939f252c1a4492b800624b449547f195b62ba404d840d15c6319c0578091013e17942088af5038206d407883af07ee2bc40768017139e2bcc3f88aed1a5e2b846948ceb15dd34be5768adb081a2b8c633841115ea07041fb811d0e7229744998a911a5e35f45774d7f8a2a14643af84bc9afb2bb456d8c6718222b9c1b88b0d06c60d84153830f174934be6338091013e33ae2e3854f0af21fbc26a86150c4223123f8cae915e203c456d809b0bca273c579840d15c6319c05781c1036a0ebc07680170fe22b846948aef024233ac0758ae506fa2af457388331b0133ae56d8c0f19d534a637f873714ae24ec4cb825304a203d40898b3699d72b6c6338121157a2b9c4198adf02ba0d841b180c505462e3411a4c6990062f8a605c93314ba1ce2598c91d14151fc62068ae318ce02142088af5038206c41fb815d02d2047456f80eb0e722b9452e893315221fc4577883f10061ca460589128fe329744998a9106fa) (q (ReplayFast.packedGroup 6 0x12a4255841b0dc125e60708ada92bb011c09f494b881e1282461caf5110a230a4a3c7e717b924ee1b18ae690e3245c001481992960d1a054c007001202a22f0c0070012029a269c4a915d112b6211842f07510b7658b85e10e95079e49b895c8157134c2ed85e110e202ac56e868b02e6189c0128a148157134c2f080ab14d206c4056837f03ce24ec57441e78bfa21c40558a6909a617840d880ad095a0dfc02e81e705ba206442283629033173c5778a6915b60d7c57341e78bfa21c40558a6909a617840d880ad15b612b41bf85cf15de01740f38c5106be32a4573435f821232020f3c4d30bc22bac2fe8871015629a40d880ad10322bd433a8adb095a173c57781e706bd24c62458cd117910d7e1bf805d046e05740be81cf001625e4025893105c6255c422832306be2cdc573481996ea2312256c37f07ee12b45748a9108222dd457a44ad88de12b2269c0ab14d22b6c02e84d306fe2bf460588190fb61f9c1fb87590f121d2c1718619065608da40ccaef06fe206457381091902251c5744c0b86fe212a5dac099011a002a597c04d09f52c4e1af8ae695230fdc5484afd94d6134a548c41117b129ae1bf87ed90961f9c40b436586ca2b9a269c0ab14d21d2c2fe8b170d1602b2055c1e710e217f4023800b004a00843138b170d16134c117823704ba314405585e70e8d02ae02380ab0e8e0dfc2e7814105460c94422835c89a7079c023800b004217f4117823708c608720f3c1e709a6179c11786190e95134e0f384d30012001c3f680a49447213c47847ed8bc217f458b874a89a705cc11741e78416079c62883a902fe08da0f3c7ed017e29a42fe81e709a6002400380a5083e029a0f3c7ed017e29a42fe81e709a72c5c51141e78012001c43880a5014e1a2c0b981e706fe189c1f784d3050a0b8a534c5e7070a0562511c009000e21c4511862702e61d2c2f085e70149288e3a580070bc228563f384d290e3185c3128a15046e314443884231a36079a492c71b121d18c64928630942b189430b8a15046e3144231874b0bc2179c056837f163a230c1f88ca6815b02b400280aa942b189411b8871878e21c24f3c1970bf225b45608a3493bf1d446b98002936319d43d2851a925b24b44d849d58742065c4eb8ac112d9265e26d884892d70bb422b834712cf200c486496185fe0d6a4a3c37f127711bc254493389160952438c7eb0fce21c2497cb49156d24a6281858c86db0db4579491d93f6128248cc3f7081e104445fcae315ba07b4439c089012a002a3a1c1e715b91c6638c8742909314e429d87f58bf21d445118a388fd31c6c488477b8f021dec28c46eb90922bca370c45d08d20ea2367c4a908c21094255463194d61d422f2c41d0955154e534875086c31c64577423b89b616520f1c427075106d6103826483230a4c3c8416782b2056c08e8c6681eb20fc42188f111de1dd43dc875d1625028637086cf0c01026e0458097001500f65788ae9013602840e081bd007a1baa078c92912cd00f657480a1081a2b8c0de81c107f600f42f28aed15e2026c1d783f7002e03c457980f501be0334572873914ba297c499893512b227f40a4849d01ee1fa4573836705d60ba41418281050a0a9c1518d4f054a0d5c00587590752154c10880ca81eb06f40e08c890162104457a81c1081a0fec57683af002e1ce407a8ae501e6251c62940f595da0ebc00b8afc81e31794576809b036a2ba405085e503222bc2050c03d0bca2bc4574809b075e0fdc076801702ba2b740508ae101e203346a98d6b03da078c52b83d31ac2122c32a81850c8a24ec6988af715ce34a41b089970c062bbc128860110661bd446a891081e32b841d780ed002e059c4af891912d6275407a80f1047600046228a14847703c41d7801702ce257c48c89d501ea245c0768631176a000a078c0b1028e18c2050c09b15d221cc5798af115ba00f42f28aed01e20ebc1fb801702ba028456f80df019a2b9449787f515ee2cbc45f88a5047522fe1d7891d07a622fc4f38a5d058e333a45fc3d3075e1ce445f860915ce05ac2418cae923b326c24e89fd126a297c39c87350c1218ac0b5895f12c2246448e89171486000c0318678925f026c0ae83f701e200f456e80a115be037c57280cd15d22bc42f28aed075e005c4ef849d07a61fa457388bf14b224bc56687f51a722bda45fcadd075e0fdc0ae87390e6a195430486f50c5607a40b58d3b033a06640cd895f0d461bdc48c860115de275441983a11226110445f83a910da23124efc3af13ee27f44978935159a297c39c87350c1218ac69d86a711de314a45fc65515ea2264337878b15d62c14298487395d22bc4078809b0bca2bb401e88bf13be21ca50ac24f04aa0f5c69649df95c20ebc00b80df1a3922fe56e83f702ba02840da8ade8ddb01ec0a440a182d208bc11b81ed03c6081c10486ec807b17945788ae9013603c402e80a1038200f4375cae106c2322220bc9df0bf224b451e4361875e005c05880ff0006248c49289db01ea300201ecae915e203c404d85e50142103457181c107f6104402e83af002e105c57988bf01be03340b18ae50e72296c52e8a5f126224cc49a8a1512b22a444fe8149093a03dc3f48ae706ce1bac1d089d513b624644928a031246000c017803d1afe2bac04c800b06022c341b046eb86ce) (ReplayFast.packedGroup 6 0x2baa29ac53515d514ce2998aea8a5714ac5754b8395ea2b8c5c18af69097212c5794ba995ea2b9c57b8ba915e12e665cc8af6894f129c57444a5894a2ba22f6c57b106e14042b181450bd917a6396857b0ac620dc28085e88bd71cb40a285630a0215ec2f545f18e5a20dc2808563028a17c2290c52115d50236575808d15c5027e5758adb013e2b8a0a6c14d15b5025e575809715b907760ee8adc83b3076456e409d95d62b6c04e8adc8127024c56d408f95b6023c56e409995d60264571409595c6025456e4a6b94d62baa048cae301222b6a042cadb010a2b8a0a8c15115b5028e15c81b1028a028a052c145036214040524393865e20dc0a282b906320e4a1c8c2b9092a0cbc18c883707210a3e15c828e961f2bc45878af48adb15b457645598ab22bba2aec57b0ac615722afc5630abd2e9e2bd8ba715cd15862bd85608aa31544576456f8ade2bb22abc55715dd156e2bd85630ab5153e576854f15dd15ae2b58aec814f051428082b9014d06ae0d88239035504fe2bd8145047204fa09ec32f0472051409e4141865e15ec0a2814082a7054c56d426784ce2b82134c26915c105560aa8ada8b7716ec57744d78ac6135a0c1c21f030506060d8818089ab140426a468195d61a0457a467d95e219f457a41a7834e2b820d4c1a915c10676570819d15b935065768d4115ed0c961928ae488df2ba4572846f15bd11d656f847515c911ee56f8ae508f62bda238caf715d211c4572437d95ca2b8c1be8ada86cf2b9c572836715c50e0e5728ae907062bca1c0cae915b60e04572436995ca2ba41b48ae686d72b9456d836b15cd050e197857b0472050a1cac32f106e12540a2831907290e3e19784950572051418c838e872f0cbc15c8145106e12541cb415982b22b6a0abc15715b5056e0ad8ada8aeb15d457645c795da2b6c2e38aee8b872bb457885c315dd15ce2b98aec962b2c5457945d995d62b6c2ec8aec8bbb2bb457885dd15b52d2e5a58af28baf2bcc57585d715d9176e5768af30bb62bc22efcaf315b6177c5764b7595ea2dd457846e78dce2b7a2b8c57115d915de2bb8aec8daf2bc436b8af68dcb2bdc3728ade8dbf2b7c57b86df15e12e8e57b8ba315e11cfe39f8af08d932bb43648af08dc72bb43718ade8dab2bb436a8af08db72bb457886db15ed1b4e57b86d315bd1b4657686d115bd1b765768adf0dba2bc2374c8e70e5a158c37447238e462bba388caef0e222bc2389c71315e11c9e3938ae08e1b1c34578473b8e762bc239ec73d15e11cae39682390af61caa38fcae10e3e2bba392cae10e4a2bba394caef0e522b82390c72115c1097e12f8ae08e371c6c578436195e20d84570471595c21c54578470f95c21c3c578474b8e962bc23a0c74115e11d263a48af08de3239c10f85630de111f624a88e7063211f25dccae115ea2bdc5dc8af086ef2b9c574837715e50dbe1b78ae886eb2ba456d837515cd0e265748af307122b8a1c6caf315b60e34574482b905620c43ac4d8188f205c43728236918b219c4624d7f915e296c559cab515651b9e57b86e715d935f664888891226243445e863f0d7a185c3004903921e2444481888510c635ce3e387589243234c46a892110c621943ac86010d022c7a490cc8d12422e0a132c26503d609a405f809a86df2b8c1b78ae69ae31a2c33f86008d2b1a5456e4d6f91a6209c4884d6b8e921d2c3888ba29acf359c38e87230c01359e2de85bb122619342a586009ac71a4c34b8aeb00f22b7266ac46108da0ea44448cd49ac310a420e83a89aa710ac0b881ec9aa32e8c3a34cf390a2058c33681cf19e622c26a5c299052e277a2dbc54f0b6d24de49b89d28fc31f845724d3d8a9a16da69cc4eb0b6d07960f28adc9a632a544adca6112b534be11180d9019a05843f84d2d90a2214c20b4b3f8daa2cfa695c5d50e8e1d243648b1684c3347402a8260882f105c1d04d298ce61cda68ec26104ce192c0d64d1b85fe0d72151c2a30746353c1ae8d19808e03040054d1180ba0ba2687c2e905c6008c1484d0980ee34163398c8686c71d5c157835d06c6030418a4ced881e127a0f1c41b03c533161308ae08ddf118c23286ee8443088457a4b3785020f3a4bcc12f0422099a055c0ab0db225e42f386d5166d25864b08ae6995f24dc4bf4ca9883a1b82651c1f303e21fc2624c18b18a52a8e55f8aa2988b28e42fc497992f231b2131c26315c1302e1328ae092f302ac36c8adf0daa2bb41c2897894d7328c56e4a19831619840e649479a122b8216ec00705b924d65128a9315a51fae49a8a18815b0e846248202815702b415380ab15dd12a66538c44854f173c53540ab815a02ac6058ada815717f40568ca901561a2c56e8b7515ea251c39e894706fe17f402e88450fb61fac3f3875909522ba4208835f15ce0a9c488835d08ae2392654c0ab015a251c39e88450bfa1f6c3f5891108a62392605c5e7128f251c6054ca7883212aa38dc71b15c1293657a88850f2121a64348af48e0f17e43838a4d1469303e26e87990a310b7600480a4815b17f416e8c0f015a179c1c28c6d928e212a629c5f914722a140c38923000528462ca8a110a3131465ab8a12932f164c4cb8594972f2e5c5514c458dc212a2607c68b01571d2c2f380ab0bb62cde5768adb01c22b7a57ec90315ed29a61fb84a0942b))) (q (q (ReplayFast.packedGroup 6 0xa24571432186422b92146c28d15c914b62968aea97132bdc5c48af485c70b8c57142e585ca2b8a170c2e115c50a06571828115c90a0e572828315c50ba61748ae2850f0a1c571441995d21064571442595c610945744b1d95ea2c745714bb795ba2f3c56d443395ea2b8c2198ae896572cac5794b2d95e62b6c5718b2d15ed067e0cf8adc8343068456e44f389e62baa27cc4f915dd021e575808715b5022e575808b15b9022656e808915c5020e56e808315b5082e1058ade84230844570421384262b82102cadf040a2b821a9c35315cd16962d28aee84bb097457045af8b5e2bba2d9c5b315dd047e573811f15b50496573812515b5049e577812715b50486577812115b5167e2cf8aee82732bbc09c8ae682672b9c0998aee823b2b6c08e8ae0825f2b9c0978ae0826b2b9c09a8ae082472b6c0918ae0826f2bbc09b8ae082632b840988aee82532b84573812915b51b6657886d915bd219657a886515ed1a3e575868f15b91a4657a869115b91a2e56e868b15e113ee2bd850109f51c5e578871715dd13ae57784eb15d515562aa8aee8a9b2bbc2a68aec8b47168c57745a18b422bba2d3c5a715dd16a62d48aee8b5716ac5774aff95de2bfc57544ef95d613bc57744f789ee2bba096caef15ce04b456d481d95de2074579482595de2bcc4128ae682772bbc573813b15c104ae5778adb02562b82411cae710462bca0a7c14f15b50b7e16f8ae28297052c56d437195ce2b8c1b88ada870b2b9456d838515e50dee5728ae906f62b8a1b6cae506da2b9a1b9cae715e60dcc571438b95e62b8c1c58ada86f32b9c579837915b50e1e5748adb070e2b8a1bfcae515e60dfc57146cd95e21b3456f454b95da152c577471d8e3a2bba385caef0e162bc2106c20d15bd2df65be8ade8af315e45764b6595da2bc45b28aea971f2bc456d8b8f15dd2dde57a8b7715e11d163a28af097432bc45db8af48e8f1d1c57841e183c22b720efc1df15b91a56575869515e107560ea8adc8d072b743418aea8d0b2b743428af48cff2bc433f8adc8cf72bc433d8aea962f2bac58b8af08a5314a457545278a4e2baa292c52515d51a5e57a8af10d2e2b72346caf50d1a2baa344caf10d122bd228fc51f15d51a1e578868715d51a4e5758af10d262bd234ec72d0362140434e469f83621cb444d869e8d371cb4280889b0d351fbe57687ef15ed1fce57287f315d91f863f08aec96b72d6c575432986522b9247ec8fd15ed23e647c8af691ff23fc57b48f391e62bda3efcae50fbe2bda599cb3315c50c8e1918ae486570cac5724327864e2b923eccaf30fb22bb23f1caf30fc62bda423c84715e521164228af28fcf2bcc3f38ae48fb72bcc3ed8ae48d972bdc3658af096e72bcc64b8af68b37166c57745cd95d62b6c2e68aee8b932bc457785c915d5148e2918aea8b3b167457745c195da2bac2e08aee8bab2bb457885d515d5178e5788aeb0bc62b6a4c0caf113022bca2e5caf315d6172c57745c595e6171457645cf95e62bc42e78aee8bcf2bcc57885e715b517465788aef0ba22b6a41bcaf3196a2b6a2e9caf315b6174c57745ef8e5a05142b1857b106e17ba43ac89b10e921be473889b10dd1a8644d850103621a82148c319052120d65738b7315b50e6618c82b9028a20dc24a839889fb140427e44ff8af613fa197c32f106e15ec41a47d795e61f5c57b4b6d96da2b9a400c31911ce20dc2b188008fef239c41b85630fed1ffe47383190ac61ffa3fcc8e7063220dc3fc487791ce21da2dcc5b915dd2e4657b8b9115e10d761ae8ae6846f08dc56f4b6795d62d9c5764af98ac62be457747fb8632158c41b87fa91cb239c4724afb8af62bea3fec8e70ac60c6441b87fc973b2bd45d08af0843f2b9c5778b9d15e1086e10f821a88ff239c10f849508fd086610f82390431085e11c821f042d2e1e5738b8715ed2e1657a8af7170a2bc2118c23115bd08b61168ade845f08bc56f423384662b7a186c30d15cd0c5618c831486230cbc18c8310860f0c1c572430386062b9218fc31f15c90c261848ae486032b941808ae686170c2c573430f861e2b9a182c30515c90c4e197831906250c5e19783168fbb2bb457a87dd15ed0d661ac8ae686ab0d54573435786ae2b9a16ac2d515c50b5e16b8ae2869b0d3457342a595ce0a9457142b585720ad2169c2d315c50d3e1a78ae685630ac457342ad855a2b8a15bc32f056d0abe1578ae685570aac57142a985522b8a159c32f05720aca16dc2db15c50b6616c8ae29133226c44c41af847206ba0d6c1b10359120610f88e70632120221cc1b1092a0ae421c443d913606c424a843c887f226c15c81b1087d10ee44d82b9092a10ea232caf708ca2b9222ecae508ba2ba217fcae705fe2b92230caf708c22ba25cacb9515ed237646e8af6841f083c56f4215842a2b825bccaf516f22bc22dac5b515dd16f62de8aee8b7f16fc5774bb395e22b6c5738bb315dd133e2678aec89832bb42608aea960b2bb45778b0515d5132e2658aec8a3b147457544bf95da12fc57544cd899a2bb2268c5010ac61342263c4c715d5130e57684c315d513162628aea8993132457542eb85d62b8a0f6c1ed15b907a60f48adc83d707ac56e4b3d95c62cf457944ab89562ba2460c8c115e922f645e8af48a6314c45754b1f95ea2c7c57b452f8a5e) (ReplayFast.packedGroup 6 0x38c5a54d938cde19cc5354d918916363e39489129b1b05740e748ad90c222b26c5cb2b0fad36065838d809b13012c15b4d878dca1b4c3004d858b96212c40e87d69b0703dc5f844d189a22cb26c0c3bb07860b8a6bec3c107960b8a6bdc5ff0c7e2be26bbc6550cde14ca6bac3bb07860b826b8c3c305d5134626885df01d62dca6b7c48b093935ae3378c649acf28044ff84a0996b05c45c544d1906e32d42ef84d1077e0f2417544d182a60e8c5c683a5045a08dc35c80bf043a353c1d18b8d1a3e054c67c8123050e05ec01682b7046e1d4c37284d09ac7186411b4d5d840a099a65ac5e7176e0e9465a8d5d1ac310446324d5d874a219c58e88bd1aa722143eb4d51882230f26a7c2e5077a0ba269ec3bf07920b8a69cc5830acd34ae37a89129a3b0c045d84d1b86022c4a688c6cf05d5343e27785bc95ef136428c4a259526289257ac00b054a0b92577c12917e1275e56089d707412bae1408ae9960e0b8a573c6810d1a1802571c3cd0c4a060256fc0e301be1b9c119482b95de20ac5734add95be2b746c08af6918b2bd44628af695c32bd45748d7d15bd240e57a890315ed248657a8aeb15c6248457b426595d62b741328ae095e32b746b88af099ab2bbc6b78af699532bbc57b8d6b15e12bb65768d6715dd329e57a8d6315e1329657b8af519aa2ba25dacaf51ac22ba2597cadf15ba354c5714af395e2354457b45b795da16dc5774ae595d22b946548af481572bcc57280ab15e1205e5798ca515cd12b656e84ad15e9179657a85e515d11b3e5758bb515c515ee5748ae30d9e2bda0dacadf036a2b82280caef1a722baa16ecaef102e2bca0d8c57b0a022cba0a2c1b1028a140416e4bdd97ba2bca492caf1124a2b82636c1b11a3a2b82130c1b104c22b8259bcae3166e2b92633cd7b15c12d7e5738d1b15c925864b08ae485472b8c57382a315c91b8657486e115c92cfe6888ae289532b9457484a915c51fb65798ae50fda2bba153caf315ca2b8c57782a715e11fa65798c6d15c90d8e57087e915e10c66573831906c525e6573897915c128565748ca715c5026e575809b15b9257618c8d0f15c5078e56e81e315d121ce56e887315c51cb65728ae9142a2b7238ccaf115c21c6457746ef95da34f4577456395da2cfc57842b98e5a158c3778ae481530ae428081b10151178615c8501028a178211cc145047215ec4ae4b0395da2bc46958aea95b72b745708adb16062b7a196caf515ca0cb457148e791ce2d7c5784be595ca2b9c6a78ae297bf2f7c57947e595de1f945704b9f95b6319c571449595b62f9456e416995c205a456f416795b62b8c0b38ae0807b1cb424a803c96172e7c57a489b91362b745858ae0928f2b744a38ada92932bd45768aeb12922bba6a3c1b11a8d2d565778ae315b62d545734d4595ba2b9c5718adb1aea2b8269bcadb15c235745774d1f95c62b9c56d8d3715c1345e56d8ae71a8a2b8268acaed15de2b6c6bb8ae09a032bd411c8d1f15b933ee57a8d1715c1028657680a115ed33e656d8d1515c133a657a8aed19f62bca623cadd0472311a120caf304822bba65fcaf3197e2bb25f5cae115ba2fac5744cc995ca33245714bc195da2f045754c9195be32445744c1d91ce30745784ce791ce339c5784c8f991e2b8266ccadf15ee336457a4ccb95b633a45784b47968e2b9a660caf319f22b92658ccb115b932d65798ae319822b6a410caf310422bba5dfcaf5177e2bc264bcd0115bd32366468af4989f2b6c0d88c4f15c12eee15c81b1092a2eea5f6caf319962b9a5f0c72d0ac6239c5f64bcf95ba2f8456d4b7195e62dc4572482d905a2bba418caef10622b9a417c82f15cd206e40d8af2904f209c577482990522b9a40ac81515e5236646c8af691b7236c57b48d391a62bda112c22515bd08ae1158ade844f089c56f417b82f62b7a0bfc17f15bd05f60be8ade9117222c57a488d911a2bd2442c88515e9081e56f820715c1082656f820915c122ce4598af496df2bd45b78ae2916b22d457a486b90d62bd2431caf510c62bda47bc8f715ed23d647a8af684b30964570425b84b62b821adc35b15cd223e4478af49113222457a41a5834a2b8223ccadf08f22bda433caf510ce2bda436c86d15e911ae574846b15bd087611c821c82ef05dc56e416f95ba05bc56f417395ba05cc56f417195be05c456e417982f22b720bac17515b9068e0d18adc83332b740cc8ae083a3074456e419b95ba066c570441f95c6107c56e45b18b622bba2d6c5ad15dd16662cc8aee89e313c457544ed95d613b457744f589ea2bba443c88715e92e4e57b8af515e22e4c57348d591aa2bda419caef10662b9a5d5caf515ce2bc45d58af691af235c57b48b991722bd245bc8b715e9106e574841b15b910c656e8ae908622b8a210caf508422b8a211caf508462b72216caf5085a2b8a213cadd084e2ba2215cadd08562b8a217caf5085e2b7221bcaf515c610dc56e41d783ae2b72214caf508522ba220ecaf5083a2ba20e9c1d315b9076e0ed8adc886b2bd456e843515d111de57b847715c911a6572846915d111b657b846d15d12e3656f8b8d15ed11ce57b8adf08e62ba2114c22915bd128e2518ae888c72b7c2318ae488cf2bdc2338ade88bf2b7c22f8ae88d332bac57a869915b90a16572828515c50a2e1458ae28513)) (q (ReplayFast.packedGroup 6 0x14624ddcb471d8226ec77780a9109639dc62b4c5198a2146a778c6ff1a513bbe2698a15192126ee6e48b4700ba3b0474c88c3013e021c049800b02b202bc07b8121017e212c4018bdd0eb626ec2698c9108d612ac1f68eef0db21b3467386009ddf08bc777874a9377104c33986ff0e66298c52e8a01152625fc5168a19039a164c2ca81870a762cc43bc84130ce61bfc3998a6314be280453089bb15720b3c1688e9b04de352a777c61903013bb60e681cf0312061c0b0815f0fe13bae258851a9dd32ac44584ee782b6056408f84949dcb09ac0164ee38ac615e2770c5270af13b7e1ae890d1276030422b83149d7b15dc75e852a850f2c1c17182e912ba0a1c68c4ebd8dc615c475e4edd89562444486841b0c9222626bac1ed171635d432282a5035d33a62558ce903c53b6e3a3874b1db31c345784ecf820e1bfc767496f955225ba76bc78f09e624ec1ae80c1027d3b5622783149da739947338af09da319bc39c4ecf8cde321a766c43109553b2e099800a9d93022415282e89d8f17f434d4ec58a5e153c04d4ec3898614ba760ce9901c63722598c75109ce2cc45334ebf85320a545924a05950a2812699cd3309751ffe3ab87530ffd064643c81909d7b16d475dc63f0d3d3abe22f821c9d330e0c3968e9916e60e0c4618eaf108a179c41b84a90ce61ec4209873914b2297c5678a61159a2ae4457887911de231c4864e6b8e1e39aa75cc09319f2056275bceb31d6b12540ad4eb38242056251dca3b0bf13ac642988f09d5f0e0c3f44ead8e2e16f2755c18903993aa669688f09d4f05bc1164ea587061cb2751c7350e721bfc33785ca9d4310c41744e9f91a223a274ecbb1045a081418b4e9b8f4e2daa74ccc9301c23a5274bc7170b692dc65b8807913013a561c18e8e922f073450c81cf0312061c001891712362afc560895f154a220c455885310a205b259fc077167d2d363068b4c9c2b10945838b5e8ecf1d9c70a4e9385023702748c6e108d2223463988bd0c2e21da747c46f09a53a3637f8d3e9187230c745c3831d1312ac57284d29d0f0f1c5ec4989931229544e04e858ce201e4741c6ff020e321a740c877117539fe21984aa9cfb173c412c8251095273650089cc89ab15e4117802909a939ee14c82ce9cf31c6c3a44e7782b239d602381429b5736ac1a34e73958639c646888ee9cdf39b45ba86cd0e1e1d1a736c74b0e921b643668e6b8e2a1802734ce6516ea399e366870b0e8d39963a587490db21b3438886009c7f38fc72bc74b1ca31d2435986d90e26180271fcb750d9a2dda570c60d003a05b2356c6ad0d4a0942461c8c3197e38fc5708bb508be134c071838c93bb27741d04e098a5614d402684fe95c32b8471f8e5a95c338fc4618cbf1ca212ac704884718e622f4570876b0c2e1ffc3008e530f920f3472b890a9cc7394c45e4e619cb631ca72fce531cb622f272ec2091815396e4448e599922129a72bc6b30d7e08c272ac1710e85394e3b588769ca339442fd8e09110e22ec639876b085221da728c6431c9a211c7094e4d99d22ed42554e359c6a23c2674c45f09a5230e71f8e090eae1d4c3ff88c3110a206c6748e138c7e244a674ce4d10361d4c3008e130d7a33a2726c8850ea6184c30b8619117a2ed4709845f1c97116411848c39c121d4c71f8e331c96230c43b4e4b90da3934639888d1c960ea2727c5d71c5d39365da8e4b88be18743a9823308b2384a724c6010da2391e107823291870f044614e458c4a311a71fce0901be0e3471f87570ea61ffc721c5df1b9139060b0816310bd38fe0758cbe9c7b0ffc1674e3b824e13f2645cabf191538e61c68e2690e32afc4384e3782ca2f6271ac84d117938ce44288ba9c632b9c3008e2f897e14aa716c56f0a9638ae573852a989b1bfc37e8a1d8a9217e46268a1c9c532f5c4aa4e27886a12aa6d5c34905e636aa712c7430306388e0f580210e85388609885ba9c3f1a5c3a54e1d8e16180270dc6f5110a242a70cc8bd18e6219434e4e0f8a56383c2994e1797ba221446b890c9c2b1d7c1684e1397ba3846442890c9c1f009426b4e0d89ea1c942da4e0b89e214aa45cc8b916ea1b2c46e8afc9c131f5c3f18bdd110a243447988d71c0f2ed445e43118faa115c1884e0593f226d655a89b49c0701e41af4e01911222f26ffc2e907de07a26fec05d00f2107c1744df186460bfc6f84dfb8d7616e26fcc3cb0ee20a426fbc6cf05c937d63ea8457062d37ce362821c9be310941714def80422cda6eeca5f1bba20e26f6c4d70a6137ae4ae877105c534661ae8d19127537a6023800a9bcf01241fa4de5906633f26f1c6990a653786140842b05cd377e3c482b49bbb298454a4ddb885223126ecc40d193d375e27789490a662f4438f8ae69bab13bc2994dd3881a31926e8cbe70e69373e5ad884a9b9b1ce46e5ca6313ff28044ff894a9b932c545ee884a9b8f14bc299861509ad37163398dc09b87315c2de4dc1963a0baa6dfcc571b7b1ca42de4dbb882212826dcc7290b7536de32a87389b6b01f43d782d1108226d455a8a8e9b67153427cc4f90eb136c652c8daf959e271a6d6cb350eb136ae1788d4a9b53195433785349b4f1c3c5784da58c962e8a6d1c6bf0c01368632a874a9b3f06746054d9d8d2e2f626cdc19d04c936660d8879089a313446cbcb731b2b) (ReplayFast.packedGroup 6 0x29d621a8913094a22243704a73827224ec02c85bc94e32fc417f8be5084a11a42524a6f851221ac1e74a678d1a38ba532c6730f5a104c4218a97152a32bc0f38a61986607340a482490e6d29565838d1905d1294e3ab8ee094971e1c76b4a498ea63a42523c5c11bad27ce3a98e1692d327cc4b449a793e6269a4e1c9f3138525d64f989749477295451d4a4194aa294a51fca55148d288652a8a20941b29545064a0794aa281a4a6ca55129925ce52a8972943f2a1450f49a3950a268a4a2ca85128926fe54289be935b2a144d645539552154a4a0caa912810e8655483a0923f2aa448f4a3d95522a9a4f1cac113c524fe560893e80072b040014a0195822a6a4d0cac11341260e560898293c32afc4f049a9957e26a21f3ca0107cd0ee650083b8808b280402249959402265249eca61127928be5308a2e932729844c94939952624e23c1cab50f0528d655a8a348c7b2ad431e47c5959e1f123b4cacf0ed11ac656786b08c232b3c3084a3795b228da4eccad913b1246e56c891a8f8b29fc3e2478394ee1e0a51bca750f051da65388768946b29cc3b4475194de1d424f1ca670ea1278653287508d63292c35849d994921ac231eca410c79184651f86108bf328f42fc4941946e17e249fca350bf10f9e4f183e6877327841dc43a193b20e82022c941008924f649f8044927324f4022491b92720112001c91b0005248658e89209dc33c8c23942878ea60a1a76bced709d93a4674884709baf04dc6eb4d518ce635426f8c31f1be130762ff8c1c99cf17fc673432d878e0cb2151c36705452b6e1128ada961f195458745298a523b8275cceb902b538561b38e1495d70d9c5754e138c86384a626c6a5189937f603d8dfc929317044a44deb81c6054a6d0c66f1b4135f66be8dea95d30dc45744933820a24ca18cc3a70631350e3398d42999719cc6654bcf88222f3a17bc48d05ed274e2e189d2999f17246674f3986de3bba79bc36f09a53cd61be81669e670da43964f3186d23a22797c36909553cb61ba8e4c9e57172c3f644a986f612a23f2c13b0fc93ca62eb884a9e3f0da45af4b798cfa2de2660c36d198136061b98d809a3b0dac68e4d478ca2351a4acc959071a390a706c22f0af2082457d495996961f6465f8e9912b2211437580df1e46134a4acccbf103625626c7c41b1c19256674c80df12b1333637a8acd959e2b34666891092b3363c425837702120e243ec8cbf16960b04461895905821f6465f8b4b1e46129c78f81e31e4f3c04792c2071b3f1c9c6cf4f239922117c449890d12263c8635e88e49e3f129c16081e31e3b081c11949598ce6104c68481490dea34ac4ac889315262444648897b094e073421f8185074a39744724f1b89e23c5278cc09b16cd3c5e09a800a9e2b1a0c2954d8f8fb232fc5a582c11d3220746c74f13826e002a788c2371e0f05cc3004e0d83360fd26c7c0df1c1a363c39489110b6a152c472845908be08ca6c7c78b1b1d3c0637186d10c013b760b7822e9d9f066c1344e4f8af204c409b84c3001538362b886e30da238343004d95846e08cc590c16f040a002a536c1310015297e2a785b894731acc30045df8e2e1d22160c5df071a3a6407182c0942f0a5416742c1942e177c37582c1145b28b457886c91db528b63a5874913b71c4c2b149d39e02158c33f87110e91271e38989279122244a491c29506810b064618b4b0bbe0e3465f8773142e0ddc08286eb0712211c74c80db019e365402e807b00c2000c48d8923124e2b045428a551416276c51c8a6d1c9e1bfc767873714b2298c52e8a5f159e28045498a61138e274c5168ab916423a6c160875109ce203c2ca4b2188160b0c2008b2107410b0674d875105e6203c2ca83450c720b044574ecf8cb219946d48d770bf212fc27886a30c01393e03d805d09da393c29985b51d8b1a3c3418f049b2b177c1c68377020a36546444e4f8ade3b126cac5df071a0ddc0828e8d118619bc32a8cbf0bbe1bac42384ed0a56393c120c56f04823c1a50bc5df071a3a6450b8d949ccf235c57e4a178bbe0e3474c80e3142d333e7328e67162d285e50b85df071a230c1c4841300ee0ddc37588471d3232fc3ec810501be1b7477b8747199e25ec0e7815d045e08dc22886bf19222394449890c942f177c1c68e991b2a177c1c68e9901be230c2ef8389071a0ddc74c80e301b6033c65f87730ce6104c03b8105199e285a751c6190c01314e50c8c530399285e4bd8ab7122d26ee49d80c1062925fe13682d08fff062c37e82568bbf26ec4228e99118625fc7878a170bbe1ffc2698edd0956114c0f14a1792fe3c0c2698c9101be3a624bfc9bb1d323b3c2ef897f01d611cc269497f918626ec76785e70ce6174c41b85df1d323a8c0758a5f14c22ae452e8a93142e298c500897f1dde104c03e87b1039e303c28d801d01ae245a767c8c313763a640718ecf0bad3c3e26984ab08c2078a786c18504ad3b3e2ed85df0b8a01e47674f0b8c8214ba784c46d08c20ea2783c5b51e0b1c7430049bb9b923a644dd8f0301d632442694f03883612aa780c74b0e8e3bfe3858af09dfb195433787489df71a543a54ef98e961d1c760c70d162d26ee4dd8ec102b53bde32a86730e950a463b78290937726ec6c54ef589a612ac1dd8481074e10fa4ddce99137603ac6e44ef389be))))) (q (q (q (ReplayFast.packedGroup 6 0x140281fc54f0d9d115e22b8c92a06f120c24e500988661292725d037046d390e17f8b1c9b0719c46e94d6b81b22cea22bc45716952c561fb88bc88af390c8048d6b1b92208c22b86550ce215d465f888518e622ec21784ad1ca6189467e80df1c96243222bcd6b2012208c7218b1500f632fc3ec8885121a244c35e86f511ca321c22b8d82a07b30a47a6503b880623ea81cc4dd09be2d0c13882d1059a0f54150502d84e20b327dcc4091f7140267218b15201240b403d81090292320c4fd835f093a100c1fc848311f634fc37d86f70bf2198c644503799f63c0258acb4b1ad62c5402e8e4300f210dc1758cbf110a22f463983cb20613f5633185f89afb19545ec4b159afa40246b5902d104632fc58a8b07110a3f543c881b10c8e244a81ac873001605bc0f64d7d9c86037c6be86711c86404c8165033963a22f26bece43201240b40848149190627ec6b78d6b086e35f45a58cbf110a22f463983c72063185c7294d7d9ad635f46e48575197e0ab46ca4d7d886e35f41748f49191a21cc0ef902f9e0205a2816c5c51b9140ae37f85950a121cc26b5cd6b192540a61808872a04f006c079502587fa408e243849e9a6b0a0417040f39a6a03ca7ebc8af1fae14624d6c29f135a0652810c9ab0541407e0058873203b0a0c1754d6b9b9217143378e43201235ac37f8e830e6e033c06d806314c6266c4809016a0370ff480cc489093d405e250849d080e0ff480ac485195935ae8049015082235aa80acb4b1c8640246e485c50cde4054031806f019e266c39c8a5914c6300c480849d0942101c1fe81fd1959405633780df019e036c80a8737190e296453181031806240459d849d0942101c1fe81fd13b9405637a86fb0dee322407b810304ce09a44958209033a17e430186009fcb19bc809806300de1ce453189011fca3f7a809c109191140461198b8d0336302a807ca3b1fbd40360f68b8b0c8a06ba805c2a1097a281c4d750099c86402403c8958a013390c4ac807b1d99401e10381e2a00b214c8024a338dea1cda00ecc25136a357c3d884130a36073c16887670c1a00741368a32a00b102c458500385e618c2800c07b12b13ffe10d8cc49ffb067439282689ff7133c0054ff98332002a7fbc71f0e4a18026d8cdb10e713fd630c869a9fe70bcc1a24ff18ec63d6a7f7cb490a313fb65318ed09fd728146224fe9854a04d449d4fe7840e0ea27f2c0cf16753f8e65689a304f93f860808c889fbf127425083d30906101c4ee49ab800626aa7eece9b11622d0c5038f5a9fb705c41d44f4f9ade3d3c4fe4fd98a9e16ea7ebc63911053f565838d4f05ca25745f6826b07ee0bb4250831d16d227ea7e9c5fb09fd3f4661a84a09f9f3f3c2b1867d0e2a1d227e7c74b0e8e1c3c5ba49ad935a25c27e6c2eb050633e27e5c4550629290e52186789f932f0441a4fc784ee0b427e2c15b02b23f0e049883492eb25d45574fc18e162dd27dfc15f00e6073a7dec85111e13eee43084bd140e2a7a7dcc161039d3ede66f82e09f6b001400381429f67103461b4d0f98ae1ca46874faf99f204ac08e84c301262f042bc852f1f5e1582794cf29103632fa7d8c40f169632fc4a5877313f2309455981cf002e245a7d6c811068d3e562458fad1f293ebe27885fd0d3d3eb6179880f068d3eae26686009f5323bc478873310a2213c37c86fd188a18c43dc87c1068d06461678191115d3e9e4b48aae9f4b1c6c3a34fa389d23e865068aac9f3f12142448f9d91f62abc4414f9b891633b27c6c2951f193e660958db89f2f19cc04e8da89f2b252c4fa8bc513ee300c24582551ce707d40f989411ce537363378dcc9f2732fc40d89c70ac53e463dc88ee9f1f01f40e682cf07c23e3614c88829f17056c0ac811f173d3e264808d6e9f0f09bc1684f858bfe1a6a7c1c5630e263e0633f87489eff1c4c7bec70d0c013cde51089c09e5f3cbc79b84190dc13dee32a8671086a2f627bccedb0e8e1d2c38986150d413dde25f8b170c021c4c3a04f7580f219d47b64f7380a2013c1fa4f71911231ca6f3c04b1bcd3dbe58382e49edb1eac28d4f41808e3d027b5c80b100e2d0a7b4c139054a24ea7b3c8d50c013d762308bb5194a1a147ae4f659712209c48688f71179209e41688270eb107c612a825703e207cc0c487f09ec701740ad4f61824e04840054f5f9bba1cd2541c8130aa62a0a7aec46108da0ea44448435194a1a44782891294cb01dc5324f5b8c1612f27acc95b152a210a2d4c5c10b6a16f42a786cf0b513d5e443872312153d563d087950c613d4e403883e9ea32a547a7cc331da13d360a480cf01b603fc4cd4e478342067c3008c911c8e0ea27a5c20b07513abe11b8eaf045d3d266be8bd89e8f2dd47a14f458e16152c5e84f438e962afc3a44f41804a002a79fc6b317a13cf60ac815b024e048479dc09300153c8e3388d229dd305640ad8121173d3b860828ed790823a4669881489c2f1a4c3a04dd7909e1e7c3b48ee895b3002c3ac86450f12016a567cb750e912b0642788e884ef28ec6228b4304ee266a55fc7110ac52ad6554852c954f014417445a98b4a16a45538b050a5d2aa634786830c012a9e02884ef154e13042974aa78a9615343ac85330a5e1e4425f8a9b8c861802549c4bf0d1e14b2542c60f01e929fe29085b894ef2e7c00587af0125) (q (ReplayFast.packedGroup 6 0x42fa120c85107b105965a5845702ca0ddc1bc882306da0dcc65f824120ca221427c86550d322b9c03b8e830e42244a27cc8bb18e621341fb84a113ee243460188c711d5090665f845702ca0ddc411837906da0dcc2eb824109f213b42bc8ebd1c5905960b28b4a924f191c326890a82cb256422b8927070a0e2c80385d7197e1f64423816521ca3e54706840d094227f46198fa9110a2b8c70584bf0e6619548354e0b910a15e47d7891315ce382c3954ae395c615e425f84c319f205540438529001622ec0b483cd1ca52b8e8798faf0ac22b9c0038ae311753ebe35d90fa9f53103487f4f1b986634a2706c16521ca3e5470684c3220e3c6c442910c9e37122c04e815501ee1dcc7cd89f713ea27f46018bc517b630cc12a81ef046608bc0b8847d19fa1e2c8678fa89c1b02740aa85791e3614bc57d85511c1a13cc0a14f958dea1bfc876840d094227e46128f95110a244a7cacfaf0ce6055402e80870126073c875800a82cb442c87e8f95110a05948865111909a195445d510da21e1a6425f906b917641ac63950fd8dea1bfc88690ed813a441c87684c3155215e487e852ea21715dc8858f95110a443c0b2c40d09423f444fb86551806059445d510f813a1a6429a510b8dea442c886c40d094227dc60188ef118e242c63e8884a217027429a852f15521e2c35b890aa21320443184f0b9e1614d27cac94b13fa30cc4fa8bdb0e663e5c32c86730cca130c88381171f29441e67c90f9813a0552493cb4b200e25642eb8457192632fc423838f124e43e4882c6ff220543e665f88850bae115c87c87270e42180457384bf18e60b7c29a50f9997e221422b88471225249e06f8927220243e4881c9c91add43e687290f91122426a880c41121ff2f9c69450f994d643e43908601155212fc29a492781be439437a86ff18fa249c87cca6b21f215bc29a852f155243f63c590fb8d82242a87cc579097e18041048233045e1b1c229817108f943962bb8f011c26382a834c0770ce6322281fca2920d1401e8038c570bae32fc12084f909da15e4297854f0b89401e4ac8c570bae115c6498cbf048213e41c784ed0af240fc2974a5391ca24524acc457071a0e241c185d7197e211c4ac82c100ee439406f8a530466401c25350f796321ce2872c0df21c943d648886491219223e4478600a1e705a411782090ac143c604e8de29f57045414b83489c1b33e40b7822f1c1a08247d550ef8296436c67c50eda1a20552875c15d02d143a60f184a6a1cf05c42358236a1cb3c042bb8f1aa1c7018c08081489aef364c6bb50e184e20b42800c19d092a3cee10282628b8b021c79d44f98b8a115c65f88470ae215dc27c4ffb88ae40041c444f989da16d45f4852a89973fec30084cd099613e400550df8272002a7f7cfef14b943760b78cf8a1b705bc0f250d9833208bc3a1823708a212b286bc88b0f21435664b822c94bf04cc52f50d380ba345244bc2ab112e1e427fdc4f509ee3fec3ac50d1978233e2867c673013a35da866c1a704d1432e2768758a10b213c84250c985a20b3c863c2972085366e3418d9aa18b2aa478c50c390ca1802860c4db0cbe1462760c1f3091a0952581c8871225276e76089db160542fe4438c72a17b18c455550bb96ee158c389867d0e9142e625f8876a16f01bc59d50b59db61d1c3a587130d4142066b784a108224202859c8d115813b065818ec10e9542c6389870d162e38220c8c9b515660642857c26d08160b42856c10101f6266a855cae716cd32f6432886710c6429430083a90eb2244c1578cbca15322c445587991105429e3488600946731cc48986551465429644388890c0221b41d450a3809a1e42850c8e30d7a0ea44448912a13f1c8430041f184ae061c0f8509d88ae0e3c649509b8e4e244a50bc401142d426622c821aa12f3c2425344e196a213844385095840e08c2849c6910d0a3fdc300820904c542463938600a11f1c841048e5d009e099a846c1e5196206ba845c7211cb9422642886691161421e1f882b4a107420c4ee50858f4e09c43b4461190a21842841c2f11675420638d8f830e8d41fe34a8a6b0a651c46388907d8156180283dc17303ca096c1174719a0f61c6278ac4eb09823c5283dc54b15e137261b0874688af115c2ed8dc8a0f308dc117845108f90636495818d11f52dae3d28b6aa0ef137c4cd5075801621cc14582eaa0e70e8c23e507185ca0bac1f482b6a0df15e42da84cd1c3941b658b85270aa215e2835c3c11ca541a626c859093570174172429f93560a7a833c4bf0ade16d470ec7111c3941964a589fb13fa320c6198f290e6a1bec82dd05d20c93ca6067905b00c201b4495445788ae3ca2832c7350dee17e282dc149019e036c081892a9d7b416c83184110a5e017433984a113f230940e7815d20aa037c75e8579045e08dc2a584510439418e09d8dbca0c304ec6dc505f81ee04146dc505d8cca1ce2527c7091282293a120ccbf09da175c25f8240a0b714bc295809b1552153c82cc71d0b69415e5f8805106b9415600380090145414e2068d66884f11ac2138171079d414650784e6a09f0b44167904d84e2352a825c631168631140fc8b3a964b214c59250499916257c0b550478cca3112822c8511889410e137826d0fe141064cd8b3b130e26bc100839f05de0a7c1a047258e4a) (ReplayFast.packedGroup 6 0x263c6198acb044545260b8816f228f0ea40058441015e1fc2817c495023a08141338cc50e4e074481751458bba276c85ad0b516ed433639390cca2871bd412b514181f2266a7c4cf89152d44fe46a890ea27b210489dcd67152d44ce41a83791275449e48690f5113140e63f087f30eb13f061b784a4834f069c2398fc12072069c2398f091f82037c094911307d20fac49d835b198a1f447e5511386ea12aa81cc0df06e926be4d7903886a71ebc41e41a7834e0d4c8898f1704d1444e893871a86a7449c38d8007034e134c899912704d2302c1a98363172242620d3c4d32266449c253836f22260fac0d38005000e1c6c89c843f035a351c1d285ff043644ec1335139833a076c89acba30e89069e893871b224e129c1f5913309a60dbc88983751f82069c004897903c606b4322874501c61b6a0d3c3eb001604d40cc81a704ce10fc5d183a50782086c3628afca267449c253911309a60dbc36f9133046e44d41048205077e10fc1f683eb227205f4735860104d244ee1a9909aa273002c09a91378e3609a289ac6df04620efc21f83eb0e36302a899c1e32263081c118912d82de074c78b8cc4a24f3f04269836f06ea444c89384a703c61eb489688d722621bd47af8735101220145318a5d03ce317c79491210ea144c6488889b06a609a2896cfc109a60dbc1ba9113224e129c0f1813b225a1bd41348267225f116444d512d89a60dbc88987ad18c544ae421815d152a07b46198db6a253265454b51278f5a01dc20980df0ce6038c373823702ba073c689897aa24b200c69551218f46210a889d11309a60dd47e091212247037c103512195be0dd288fc36104cd44761b0874493ab0f8401f89d4a23710d4253511996da384288bc6490ca209a288ac68d10ca2f62848c7212121444e5da84a6a21b22ec3c888630eb1442e30091058d1a219445d4951923e254287fc4ef001543f64ad8a95107d43ce02f806b167543ae27f8530a1cb377c5f85081984a255a7e5c0c51f9541b64da826b059141ae0708d40a0832a3c42150078f5634427e0c36908e2134a7d8c07702913e4e5da84a49ef30fdc21887b1115d3dde35a855e9e77184c34d4f17825e3c5a701c1311e75368660188e897d732441158bea99e326dc55b4cbf80c22cea649ca1721910f9e14a83e6977f0af41a24b0589de023429945db8c261a7a0b2cc91094900760b285db003a3e4c5bb47d98d262d94386874088af1d1c7e0874a832319f43a48649177d00765828457003a0e2c0b285db1f263b6c03e90e51b421ec41c6840f06f21d1c7bc871b0e261c342bc8f9b197e1f6442389f90322158400484fa96972bc43a44b0582ca176c4ed459789d62c1200ec1650bb63e4c2cb8f7908ae00741b990e50b2e05942ed90071f2615e467884111c0500762cb81650bb63e4c7bc8c930b2e01ec5a581650bb6401c7c9857919e2252c33a801d13f133c63a3874b0d762bc25a5c0df1925165e5a58457200e43940b285db1f620dcc1bf90f31f2643ec77d84110916042484089f513f22f145ed8c251566165c7bb86a30e1a1d0465f86550ee643ac02f806b019e24ac8208aaf04aa093c38181890bf2220c42888aa8b2f115c0b285db1f620dfc80390e506e643cc7c990fb1df642044fc8ab3184a27d45148bc513ee300c208848b021215e48358cbf0a6e0174367877319e241b487580db0e8214ac33686f509b2095412b8597030e203c511904aa1e7115c7d880df06fd41ae0b28b650bb6115c2bc852f197e211c3c58fae9f6341ac22b900702ca176c1b68f9321e643ec77d8077019e43f47bb870d0e8219547d850fd88ae41ac1b6900702ca176c7c990f31df601dc87290fb019e15e43ec8fb10caa1d0429a870d20aa158287dce6d0e8e1a1c73550f388ae41ac06f836ca1db082458b50eb81b6033c48b4eff8e8e3bfc7a150e98f1e0b9a872cf9302ca176c38b8746a13b36444784f818e2a3e02835d09d200d25d64ba8196a0cb419413f4a6d826e29b2832c9731349401e0b285db1f260b047d24f9382ca3e4a7fdc15502de3d827f2c2cf05a20a641388b429f432774241849d13ee263c60188ef089a3d3e01e82229bcb13a47d088829b23183c1db8d3a95ef079c0a4416582ca2d2a519c8850eb122fe243829506911bae0cd8f08871f235c874416588ae32fc423838f071a059444286eb1a561cd2375ca5914c6300c48088f10942213458a416588ae0e3c1c5838d1b9a05921c7ccbf08ae211c3758c9302ca3fec45f838f06e62bdc4428d91093a27f46198a330ce21ce2519c43714652bde0b28ffb08ae0dcc4238f4f0e523b445668a58871f0e3c06f8af7110a13e47098f011f2a244c30087290c2a18642bc8237045e153c6f2821c9f2b1c744894af780f619bc3d8840f1296359c4fc8a1b15ee064275ec6fb0dee2b8a45fc16508ae22fc33880791b06404c1b948bf82ca115c75e837301be3f9421b85d71e02441421b85d71f2a1c84300869102e605a445f4ebd82ca01ec83280df1d7a401c746c1071d19401e7ca87270e4218043488173045e081c12d84ad0e853e5648889131112221c7d484ad1f2a0ea27d4c4531e393e560b8822f046e08241e386010d222f6275ecf010d0a221c63983f71a563742706c2071769382e067892a95c7198c51d49598806120c4ee45d78d0a))) (q (ReplayFast.packedGroup 6 0x3d8c406838109aa0afc0348075152e2a2c54a8937145230cc1a4834505e20bbc8158b3b13e20f44248514f80f602ec1fb914709560e041ba8f6300fa0b1c15f806900ea01748a7815501ee45a44068841151a2a5c601893706920d141e98c6122ca129a8b4cd1502423d84093816f03da2e2c8068645074e0fcc7808b7d1d5d453e03d80bb07ee12ac1c0837522d23d8a8a3c07b01760fdc889914f07ee01ec05d91471ec6135416382c300d201d48b685c722d3129c05d82c300d201d464883d117862a346d78c0322d145b68a385e910862a346d7831d05e21d928a7c3f700f602ec03e916d228e3d8c26a82c7058601a403a916f0b8e45c48a783f722e6066c84b5173901a1bfc7af517190862a345458a951b5e300c5148c33063a23bc06987c108962cec56389c105fa203446886f70d561cbc284858ca2df0fdc03d80bb01d6451a8b6c3f700ba01f416384d51ec607ac8b5c65517e545a618e80eb18c245962399149876223c27b1c07b01760fdc8a444d580fa01ec05d82c7058601741fb84d503d61a5c200840b22ca179c1c68f62a2cb01f403d916522cf0e04396516580f601a403a8843151a36bc889916398c20c7226ac07d01760b1c16183f709aa1a5c200840b00f6451c889914900ea01a4630915f1085458641e915f97de2a328a7c3751e1d45261c684aaa28f0e0425544d580fa01ec05d805d07ee07b426a816f02ee12ac1c08a39225303ac2ee4a398e9628e43a449c58dc2129226ac07d00f601741fb81ed00d201d426a819d033233e400589c502f239ac3008b8f8426099a4e2c1990016066c1fb83a90422099c73586251b3a1004205914689ab01f403d80bb00ba0fdc0f68b8f09aa102c4e2874b0e92187c51cc64b147127162ee84a709560e0407589c519212e3e03e807b017601741fb81ed058e0afc1e883d322520ea4253845f030612ac30f8375071a2e3c08b880d1a1720f4685834889ab01f405d805d07ee07b426a9129878a129a26ac07d00f602ec02e83f703da01a403a84d502e6453c3008e1f8d9a44aa26ac3f703da060c30f8edb09561774075838081770b1c03d806900ea01f402e83f707f2103c20180bb0d2e07ac0f6815d09aa45240bb861f02f2273c8a38e1f22522f0a8a3c19b0332451a8aec00b042e06628a4c07d00ba1a5c0f6807b03d645448a483cd1b3945560ce8600a2a31a5c00e85e7139e36943a486b30de1452603e805d0d2e07b40ae807b03d601a403a91512292457470f514983360ea422091489c3f328c1114da58d2e387c6d28748a2a317747c18b7689ab01f403d83f701760174207869703d607b40b8816f00ea01a41fc840322a2456430084d5033f0834107819e939f179c3a544d58d2e135436689cf0465135636685dd0e821aec2bc876d09a9273e34b89cf138a325a895c70d0e89273e06b8b3b13ba11041d489c587e631ca05dc3f700ba01f403a806907f2100c05d840f22a2456430086a322aa27141638bf283ef1c8413340bb80ea01a41fc8403225627140fb82bf00f601748af80ba82330dac68b40bb817602cc59d800313ba253c22289cf093a0dac4fa8bdb06860d044068118a2bf07bc0698b3b13ba11144e7849d072227f40948c3318f6099a895c9c5058e01f402e83f722ba44ac111515d9a2626424e7cd1702a6120c07b812b093a20344e74db184b2054a4e2c05d00fa01d4034807b05860afc1fc840f080607dc4e2801d1b62420c1c28d17090645264ee80d516753af639a8ebd0e71420e075801c9b63017403e807500d201ec16182bf07f2103c20181f7138a00740758db0987f30fc39a4db180ba0e1468b8385128e174c6d88b729f432e2c0f586190d0a18026d8c49d13fa30cc39c87350cae198c37b8a3b1f4127161fb915122b21804351820922aa420c6d886b70d6645244e2838502a633e40b78b8b22b708b40cd8c96a2930824241908b211e099c39c89dd033603dc4888a63167645244018937045a0d141788c969b630824841915b18c236c418e515b870a08bc86e8152938b318418e89c513962f6c619834306821cbc2c585d31a6d420e1bc8d16a0230824390901098c30bbc8414b27890a12720fbc3f700ba01f403a806907f2103c201807b058e2c9c8a891590c021a8c0fb8c6122b5455632b9154a2b745348aa8738a2b305cc34881eca2ab195433181eb03da17e40b8816f125623ec0578441033f002c0cf83a88177112405d87f0a26711ec1194bef9b5e0c720fbcb2700ba0fdc5f791550df21bf4122913313ba07dc24e899b13fa311461986630e71455639a8a631202127424289dd226702cc59d4bef97de2e2c0f5816f0caa1ce45318901133a44cc8aa915706f220d40a951578916045c12a51558ba63d840ab8d6f06f144ce37f8f610dfe174c0aa4befa2a206148aa81ed0caa1a4439c860114c626745f7900d000a015c02a804f22ae094c2458bdf2265455e37a86ff0ba6370a5f7c3a711122df65f7822f16fa37cc35f890ea2ab07547b8817122920ea4027844113ba2cec00e815301ae0e128a9cb6915a5454634281eb03da453e0d081a322912c9e01e8b271946454424289dd0446263c52c914ea2a3328c60f514f8e721cd431586f914752c9e6518663164d453637e86570e6d307e111898f183d452e37f8c569597121424e89f713fa) (q (ReplayFast.packedGroup 6 0x47248e7c82d207147367ac8148a393038406f8a65019a03648e886710cde1bd400e91cf239247348e951d181c2037c53280d9019a475c8e851d99ed620fa8ebc07b239d138e00e87ab188a28ec502899b155a12f4271876307b147468e880e10dfe1bd464480f70ad716fc2b585bca3a70da453a51d189b2038406f8a650dea00748e887af00f647248e6836923a619bc3388a74a3ab296c39c51cd81b203348e651d39fde1ce28e8c0e101be299406c80cd239f12a48e6c6fd0df2473439c8663188a28ec8a0899b00c6052464d8955190612242428245131e27ec4ee8223075e12828e6ca5914c6263c0f38901093a12842448485049a09140a4822300c60ebc3f851cb9a9200728e4c07b0f5e38ae7ac84d494cb1bfc37a85c1238e152c2a7854d218a1bfc37a91c70a9e152c2e0801d239216a42de8a6512923d0471551c98dfe47128e3c5c10b6a47162769038956b17043f087f30eb213b42da854b0ade2ad22cbc5c103aa471430084eb0342165c29651c58bfe152c0d780570b69470e1b484d2a3831c6c3a24ddd9bba1cda8dfc6350efa1fd28dec6ff106545561338269041245528ddc6590e5d43fe2dd85bd0ab243fa8cbcff70b7616f42aa84eb0c01383e0e8822c9a1f14cc30a852e93ff172c38887ec908f1ddc1674711908e1c4434c85cb003a45ec3f384ed110a14ac707862111751c461c2801d108e038462b83850e2227fc26485cb0e52456c00581371a1d456e0988d5ca0fb07448ad47118d2a13242e58de90e2241f427784eb001618040b980ab0db242340b4507da3760072388c5cb003a1d5483e85330e222be283ec5cb09d641f48cb4de98e161b343a04847908e37a28cbcb1715fe14d26f4d1970992172c00e917b0fce13b46f48b17237714cc0558e0e9bd317f43858dfb09ae16d40618de90a5d465e62b9196a33b22148bd5197870a172c00e919d22f619543ab875309da14cc2958e0f20aa3d048cb4ccd850641c2264c4c909da33348bd51b98b5a16c41334ccd8b96333476291b4a36f104424f51b5812634da8d9cc3b19d946c633988c2a35f096411651938336396282cc38b02cd333662b9059099213b42e5801d10961f5c07182c106f2122c6b79193199a27da49ec18700ca0a5c088893ca35b28ec56351a9a3521d043668600a3572e8c3a051a98db21d028d2c6cd234308241175059899213b400e917b01d6333a762c0e30039207636089108993172c012881d1d8a2c5c3858c570b6a155426487589d8b172c76282dd09931324297809323420072762d0590b96001c00e8ec50b7237ec3e5855ea22300a4010852ea0b320742e5809320b214bc88885b49d8b172c40e8ec50b6a00743e587592343038c3f3511189921f2c3ac50598b96009431f809320b214ba762c5cb004a3b1407b86f50b96009400391a10a5e1b3c8888ff71a121a328d0c63f20b3131c782481d8b960094003801d0eae20748d0852f098e00a46bd8601234a416400e87571eee1b0c11791a781c200726fdcdfb0b7946962e591a102b6172c8d0852f004a131c00e8757103a35ec3008029000e0e1438e85b51eee1b0c075822ea3470dcc7b751a1903a1d5c2e580250caa001c00e80970d9e024c010919d162e1c2c2da8f770d860384117519f88f608da8cec01d1ba6466e0718e98a333103425051978b7217f42af5111803a0b040718cc109164442012c533004a14aa8cac4ed0b79452e55989f8a2230074071919322960b045b987e70fb627fc3ac8e1b110a231c24e89f713fa300c61988e922221ce2124c1cd049205228c9cc3f058146462e58cc095c72b8c4ee518f82920344030899aa31b05bc0038005092a403411b822d074e1ae410e518b89da1f5a500ca01154946266078fd6a30f01a477951858602157a8c1c2af17e20bfc1d45181a19e3fee04e84ef09d63fec846517f9ec205528bec4ed22f71f6c3f38758a2f307cc8bbca3b158e23426e5c9dd01d22cea15fc385057d27fe160840f003a372c37c86fd13fe093424f89fd1866037439c9141208d27fe00e82c113fe298c39c86650bf2252c4fd8c8302920344030917581ba24aa4ffc9ff0581372e1608dcb0e6945c60688b3aa2df214c458516d99be0ba28b4c07709a93aae1ff8eaa87130e24777516592e206528a0c0ff2281290e49f8a42a2c312d428d514f8792060a8a3c78f00b213fa183c30708b513a627484b30a2d450e37f8734a05707d451d4f6382c628ea7aec30317e135fe3398d7f1a511356082814888172f8479d42c38d2e31ca15fc5d31d6d02ee815807b01760fdc8a384ab07020dd47b1807d058e0b0c034807500ba102c15f8803094e3d744218a8d152e36bc601899d063a23bc8a48337066a31844638d3707ae450c48842bf9ec60b1c41e902b229e01ec05d83f7228e12ac1c0837509aa0afc034807500ba458417882ef16762a5c49b916513ba0f4c8af8348a2cb2a546198a97126e2a344c783af02aa03dc09583490e6a09141115161952e24dc1a2915f81ee0552205d14f00f602ec1fb84ab07020dd47b182c7058601a403a8401081631848af916522c11bae25386eb04d1457e8af9120a2cb3dac0698b3aa05701ec8a3805d02aa03dc03a806905860b1c26a8f6300f602ec1fb84ab0702453c8b884a71e120dd4406883d017601ec1fb84ab06ea) (ReplayFast.packedGroup 6 0xd9c58382e3050620bc52a47d981c200743d785771932158406f84370fb2329c64d848b06ce2c1c90a82e2994f03dc083810510620d9c5838b1320520ba23ecc0e101be40e22bbcc9901c200742b080d901be033402e81470aee1ebc3d0807900c62cec21b87d891bb237430047d9803a40e41938293160e122c7b58d6906910c9e174832705cd15de53a8c99194e017407085d50a6a15dc3ec4c9981c200742b08a7501b2037c066921b0baa326434a922b13f6480462f805d20723a5c41f8843101a1eb41b38a4b0a65489e43889430101480607080cd01be036453a8561193248ac4fd8c832436489c54b8bc91d2f1a542ea801d0fc240e42768e17245a002c2a7920114d61eb441d88031d2d48b634a85d500123c62915d21b09421754207849d09160d9c81c8a4b20fd489e34a85d503ce24045e484a1081e29ac8e2853299331584208913b193148960c381c4993315840708a75019a037c06c921b003a326402e805f12564894913880510121d44914c79f1085489e41f801ca44b00748e28b0d0baa419c2974c998ac2038406680df01b229d464c52238f3e20ea904c485091232b264cd21b003a48843d687930f3e326441f801d1006201490452219086007264ccb430c622cec80b80ff1931487e54b8842a43700743d5921b00c6266c64e9016a43700743d5921b13f6487680b91412399486e00e87ab1a2548561418281050a486490a800a83d306bc0f4521996da2f941b3905706060bfc3ac83a91126107c7b95217891630ba90ac28506ce2db418091ef06b941de83b8516a427264c56a88ec9fd7061c12b4f5b90a23fac7ad520f8e06136c508456181c2037c6a085610951482e076824ea4131c5c8e285a89827304c56951fb80be266a588c7ab1af129ce87e81488ac3038400e8a7501b2037c06685610f5a2c44905920f14e601dc42091692242202c4ab89b523e129ce00e87ad2416104c03b836914e6255c61289b515660b3c14991fb1082448440188090ea20d7449d892b060200bc09f51fb80ee104c167829306d21c5c8fd4a7386d22f242e187171066244c539920907e21e3415a52098e2e0da42e1883314e6087c1ae893b1e3e0c0418180f711ca002c3769208a423130c2bc520f882601dc54b8a8f03ce32bc60b8ab317920b3c38b8293241e0da48fdc833043e0d744898f1f060621e447288a90d46213c42991faa41f104c03b8a97182e0b3c5468c031446352a905d20b00392c4653a80e1003a15843d680df1622104c905c9d31e66041c6bc8a9703ce1bb44edc5d513b52c46070801d0ac21eb45888d1315a5482626186c90a9615e2588cb11119223ba588c56101c200747de874f0f5a48241cd885311d61ee441d8a8f15664014454862f16214826070801d0e9a29d42b087ad01b2037c90486290ac6482c41d8a9703ce32bc60b91fb1db6274c2ea920d80f62f22905c01d0f5a200c402871713a601dc3308913143221e44be8ab9115d48262b080e1003a3ef43a687ad01b2037c0668a3b188a26944cd827f00c20b444da8a8f1f2220ea8fdc077082647ec16889a304fd47ee2098cf323f548062ea8532a3f728646224e178986025c2964b658a2e146430284bc95cb0a34005456194ea036406f80cd01c2385c38b870d0e2618042b18ae516ca17542b08eda96cb2dd4083801d0dda1ebc4ad8a951af20da48fe4ae5803a0fdc5728435176a01dc5e4895712b626d454a85610f5e0b441358d79240d15862ea84bf0af21f842b0905516c9385e8fd85d50d26480470b84290ac61b548ffc8871ca622ea8fdd1fb003a1bb43d7807b12ae256c4da8a9523fe0fdc5728bb5059e0b44220826b240e0a5c14a8b3b133632b441e82751ed5481e1b4920585fe2ec28ffd1ff003a47ec376895b152a1ebc6bc92038b8642ea8f8c9e11a96267c8f852018baa1a4c3a090bf0ac547fe1b484a50dc2222470a8912a3fb12947b886e0a3f7041479851f98fe620aa770c0631dc147de1b48431094947d6545883ea3cb0d041a487bd05f5472600e880d13a529d606f80e11a82038400e8a7523921cd452e8c5f14b2300c421875d11e129d6070801d23921cd452e8c5f14c626740f38a59180603640668a75020a3b040a4883f1ed6201c4058b3b0c6200cc562825103ea39c28efc4c1104d29d653a91de9c2b1fcc5b64a7594ea037c07091c9100647941b390391c2a2c1c1ae8325094947be5839038a3d309541ee8250a3cb1cd4531890114b2300c24e84a1091212148f1873514b2300c7c886310ee640e2862c54b0a9e153486251e3a29232b28f0caeb207129d68e480e1003a036406f80cd23c241ac637873514b2298c52e8c0303ce305c62f91e3224247bc8f28871133e00748908a7500f601dc8f491f38f5a210a8f4c699086a47b253ac369029203dc49d829323e21eb48f48a74a3e30b3c16683ad04fd47be7b58cbf09a947b61b484a50dc2222448688c1118e21344764a75886a2f240a484d501ee0da453a8bf1094a1c7422783030dc223948f5c8891219478e39a8a63120212742508489090a100c4ee8cad167645048f151e9a2d23cc28f3c4030941479607f91e380c234fa8f0c80323bf038400e91c918dd477623283a8a3b7235488551d7820e041441951d390c622ea835c0df20d547464ad8a951af1472607080df0dfe)))) (q (q (ReplayFast.packedGroup 6 0x10d4253846d1e1211cc44483f505660014041818317153dee46a84a71e1222241fa890d121e1e24197871c9b6f429c34c87af0caa10d446a84a71e120fcc486890f1006311e37a8ddc947310d402b924c8c93194463942c380ae389c21a86970c9205440f582c307e6425a161c4350585192634b84351b4a1d2c3a486df0dae2e8c3248e2510ce230202bc43514721a646398a39255610d434c809d03d63dec32883f3035e001402b8c472496060a623c4351cb528e6713838d070e1ebc51c8843152a30cc6db8c469a03171c8bf4c479ef6311c2fe84351c89311e21a90bf18e6222472d8c472562389251ccf7b1c4e10d434b8a391a0231cc328864903d605443a44d018d2e389c21a92310e9605440f5915918e6391c1f981ae94731a5c7bd8e27086a4ab46808c731c4a0fcc7128a392563060c00281ae9a0310d47bd8697255a389c1c08d0122521d2a956c5fb18e619447124a3983da1d0c62381510bf628e2955c4350d3202740f64f7b9c4e0e341c392ab02a202747bd92aca55f429c72252ad886a1a5c3a587490e261acc7be8600a55710d4956869725554ab6713838d070e10d47bd8699255707b41e68bd8a553171c0aa4f7b8f5e210c5468a95180630cc4788739109a3dea953c3ef05d13c364ce8f0ca54b1ebc6ee52a382e645527cec29505323e72950c727221515de46285769fc70b141d68fe2987f1bfc61f49f390460dcc3eb89f3163a0a1a94fc7a30f2e212294ec53b101e164a702c26d09423814164529b98122f0a94ac487092e0f541a4502387f2408a863d0c706894a4e4fb8a5909421ce4948c3f71af9486e1fd8caca24b4a3424f446188c24a424ddc9bb06b92c562ee90ba8fbb19c45fe4461a4361954230801d0fba4a4c46a88d716291f7632a801d0fba235c94a8cfc8fbb1954230801d0fba235458acb7515ce2c5481984a113f627f462f8c331082449439b50338f5e40ca3eec655003a1f7494ac90f10061bd45e58e078e1a2dd2230d21b252a11847035299901a136c37d8594a52f12344ee4c7184da31c294ad295252131d614a83ff18ea3aaa94ad21b1c0e235c949cafd2526243a638c4091f7231c41684333867a0ccc19d831d03e2207c4e552938c7e0282948c8bb2437221490d528f89424a363d78c9ca51717fc2fe869c986b1bfc61a8d6ea51320345e5cbcb0e6d06ee0dd8256a05705840db89dd20560942943c71b12254a16940927115e218040f681eb02ee066c8ae928384220ea2940d2710412478293fc7ab193d49f64fd8c5f248149ee35b8362a4f3075460552778d6e244293ac00b0422099a789c78709f9380e5c58e0304c605bc78951e195e2478430052738b3e09a2938c19d0cfe07aa937d231046130ae4208c2b093d0b665f882d906c949b61b382ea82eb07b40f581751ff13f9e134826703363f9a935c0db133549a60b98ff722a9499e4ce81e701fe05240198256a4cb16a42dd926189de4982592c8af11561e7c59252638f8e1fda92ed25d121949862e081330b4a497e908800aa4bb0d7449d80c10faa0c52929cb990fbe494a92dc2fd24b3270c3a852578fa2116a60dc8d51222243435986bf110a222457e83a910c6306c22d52559ae62432929caeb0eb149463e38be4950b2a1447850a597b2429463950a78d0a429a722cbd90bae31cc30088891c89493e02b804f0b7d49366398889212d340634b861f1a01492e3118530a4931d543a9832ea48f17243a45245a47a490e51d9241907e210c3cf8f6aa47f196437e8736a47b1be439a51f79d42337c37091f69d430dbc7504d7587460f146ba4ecd86de3b3291dca6b05d548e635588e8a46f387c0f6817102e605bc46c8e58a46b17242758532a46711bc1b484a4a33f038c8cf52318d9a1b643004ced8f5a32746764275881209d416844e9967624ac5a18a0f0f5213a2917c5cf1da548b620284968f67278c53c87b2a457191c299507f8d2a29ac83f921589de13ac90a4cd1a2d2103466849ff93fe0a9a0d0c1eb03da05cc0b786010342002a90dcb350fde1d6290acde924033c1c84651e182e607b28cfc46f0465428e3d18b42a0530dec252502193c629e43da4f7d874605e46234e4381c6467a64cc00f09a9237687e84d49117222c63948dba1422eaa10ec455018a087246cc1810c022bc40d181ea911f21e448a46c38d860872445c88b0eb2236c46c888f0751222e44588dd163d2426484865296c3137c26e902094eb235446b8b75163a15de7b883a88ac32e747be890e83633264070856114ea037c2bb8e432406041c00e92170fc206c4376902912b620145b041b19c2a0d9c8519039110a2c1c4e3879103620b92851c367050a329c3ac5067885a4782814c1070dda320c4ad89fb152a21044048e97893a44842508485091218c42018cac9c8729d407089da9ad31e1481c47d993f6317c41d45779932038400e856114ea037c2bb87d90d2635a47218bc912b62a546a09039107e221440184f89c871a4c2ea87f3207220ac27690670a5535a62b0848b020a15dc64d47d981c2037c3ec90389063101425047d98fb2038400e87af1932037c6b480f7020e04144188367160e2c4c17f8b1d15d60ba417183a90506223485180a49ad3038400e87af0aee32642b080df1ad2122c4178367194f2c1c6538e4306b935a664d8560994f) (q (ReplayFast.packedGroup 6 0x158c359867117a21ce47b08a5d0122317c1a94999861e152c2ff815f0b8e023c0418f611e263cfc120498d8ac63b6a3f5c86308c116c61b882e48a53210428984cb8fd62a52187c54b0bfe200c0af85c7003a09042b192a9025604b41878671043308642b1430f907e2a5c54a890118663b446b78056848315e43e3876d0eb108665f1801c82bf0c3c2e3815f043216c40aa423f984a06140e44219861e13b4275821902be09042e3805d013e149429085790ac63c043e390390eb21d6c3b580e50996199c0b18529047e0fdc2098bd8847f200c0e78977184a263c52d82230e6608fc8de493d881a466449ccc27039d132e26585288b5b08d48cc4529861e13bc2e382190a4213b40af87c70eb21dac04f801d09d615e42b182410a4a01742d685b1100614a413487ad08263e5c0c2883b039a207e6578a968b471eb42098c19107514a645d8d4704d1132e120830f09da171c10c8521207213ac2bc8f010142158c04f801d01ca057c3e387590ed61714057852509b2132c41987590eb624e2265c803237a1bf437c8c451476266c5638297022224f44e88ad506920d14477848d08031f04468430f8432171c2008f61061e343c71786130a5110060498ec2861f08642e38bd1061e3c1219bc7971cf50c3e10c85c70e462f4213ac7a304e908660af85c70a9615342d5854f0b4617142978b671a1e130c2608ad90c01057e12085c7066e26340af854d0a9e086418785c50b7a2d9c6878eba82bf057c4c685c70b7213ac2bc84c3098212fc2b68600861f13bc27684eb0b8e152c2a6854f0c021d6426585c500161dbc29a8619005908662a785c51291057e4c683370482171c51b86b30802207c29585a11f32171c4c68a370d6610041208337103e14d404f801d0a5613b42d0903909d6180430180a11e02171405780870126017437a81ab02be0864185830f0eb21d6c4cc8f970f5a104c3998fd114c60dd460b8d1905260b3a4ccc2ed01ca266455883a9214a0eac1fb84291fa2128432d89f713ea300c5e288f111de217c54c887116a2061c0fa88cd04a612246454ab187a222241fa83f7176a3f44250865b13ee36bc601831d11e223bc136885f15322d444668c8a93330d340ac4219819608641d382b506c9207e359863f0bb62b9a0afc01d066e09042e3898d146e1acc20086f509b213ac27685a10142180430186130c3a14d42e280af12721d343ad87a304e21d643e680cb03de08640af8441103d24e629a85c5015e01740728ab1156a196c49c8ad715aa26544ce8901127a35bc59d892b0bf22f640fa8bb5044611040b081b713ba123c129493981ca23c44778c791dc6217c54c887116a2061c08881f5127226641284ee3881209b40b082c91366263c6d78223063a0bcc4474c79852e352c49588c90bf12ad63998a5914c6300c657890111e23aac7dc8d6f10be2a645ec8c8b08822ed2558cf970f5a104c399833514ba2cec62f8f6b107528de4c685c70b7a16ec275854b0a9a153c30085c50c262d9a4c6c5c71ec2024c2618bc10a5e3c2c2d785a5131a15e24dcc76f0eb1263630992770c010cde2e38337137226347b084c31e163b8a4c6c5c7066e26e42dc84eb0ac626324dcc54b0ade2c5c29a498d8b7615e425f8e1c866f171c04985c51ec2153c2dc84eb0a423b8a19ac18718f10cce85e888282bf039418e815f044626344c88bc518be20ec19b833482bf05840af8a95137220ec19982cb037a0b320afc161186624f43999163091e057a40fc9cb1b5e264c6198a8d04461ccc41d865b02be0cfc4c9881f1866088c8f4902b0e65223e0fa9178866b0cd412a424382c2072211fc243048a08fc4478daa92fb23ec550488f839225f44e841bf91f62b220afc1c1036e06fc0af8253209e26dc4cc456d9bf616ec27784ed0d7e002c3ac87cd019509062e3824121f1100625f856d0c0213ac2dc4241813a171c7b084c30a5e3d8404e85c704822aa45e0424189d63d8426185c70b4a15e42b1801d014204ac780812d0b5e02742d88ab509b2003409080f70d461adc75a809d04820e1c8878d6f13ee300c47784010f72202c96544019ade27dc4fd8c5f13ea2f6c245883b068e1e4c17992ca84830e4402b87ad1b52090440382f310764b245468a97091a123c6d7893701a6431c18e42418f5a0904405829910762a2c4478a3684834b2c52c8ab10e66401437e824114463a6c427827115ae10041ec89cd154a0c7417789d684832d0c3188a3b15560902965c98f180623c47de88ef1446214c5a1863101e22b140b588d1089a088a964c7ad10762a3454b8c03126e4b1e5118daaa58b43142dc4ced8dfe4b141be8ced249a1a642e681551ec2049c0b78cb1211a325c5f08236a58b1bfc0ad81530b9a3d84093816f249a0a0c961841f0856325c1d4822d08aa2ec2961cb8b201a0fbc1704fd59faa1ce2960c36b025a054a95fc6ff011e2edc04e84951ec22f0c54b8901093a122c1b58301237a2fc295ec6f50dfe209c48552bb895a230295ccb6d12194ade3428f00a56b23dc48652b38f2a2d0a958c371255b2edc0a952ab8fbe1d62926c7af185d492e1be8156a2ff0df40ad488185320a544405097909a22ea7bdc7b70eb136de1fc88fa947317e4331872e85871ebc7af40579c4e0dd41c68387086a015c1618a39214e1a446db8f7b0eae) (ReplayFast.packedGroup 6 0x4072801c437176e0df40a9901d10693e0e0cd89c499532e64955445788ae32a43658b749b7b2bf43e487fa82ff05fc6de8f832006474c34091db121d400e0bf8f830eaa01346de8f050b9a221c4449003120a235446b8af915ce18041d490a515fe40ae1df88f90c4d400e0268dbd1e0a22244438fef81d6246a7c1cdbd19a9246e6c3891a9e0b218c66ac82712263354519417f82fe3bf6075804c82ff36f40bf8863104e244c774c86510c6219c4438885111218046c387590f9623cc1d4820f0d8d399e413891282ff36f40bf8eb5121e235c7334c5198a2159a75ac887111218046c38b8d11aa2bf20bfc6e515963ad44428889171a0ea457e817f11a61d643b6876f0c4e22dc1e74eb58dca2b2c733d03322d622ea6dec04d0dea1c8c38e860110ca03ac6c38907117619545738bfd20662b2e2338e66920f241c444891b971a2bf22e3c0650222061c14b891a87cf123c1ff818907cd15c63b384ba89ef1c8c782415f8dea16f2077d28d2331024653183f71acd01360af801d0ae203bc3d780910b8e013427b812b21a62b2c338801d1b7a1bd47744dbd9dfa13646de4acb811e34da27bcfef0ae213dc077804d001a057c201840d07f23ad47c19003247a45343318a3b13ba07cc5654eb5809a13dc077840d011e0fdc00e80070b8e3ad48c6815506520e4409650038ae23e0c39c4fef89ee057c00e928f01dd36ce43384609a031c8c58144f78ae2057c090801d1a4e03ba090c66f0ce2015a026c57102be0484337801d01de1ebc6808bff009904860908d010e520132090c571003a04847b0815f01de1ebc04885c700ae19c403e873914ba2d2428c84d917fe16f2090cf610122171c0908fef1b6616ec2de804d0eb6152c27b86010c063e0c3f7801d0ae203bc0af87af0b8e3b4439c86571a6e48f451d8a9f10862a3454b8c03120223c4250840310bd3fbe09080090ae23d840af85c70dea3e0c39b8671092a05527dcc7230e3a430c2304f8381de00745a7815e824300742b880ef02be1ebc00581211e8b1bd4631801c9dfb3fbc39b4ee98b7a136428c8d5f208134563d78bfc809b3d8404885c70242002c02685bc957f00840054ab18cd6058c0e7483b900e20ea2b8c0910b8e2ac47b087171e861d1c2b185710c822afa558c5c701221c5c55885ba993b1c5c77140ef81de171c4cc4c479bea2ec2524ca49094903be0af85c7003a03bc64e8b9f02423ba41b88c470e513276077815f0b8e00745aa8c471a6d063e64e91b681df3bf40af85c7003a1c5c85d81210f562e7c7718b55031e1b7468a81551a021d042458127001a19547c18fb909323d144fb89f913f6213c6d78ab318be22bc41d877d100e03bc3a882f1134e253613e831c81df00747b5894d01dd3ee61fb8411231a3b740b78af1041e41cc8064f83880e214c7a2c49922962c6a0c7c5c70e2e04845cf8b551dfa063c68a4efd8b8e0df477446f386e2055a0c7c71702422e7c2e38ee3003a3d1424e89f9156630944fa8bdb178a27dc6018efd2176057c069880710164aa407b8f61001a3e0c7dc818f07fa101c7ec86f305de32b451186308de712744fa8bdb178a27dc1a0803f04ae1bcc35492ca9fb3318414fc29f0681063e4058807093a034c4fc8ab316d6063c4ef4fb998063ef432e88ef2596223c3538254831f202c403849d13ee300c7de89f9156627d45e28daf0f562c6c4578b6b10a61d4431889a704fa0c741778cad1966063c8df81f50de53e0e33a841116d63dac59d80671e8f061c0e64f458e2e04845cf85c702aa3cfe095848b02593bf600e85c72176057c3d5883b152e2404250841114593b8e36d87469d771f341894abfa0de2afc2da470b8a961c2c2dd4db38122171c09085bb0b7a36cc0054e7b8f424aca6c6c78f05c9048604885c702423f6244bcf5711a6235c3ac83a909ea225a691c86508c1311e6b789fb13fa317c619914d1ea61ce439a86630df23114613cf55108530663d58c9c95b310cc1744ab59eaa3112048c82d012126661c38ee8861f1eac208913c81230c3c0958091255116ce21a8fa08b570d241a3829920050c3e187815f0b5619bc00e87ab1006348a2d5c09113322ad40af801d061e1eac40185c71a0205542d985ab048220ec4138a97099e3e0c77e876f195e00b4209807d1b192ad62e3838702b50c3e18785c71e8e26640488ad9070e2ad256cc99900ae057c338801d1006349255ac43316652666419848b133129de61688409333200c3e7801c8b4f04b41b581568123171c04885a714ee2ac44cc4a778e2e169e00e815f1006024404186711a4a0212048c5a70122153c00e8a77092a200c791815e8b4f02442d385c7156315c43a349d1a0a62a5a048c05d061e171c04889d1176e2ac45788f429563057c00e87af0b8e200c55886550cde2ad45e886f505852ad627e864d0f8e1d643b588ba93a327440af867118d20072558c841151e2a546af8c330a321cbc26c8a378dea2f424e8c0910b8e090436a85631c3a2f4432087488fb31f648cc40918b8e0904187880302be00747b081210296023c0488a770f8e40e43ac87ef1e461b7400e883b152e24048cc8ef51e8d2666023804d17a10c3e4cc830f0a96200c0af85c7003a27440428047009a1ebc7a28bd10ce2311a4e8c999061e152c2ff880302be171c00e8f130482))) (q (q (ReplayFast.packedGroup 6 0x20d4161d0e512c100a65ef82c31c8a20dc70d87ed070a00a421a84ad00a22bbc5b98ecf08820fdc0a98cf9001a3a5c37b86fb094227dc4fe8c0318661ce433185f9213a2df2767c4631d9d2bbe1c2882305fe2bba767c20702a643741164e9787ee3742733c35d20ae221415a4bdf805212b421a82c31c361fb437f83f716e61cd452c8c0317be45ec442890d118e238c47490a7212d2f7e5ef8c949c8b0b0c1c287e89c370b0c6ffc3850bbf179c3f442c385861a5c6ff85d10bbd38465d8876f051d37fe014843507ee44ec16180511822259c5e185e292cf0dac77342c3805212b44b380511bfe046446b8e110dea1ca43938721101a180465482c3110a4412708cb8f121d08d611a849e9c03173469b4dff886a12b41fb88d71bfe127c4fe8c33173232a444292bd0e6937fe46b846509160dac17f8bb10ede44646544a3f8916127a4e7c6ff1ba1259e014843500a212b422083f7094227dc4fd89fd1806317c61987350cf307a4890884311de1e5c35388d10c622b120f4cf91107d050e02b8e01108644843d787971d2e2d0c4fe8a3f18661ce439a86070dfa19e2014c143139e00a4028805712ce07a47088c7317b222146ff4e11a0e638026d8c7971b6138064788ad715a6240462f8e970f2e210a6ffc7b719ed36c6404884092cf00a44e7814300a233f443288630bae180446a89671b4b2e3c63949678caa1a6445987af257a259c6ee4cfd917a2e3e4428ca8939f050c01487ed0dfe050c46cc73514b2300c5b9917b11e2213444288bc8fdb0e142e987ec82f3122c08b82568287050c34b81eb03da05e44e7861f22a105e634b81ed03d6050c0bc8da516ee42ec3a4861f0e1a1bc20d7c3a3035d05e602881430052015c34b81ed03d6178c3d785dd02ba05e44218a8d152e263c6018901044623c4477849d0942039c42688c70912100c4608b9d1946222401781ae82f3175c34b8029226a1c34722402980521a5c93880510e361d143a48ba30bce178c5e18a8d180623c44268d9c8053050c028802919f233f40bc9041033206740cd800b07520844182811902aa054c0658385101a23640fb86f5214e18040f68623058617642ad875721d505e60148cf91b6207b40f5817502f206743008721171d36c60148cf902a60aac1c24cfd805233e467e81eb02aa0aac2e94cfd828600a467c872911b206640ce800b02a633b41098557063e032a676d0a7188318044acc17903d9236682082670332066c941800a86531ca476782b987521144133402985720ca4014455d901a0d4c16188bf152a1bdc37d8115021e30cc4958fd485731cb40a9812b01ee056c46c80290232001c02888bf0d3217640f681eb02ea05dc0ce819b1b62097c30083a911c60ae436387cb0ab922fe4068353152e2a5449b8901186622fc24e84a11d7a256246cc02902860e140ad872d108a2dcc8bd8885117a33f41e3847e80530464014838502a6056c46c8bb1108a45ec01388851716097c48948d9800e37d44228e1122f500a608c8c4102a604ac0288007000a050c15581ed03d605d40ae81770052009c0ce819b04be0ea45d886011bea236429884ff0f161e1c48a4c41828604640288007055607b40f5817502ba05dc014819d03360ea430088d9042a07dc0a7910e96fb262c324898f13ee1284811903a91b31a8c2208d270cae198c2fc8a3b131619244c88c5f22423dac1a94649844602cc10142ab80a207a634c819f8f5e45aa0a1c1e907020dac0a1816f03da2e2c32a90a70d2e2af40cd820921a9050e0f48329028605540f48385033e0aac3248d95046606641048fa08c93456432490a70d322fa435c86d10bd2380c0ea822c8c9307b40f58171044e06640ce819b001618041d486b5060a032a0cfd1590d2e07ac0cf82330c9248c20cfc1ed02e2067c0d088d91e950aae0f4838106d6122c0a18155070a0144155804d0b9a1ebc5e18a97152a26744808c33093e0fe42018b7d188233b439a4c41846607bc5cc8ca9104e22146208655214e2ff43628e1a988307ac73381850dea094a5bec73517e6453467686f90caa198c6c381ed03d617e40b881a31a0e23ea155c48b101a045c5be414383d20dac1c0838501ee053c67c8f6109162034155814316fb1bfc0c8cbcb107e195454b8f0d03d5050e7b08cf90d2e07ac0278143017e08cc366819124610aae19481e982a60aac67c8f61106a015c24581e9009e07ac32a86970dfe31020f4c2ab02a6002c0f480bf02e211d411642ab82a605bc0f68b8b214e0aac64b846303360fcc0b78b7c855705bc8c691ae83d3054c00580c102a63d840ad915900a20aac0f487530ed640e46ce8bd90bd21a62155c7e703d30a3c5d8847b192e21dc700405186fa2edc21b900305d20bac1418285050207a48ac815319f220d4028906f001607ac7d0820d0d0a37fc155917a9bff325c15b82330f1a361c43b88bc83d30df45db843705d60a0c0f48cf902a52cf62f38b3c83d32edc21b837d20060ba486985fb0d22431c85e88c10c4a37fc0f450c7886e431c17450d3976e10dc1be82e905d60a0c140818320de2e2a863c2ad22f542f63c6917aa0df01541f781af0ca21a146395041971607ac3488182a00712a48209003086e2edc1be906f05d141ce4268bd8a0df0a4c0a980f719f23d84245880d1a19410621b8bb706fa) (ReplayFast.packedGroup 6 0xcc0cb506185de120c1a3505f833a066c0cc8d87171a3652819c86317b13cae14c879b059d323e647890e9d1722ec45e90a7095a078410788e3045e2fa44874dff932e1c0c3808a3a98cb0de45a342739d1637fc7458ca704e63cac63290331d1641061c2903b906e1fa2819c48b080a19c461e4c65994e3a2c7958405200e19c46325007870a20dc75c4f2b870a3a22745d1a7200e3a2c6538f2b16e209cc202893119a20a9a795cf2b0581401e74a8f2b200d40c64fe8c3313f6320c00e86670cb619c4388810902920374068805f13363114808c6f70e693cae653840504e6007425089fd18661ce439a86670cb619c4388835f0dee01ac02f80d116711c46795871106fd401e6538e95080a09cc5b88e6f06be173a801c887250d3f3e51f8c2909a9329e0148273194e00747e78655214e1a6434b869100f6322407b8109020a1c7c07091549fc721143f44fd58c0e23c27e7cca7118645ec5b98403110a22ec4268c549d0348c47358744994f0eac6534d8985c60bac1f88d88994f10dc446d17b16e622146399031117909ce1b6827322f62c1c4008bec902f337c1d442af8e8a099c1048b7484e733044228273102e33044c0807b06da39f41d5801d0fce230c8bd8b7301c20abc5e48c2923cd0abe15784fba30624ea157c135025e002c15782ff06aa0ea4446879109f617ec33e8e80855f0d7415783a9192e081c5d880270459205e65387e7102e230c5b98403094227dc4fe8c03186623bc39a88c70dea2442653ccc1108a329a688c4372475329e1b68ca722f5200617f8323163a0b8a3fec36d05fe0c041918b1d1a21140e40087550ff9138e28184e28b2f07442cb4f0d82623c327cbc5c124c9236e43388da9c0b100c7024f9581ba463a7c5c8331f292a9e0238aa69efb29a45da4cd1891633427adc7631eb538b62e08e2c9e9742c438b4e47a1ce391a538c37b14e1248646b89209e8720341a94b3d87162cf279ec7ab20653c4e2fd8f7c9af719046bd4eff81c60552721c0e11c85391636990109c371b6c8a249ab80ee26aa6f9c66f219d35f63d6900699fb170c77f4c9d8212417a38cc5c30e31310e3378f9691cf17fc4734c3f8b8632725f5c7611fc52f7e09d92688e17170c3854b2988ba481a58fc5cd23692b8e2ee8fce94df178c77d422984522faa46cc83320c12316419906290d710b453747ed8b863d0a396c3711f151b0e2e68f3c8bbf176475c455d818e1b0a23fc027229d0c2622c8df284e71fb400e8029198220dc2f3807d0ce2230c5b9917b081a1ce452c8a6314ba2d5c6018caf12022d240e781cd00a2312c621877313ca2a6454f8aa113c203c429d8567002e2b8406a849b11de111c0c6405189661ea428d402984e601443f68029061233042f386ff11b10c2602883850bbe00a402b848b00a230fc3f64029805201443f6838504e61254047894719f2179c19c847f033607640ce855d04ce1cb41828309075231cc5ec886b14651cb600e80cb0d761f6c2ad455d8422084c1d4860110da2f6223fccc504d207bc10986f5214e1d0c0ae8b290e690ce6102907d19890b0e401880d033f0c045f840519c3600a419c815100a21cb42ae8051005202743d78e1b092a0ce40a8872d033e0c04062814d04ce0aae37a8f5f101a1ca20cfc051005209cc19c8e1b033e0aac0a6809d092a23141618c970aba066c1028cc48587386c0cf8029067205340a8809d0106014423f83a708820b0c94783f9080623ec5ef8cac918b1ebc1e38d7d17e50aae0a8809d0f5e023c02e8e11176212941d5826b10862a3454b8a951806305c4808c3305a20fe424e873511de2fcc22386a70c562b8a0cfce1b00520ce40a8809d04e6023c02882ab163e38440cf88c4963f0aac014833902a209cc028808f08ee391467e42ab8052125418282731e260ea41558b1f1112230258fc2ab00521254182830904e6218c58f875885570aac70d4f139c3609cc15588c49c3700a419c814d02a209cc24a808f00a21a5c70d8f131e960c1406288c50752066c6624f4b918a39145ec4f13805209cc34b8051013a2f0c767ca8d180638da70dc3390ba21a5c014814d02a202740288273092a020c02b8ecf17862a3454b8c03126e24044788e1b1ade21344608bf106b622246ef4ecf8d2e3692722c8ff1c21386e1768301101a122c08b8346985b1d0c116822f192e068c91848bf82d20744662455d813a4afc94d43399c3600a404e8051092a020c02e8967185a052c7228ecf0f5e4934786880d0aba22fc1a98339152e305c00c82cc9e1b3ff43948267018e36e47898bd09d9f391434b8e789c8b386c0148967013a01447c48bc29c4f1a5c3a44c2d92ce3adc4a3880d091630b41a94e1b8702389a5efcd271076198c32b8a8d152a17e46018c3311de1a9c39a483b8f5e20ec8908353101618c2577c6f5192909ce0148273070a014404e843507ee4a3a139c43500a200a40478495010612b4217842315de0c1422081d707ee02bc04e805d1c2211445be848b092e27e44fd89b518be09cc0288029011e1254256842f060a38443f4843500a200a40478495010612b42118aef03ae11445be848b07ee125c4fe8c3313f6317c4fc89b5088202bc04e805d04e61fb48a185e684e71ebc890835310760b44167880b1d7e09cc8f84b7d99f23312577c30506d6)) (q (ReplayFast.packedGroup 6 0x129a18dcf8115e50a768358472830700140c1425f84ba078c375425d84ba0a741d383a50e360ae41348267225e446a12ec29d04be0854228825d15e20c6c269814f0e91193621889c486371c5418d825f04ba11646b4425f84be1934229829d1b4e302c44d869684bf0a746ef825f1a851e0e2b185dd0e81097e735825f0f05350e6ef864d053a302c6a18749029e12aa6a1c4531a85377e1d3864d0dc20c6e06f831a9a87226c21a4a3d9136302a326c29d0e3619323c1c11d19f212540bb81e48c9b0a74605864d094e076c3a2464d9816067418d829d0ac60384326471581c20c6a326c29d09a6053c25381db0e910c6e14e83a719220aae10382ab036a06749188232855739ac38a817324dd0a761d382ab053a32441038ea719f22df4133905f0d66434a14ec2ab053a0c6c1c684d286370a7418d911a892333e493a431b8556377c18d8a3d0f0619bc248865507020e9c46b864d0e4e1c8430080eb0bb212fc621464d813a226c488890f04d21e140a788990c9a14ca51ec80d11ae1ca463b4783855612441c387ad06360a744208a8f152a2acc61988d7094e0fdc8b588ae89233c3c18dcddf053a0aac220831b01ee33e4095800d101a185425283f708621eb44218a97151e24dc5598783068e0d141ed8299092227ac4f689d7147a214c80288a90cb2220a3c1c7ad10862a546198a8f15662a2c5148a97182e2a34601898f001a0bb43c18bb104d60b2c47888ef10a6213c3e08ebe8f071eb440692c91a8623c4477872f115e1a9c37d83df1a5918564068387070220fc5468a9715162a544c78c03126e28a461980d3144623bc7de8d430e5e1a9c37d8c7914760d14563855385e6234218dcddf0556110471c838707021eb44218a8d15162a544c78b57180628a4619831b08aa099c66280e501d61bd40ce804d23761cbc4068ff286370a741558e390702377c1c387ad10862a3460188ef118e23c44298fbd14462a546198a97126e305c6d78a8f08820e9422d8c67042a125418d90e50cde1cbc37a86a704d206748ae860102ee07b430a8ecd05e63afc4688ac31282154c1d0887d0c66202c3c14ecd9dca0c7218dc2ab053a319c24a83811bbe034c5598d5f070e1eb422083f719260c6c18e80eb057a055402685d9101a19bc8c38f7906860f7c821431b85e63afc18d82ca9c730a7415584a508621eb44218a8d180638e447788c718ce12540a94e3988aa3b3c0a94ddf853a0aac1ba84d2853b0aac22083a708a21b84784844f1c72420c9038199053a04a41ba8bf106b6377c766429da1060e9c7848e390dc211441558441053a099c394845108820aac1d386e11e1238e4841829d04ce1bd4903819d101a20fc5468a8b152a263c5ab8c03145230cc8dd872f01ca3fce337809d144623bc7de80d31a8604544cd892b188a282435186ab097618042c6856709b21764549429d81ee33e4095800d101a20fc5468a9715162a544c78c03126e28a461980d31f7a23c44778d430e5e1bec37b8d2d147617e4563892b11a20a747f94d4391e2214c7de865923b61bdc4a08d43130a19228edc8ef1f7a034c8ed8592a40f302c66286f501ee04a4095880d107e2a345458a95180628a461980d31f7a23bc2c9872f23b71efc35591daa2d71cbc43c86f5121d420e1d390830dc13b3e04781d716f938e61558e3905560e94767812b0651448e43488c09d9f0e9c78486e108a61144155844122d63b3c32a90a70d321a8c3d78843151a2a3c54a8c031abe30cc47791870e5e1bd41338911025233e448780d3001a221448f832f1586448a767c2ab086a0e9c7849113101a3b3c41f51db91a22b0c5628941143e18b42c680eb0a8d45ae21a82ab229f0e1c25551238f6e2342155c2ab01be453c89183a71922434c8b58c0aa37b05bc78b516b9b3e1c84780916b0c0146d60f68535178212fc0c151a78caa07b28c7cea714d9460e35b845aa2f342b46565153a2a623c28b5c1730461453e07182aa9e0f19643328a3a8d6708cc11686b317c23c1a8a2c5390a7a2ce2155c45d0556134a18fc30502810aae18f82ab11ad34c63768d3106a50aae891831f0556302c13380f707060da41bd914f101a238c8a287af22a33d643765145833a18045368aa9012e131c8a2514f863e0e0c463883f229b2f4c54650d3833a3c0486942ab86f60e0c22e82ab0f5a446a155c38305560da218fc45d22460c7c22d51458a6a166c2985123874a081c22c8211042a45148a690e5086210d48a7912307060da415580e11ad324446b4890ea29f1eb406f8382a1cb2aa404d911921ca07ac300817722b9453622884d2a28b081c2289145094a10c421a87b10cde1ce452e8c5f01c248828a2c20708a2129c88d83f7086245148a5c0df1e65451603d866f0f621ce46448a6314ba037c60b8c5f07060b3c19e8352814f029c0238268a233026c55481eca1f3011c0a050e58bf64392875c5630daa43960ce8e24a1bb1a2c36b8744980b301447849c586f627124acc60115e2256286ac3a9042208544399284a1a7066c0cc8c911b29433e00381409f0710c41bd8f82a18f1eb47c350c388e6129a834c6730e72297462f8a63182e1eb403b841320d2210419e82cea17b0e9c0cd8c0b0d7242c66058269017e086a84ec70d1205425e2e48740a0e7242c57e906f8e3a430a831c1c9039e) (ReplayFast.packedGroup 6 0x4bc180835a83b322545be847f0f5609740f1818306de129412f8655014e12044218a9518661ce46d38af11ae207644398715017e302a23fc1830036029c53580df23ed060e00d8655014e060c34a8aa914d61ce452c898f01be029c12e81e31f062e2c390815d181607bc111418396fa225432a87ab17e6006c053825d03c6369c578868b08fe060c06f864c83070e8c0cd8c0b04d2084c87c814103062e2a23fc68b014e09740f18a5309c20dec7c18b8b08fe0baa54dc06f003e146a529caf11b4e21cc0988714912b2df434b86550e72297462f8699178621be27084a88d3703346b544e1814e037c00d429d8dc2446a053c01b014e038c00d829d16fa029c12f825d03c6434c25384272116429c55487ab10862a546198a8f1566357c5468c030caa1a6c5c5805d0a32146c31c8fbd01b6033c270463999ca1cba270c4e309c218e45018ff11611109e6d38e5d15e10a7612e81e3232609740f1874302e61854146909f04ba078c711829d001608146cf429d8c2a002414e428d8e8609a460580471641029e00d825d03c611bc252837b051a0acc30a840b0e86388c0b98e6b014e0992205c19d03323e12159cda715e219fc72e820903aa49ba146c46f223611bc12e81e304be0a3430a82b31b2a102c00582051b3e41f460586b31e01102e12e81e308de365430a8ea71c46008c104819d033618041d4861d084d0ace30a800903320a76847804705390a36237825d03c60a341d4819b21162aa4159840b1e76358c300440b912a3dcc86642b388de09740f1825f051a0ea40cd908b155212941bd9233003636545f48f3b19da302c44a82051b1e2a6c1598757105a294a146c46f02e20a34554820904590a36237825d03c6097c63c8ced02e212941bd801b1c7232d402385e1046e002c309840b051a109c3f9886e9c7306740cc8f3b1b2933b613491550332184c6ca4c7997d2439a5bece99003a038c00d4adb912a426a34dc619044a367c34d498da1162aa230ac1ed03d605c41a1c19b075108a62ff8ec68037006c014834304be08a412e81e3094e3a1c24045b3a05a217a1a1c01b214e1a8c114825f0d2e1a6432a802904ba078c2559113070e0e343d78843151a2a5c5478a951b5e300c49b8d5f1866034c477872f118e1bd463b890f12222214075804d230e0cbc3db85b305de111c072831d209a0d0a2d9c8d11586039448f4229803609740f182290b6606740cd83a902e208b41048205092a33b22d9c01b04ba078c30a8b8b1c7216ca114c25d03c608a200dc98d003602743378f810697350c5f9401b803609740f1834b094a0e04075898d04ba078c1a58ddf033a066c1d4817121ce07b41168f3b04122aa21a5c25f131a3e0412e81e306962b6c1c387ad10862a3454a8c03186623bc5be8229845232425bec8c709020f145c581ed0caa1cbc37a889a95b70d2c56d80eb00350d2e00d825f131a3e0412e81e30702251c370846f07a2066c0a98d17171607ac07b811d19f204ac01386551afa00342f4880d155220e417586a3151a2a5c54a8c03126e30cc7de8a2311de23c439786fb01aa34b463c844708960d2a4c6cf7907020e1c12e81e3131a49c47c084a716fa4a049188ecf19212df612e81e3094e49c412f8481078a25645c581ed0e1e1a545e18a8d180623bc463889a931b26340ec8b7d1cf13e169188d9496fb09740f18151095526360478cf9226d006e12e81e3003617744a38f85011e12540a5898d16fa09a40638e6b1b4e1b543a186230af1263600d85dd033a26327c2c01b0bba09740f192711319006e12e81e30036434c30a8ddf971605cc0b78e3919f21804580c72722a918560478ddf0929006e0268f8104ba078c30a805d011e027424a8bb71a8633e433780af160206744218a8f152a357c5598c331eda146439784db0dea1bdc13382130c02180c00d84e2960319bc13486f50e5e297462f8f432225185630a815319f2003407b85df0cde3e043d5825d03c6129468b825f009a210c5468a8b151e2a546018a291abe30cc94c872f0dea1bdc58086e103362e2c0f590b10c323e12580c66f01a623c47de8f5b188a3db458080371335185612f804d1f020e1c1c083750f5a203441c8a8d152e2a3c54a8c03126e357c61980d311de288c7de906b02aa03dc67c800d0c2a111c6d5506b809a1764337872f230e1a9c37d8c4501ca266a7f9c8fb14713e061c68f7984ba078c2554ee5976e0bac5c581eb0c3211fa56dc25d03c612940b2822984522b6c767c19b1dba2df271cc16f04122df26efc20516f931065548c409ad32a5c41f4d438f5a1eac5354a9b828243e465a8b8b03d60ea40b98a9b1ee51bae09b8d94853b1d0c0f58e2302e605c400586010752445c6f3425f84ba078c787829d04bd1af64448721121d11b636286bd18150c6e10481710da608c212fc25d03c6444c18d838707020e3486184a71e1211b40cd825f21621bd439386eb0e5218046a1874303d6388c3118151092a2df406380eb0af1350e4068655254a1a3a12fc25d03c6129c784819b08da430c18d85ff0bfa23543908e25121e097c449888919f2048c095814f029613fc34d911117151bae5f487430c3e389218dc6eb1a8639ac18d8f0f029e097a6a1c68b0dae4702188c55701960c44363471590e6076410982628dd709740f1829d853a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8da368c879121d18be00d80a700ae0af423984a703c62b2c3b5887484bf0af423982290dbe387c12f42bd814e3c3c3688381057a437431746d1814e0e3400d8057070e1eb41ba838101d645cc02642bd814e3c3c1c6801b00ae0e1c3d686f518c608a40538f0f070244a415e4229814e3c3c1c6801b00ae0e1c3d6865504522fcc76c42298caa029c787838d0036015c1c387ad045223545f98af088371bfc4068ddc845319540538f0f071a006c02b838118ee243c48886430f0a226420d84a708e608a45f186948c9f1bfc6ee42298caa08a45f18af0845317f4114862f81d6386a2cbc7d30b6910d61798807068d10c647f84a486971fac230888916da4ad2053c01b0362029a1a1d23f0e6a1ce437c9046853b03fc07c8b3a841f317c8f941a39ee21b8425340a78036083c14e801b0582068c053923307ee078c21887ad10862a5c60b8b2904d61dbc1658b6d05263c7a053c1a308de006c05382c1068610c48144343820a1eb44218a97152a079c61986ed247e48f41a187391f2a411a1a1c62f0e69089691e8c448347029c00d82c103461eb41a186650cb2210c54b8a9503ce30cc91e85f9188a089421a8f4c8687068c00d80a7180e0b020d1c01b014e0b0410783430346195433b8aa88687006c05382c11b260d2a0d1c01b01c610c405382c1041e0d0c0f681eb02e618040d1864b0c9e132c6a485968cef1eac5f944cb8dfe132a2cbc5c10b2e477c296464d8a9e15e212ec5c114be002c09c92c4844b1eb460388430cca2a5c622806d03ce3d32107c01b044a078c471820f020e475c38e8910841f08940f1845f041e006c05382c104ba10c411987ad0d461b445f988430cca196454b8c4503ce3e52317c6ff239e299221ac0611c150896253846f01c610d472c84a708de3c0c053801b0582097435182250f5a301c1c988430cca196454b8c450bf2079c7a68f2900ba07ac1f98f8a844b10d472c84a70da211bc053801b0582097435185fd1e72033c06d81050c9a07b40f58225030a391c1f990350cee18bc3328659188a490c2fc899b152e262c933899d0e2b123410082508cef1bd437f854b12260c44416859f0481193602e8d43239918be5e58bfd100620346a1871d03d60fcc4894435814e006c160825d0caa08a421a86d1180e3ce43178bcb100620342a5871d0b8216a428f85788c5f1bd437f854b0b8215e428f84c1104e16a221ac0a700360b0412e8c0709c1097612e8677086a138607184a8886b1a6403d8435014e006c160864d152e079c27086f50dfe13543174677886a3982326c43500360b045e186991cc1097621a825d218518be41984a70bc3244c4448c9089c3195468a8698882b24ec060835c84bb1b4487384350bfa396c7298e8a814f006c05381b109c20e2425480e32392097402e88dc84bb006c05381b109c210c425480e3094e32441e8847313a628b48e480db019e0e2412e92370caa1a5c39e87ab16222a345478ee118062acc59d89e911de231c4878879115e229c1d8841489c3006c05384b783623ce21a1c36f086245b40b2425d8036029c0d884310d2a29ac91b40a7814e1a5412e8717248d097605389db01c2097215ecedb04cb1d243898ba284bb029c34a801b1c3e099412e829d886a4aba132c0a70d2a387c36f847304bf1d143898f1084bb029c34a8e5713021eb400d810713b6210c5468a9715162a3c0f3893714522acc0a480dd1f2a017403080e301a2000c48f8a45246e3ccc50589bd07ee078c406844104ba1d3c29d929d0b221c0c273425d85f60d1415e8d4b109e1da474d84b7115218bc33b4183897e15e20bac6dd1df5029e0c1825d0036029c083915102e9097600d87b1086a076634b8e1f255d060e0d8801a82eb0b0400d40a780f6006c05384d512b62a545e1922f01be3a92053c9d301c63cca00dc25d03c6006c253871b014e060c3a290bd0dc2097c5be83a9078a1d0c0ce85030ac5040e0f5927102ea066c09783a912b2084c3878266808f040c59c401b90de060c053801b04ba078c0ec80df008e09942f0866f03d6066c14e4265808e001c053801b01b2033406f81d916fa21bc0c1825d03c60d0c270864d04ca03dc536819b101a1b84637911b0c561bdc3d68665188a35e44cd8a9700c22bda326c25d03c6006c5be80a710de033406c834309c2366c02380e101be09a4133819b03de084c06383a90dc218041d58c412236180c02e87ad0c9a21045468a97131e079c0a48101175e088a326c803101a471a270c6f50e52132e4068c6e8687006c8a580a6808f006c05380df008e1b840ec825d03c6060c0ba809b0cde446a023c25d03c6060c0ba80a70746066c7118e25001617f40238ffe82eb07ac0ba834283b32df400d886f014e1ce452e8c5f2242033406c81d909963dac59d80611fc1132e00d80a701be076406c80cd04be2df4437873914ba317c8908a591806060c12e81e306d2129437081e9033607ac3f2805d1912040c24041d997c62df20c1cb7d112a19540c187ad03b22fcc34a4481800624ac59d894f0ea23dac404811a83b32df444a81830f5a006c32a80a717e6037c0c1801b00f62df444a8655014e2bc433f80e10ac63ccc0ec91c90b86152c1a98579151e12bc6af8f6c88ff132c28c41d9901a0424698418384ba078c0c1836f03b2271466f8ea110e6) (q (ReplayFast.packedGroup 6 0x326406791fa913319c433986551bb644548198c731112221c4428f090c021d643e38c1a911744548198ddb111631cc4448887110a15dc78486010eb2085492b8c1a911b329460d8600910339b487d867b246121d65af83a88f1b018c85b45499d8a00741bf87e90bd64674422928689cb0a04446426f908e3bf4085c7d1108e013400d86c306ea0e343c68ccf10ea220408584e513962da46198ad3247a1ce41f3826e89cb202c40384e50a922b4c56a8c5f1866448439c85c787ce2d0a272c80b100e17dc91e8a5d14ae317c8908b43141a13942e3889581d2035c59d45499016201c1378a2107ce1ce45f98a590f462d5c3188ac5153a23c42a9885f0c16159c06b85488aa70e742a943e78cce196c51d426f900e3dac478912110b21d8c5468a9516ae30cc2b3873501ae3132085c01b107e2a3454b8a951b5e300c619923d0e721954333865b188a28ec71b8aad158e24dc60b801b07ee2ed4220855313ba0a5424783e7069209bc088810b00e2266a2a9c26d11de154c18e48818f1a333c361838d02fe211a43acb1f0256173443a808702a921fe29b8a3690eb002c437c72922b51e3666787d10d860e343d6886f00350fc61f8878d056d21be3398bf2908f0e0436147ff8f9a2ec23e9c8c712151efe04f828505d51e1641388bb121a21dc31088e1219614aa39ece4104451c565e8872509de06b2386cc910036129c5da8429040e08cc1168c6d0c3e00140c046e58692110c1a246bf8ce2199c5458a29152e24dc0328071228a266c087859109ce0a6405a83448d0f20342d64647901a14e437b87351ebe29743cb87a31ada317c2c9858d1ea6045459845aba27620fa2b8d0fd22d10f2640683c9188a28ec50285710a764a7c7f245718ace03a42b843c98a72164c2b380b101d204543b38d3284df2204423887e824328bc54a405780ae132c16040a7870e029c04f81510242015a0a8c5d902b50486160880d00361bfc08b8e4d0af634a452c8a6314ba300c4ce8d6d18be164c94e825f244620e429e87930ea218c44c58fbd188a062c38a87fe814f015c160880d0dfe006c3388bcb0581015e16081211dde048402b80a7012617142f18159017e03040a880af101a017408b801b18222a5c60b8937091a09bc726415188de384411683c91761029e0a885dd1d1e006c0538e4c82a3015c00d80a91ced04860908a971821048602b815107020e1c406805d022e006c60b8937091a04842e280af1c7e09be20987ad1925048600d80a902421b743a58747216a1c3430c8eae8243006c0538e3e80af045c00d80570bce17742f1880d02420e1c1c0807d0f5e35e454b8a8b151e305c49b8a291abe08ec12f826f0bf219ac775426f891a0bec13783ff11f512362468b4084df0b44167827104de0a546d5848d11f50bee204897e84bf14e43808592814f1ebc6bc8a8f1abe2a2c5148a97126e305c03e880d022e104c33a90af142e3cac8638051014e3db2090c0570bce20342f185dd022e006c7478eef00fa1ebc6bc8a97151e305c49b8d5f1c9a104c33a90c700a236ac06b848d1925015e02b838102b5029e2588dab1bfe4a5a02bc7bf003638fc209811702b60e3440687ad00ae19d403e920f1af22a5c5478c17126e357c55990af142e431c167918718c20d1c2468f9d115d015e02b801b014e1d1c3a58b170d0e1afc119822f08d60602053d2310cf648ac3a440579f6a055200dc01b0582006c05382fb0242097c02b880d057a03ac2ee8a2c857b1bfc6374057814e0dd409082fb0036015c15e85ab10861eac07581e28b572a5461980eb0c8e1772114c22905f9097e17d8121014e3bf20eec8d10a9228845634121814e04841ba8ce88243077400d80a700ae1e14372880d022e20fc5468a8b152a300c5148c33024217642f186ff04be1cbc2ca8593237614e4478884f109216ac44f886e8b57123c2468d2c82431e140ee801b014e015c372880d107e2a546198a8b14522a3460181170b5608ec090848f091a3aa211dc703047516ae053801b0e02164c29c873d0bb9048617d878503ba006c05380570dca203441f8a97126e2a3408b8875024219a42ee8c450fa60c4c2d5487585f6006c37281170f0a07740538057101a20fc54b8937068e0bbc3d58d0b086a2a546198a8f15662a345a285dd0fa640141898ebe8fa7029c3dfc3871ddd1b963c2801b014e17343e986e50ba11e1633f87850f7e1f4c5f9486f90161e0468547d38036029c02b87ad0f561f461c386c28f7f19fc053801b00ae195409091808f0b19fc00d80a700ae203408b86ff107e2a2c514859509b237cc94447698f7e1aac3fa467f9cae3b6c33f92308e7b048439746e582422fca323c7351da21bfc2e6462f8eae0ad21c7c87d115d0bee0539166817b02f417d43138966421215ec0a706ea3b9a12fc6650e5d08a64e18ac883c7176477341dd8036029c02b8f0f071a097c15e847304520e1c3d68375070218bc6c386e50dce210c5478ab3071e05bc11384a707ee078c0ee88d708b643d43e883130182055439e890f0e46191c19785e90ea637b239ec01b014e015c43c8891115e0cbc09085cc871f029c787838d0036015c1c387ad0702210c54b8c1704520dd41c781e50e86017424a83f703c602bc2208c92871f0af43178d8708e6192c328838f121d18be15e84730c5e) (ReplayFast.packedGroup 6 0x320c07b81491ec10b7e32a86730ed62f6445d83f70eb619543398671231600ac2e58667116a0fb462b876d109614d416f8dd1252610e460183ab11e223bc42f86a707ce2a7a3c2c84b0eda0b72390c48b1b7d16e610880e30ce216e4277805d0caa173429945b98386017401586710cce196c32a85b90b9a1c8426485330a6a3d8400584ed02ae02bc1c5806500e224ac2fc86a315fe0b743ac90ff0dea3742390c67103860174108802b0cce196c33986550b8d1afe0bf86798056199c3398dd1233227dc4fd8c0318be03d4323c39d0cf1171e2e68535095e05fc25089f713f62d5c6018c5f0ace23c44778843107e1d743ba87688b73038c108456f8eea171a11cc6a51671084633886730caa0134108823909ee037c2b6c4ed09d613bc2e08f01048215e426084bf09861d64300800b0f9208342b685af0d8d13de02689490a96153c2a686cf01be028a11cc02b0ce2170432a84f70a5615bc2e0852b0982209c2e0853300ba01342dc80f70472297c30fc48b193513de33886730caa00962e0852b004a299c5368ff70ade2f42108c671042212fc81c856f0799128e7fb8bd0879b1704276882d09ee16d2108c6710b821954323402b8ce600ac30f82110ce20f342e0842909462ed432a87e10e42130435f47218eb222143c246bf8b82191e8e2852a8423191c339802b0866084403b8109029246c44ad8a951822191e33984a31e61187e25183cd1a81128e10880df0081123e39092a088bb2e3c48643cd8422038402043c785fe0e044018f1f20ae0ad43ab87530fed08460208211078e1bfc8d883cd0e6a297462f8a591806263c33986670cb631bc7c888ef01ea223c0b0822288ab2e645b643cd8ce600ac2148211078e10747848bb511ae0f2440182bd23610f264888c1b21ea1caa1e3c67104dd08463388211108e0f3402642118ce600ac0208bb50ce2084422e84a301d6177a112c887121d0846020867300562ed422091b10cce196c2698375101a08441e38c6f107e1d3437b8a8d07ce17e44c78c03153e262c3248e4111e108463388673079200ac20e8bb50082134c1ba8381044a235c22d80eb04210f268d8804109a60dd41c0880d0f6e0f1c0758b34878f19cc0158bb5088246c4637883f0dee2a341f38c03158e39c2112c4551d760856004811d18d908462ec82150422171485540418ce600ac20e8c91176a10a421983f70082081c1128077078e08b40ae8181000a31b407b814912ae320c6128a5d038a061463d81b4878f0f1c339802b00822ed4103841d1922187c11643c78ce600ac0208bb5040e10746488232844b19cc0158041176a081c20e8c91046646c43398f2d0ce2042c406802b008239341c08bb5040e107421983f70cce196c13a883f151a2a5c5458b57182e28a41e38f01189e089437a83c8878f17fc4438be10e4e243c2ec826711c204740a590aa84eb235c6c3888d0e4e243a112d1b1101a19cc01584330ce2199c32d883f0c8e24fc6228a0b0d7d0106339802b083a32445da8433236219c432a8e4d008208941b4837501c62c8441982751a0217047808e49097e23743fc42758b821d5426085350a5613ac72485fd01450896339802b086646c411283c7070101063398e4d005610746488bb508660fdc8d886710cce196c32a88d7111626f4446880316da209c95e8057022e01dc1c9916912a6255c5e28bdb145226d42c9859504ea116c0f7825100820cdc2738a0b127e14e46a0427588820bb44b58345091e0a6414b84e7141624fc4eb854304ea278a446c8b5111926f643191d3111b221c48d488b976a235c20e890d21ea22d448d454785fe3c7c5f8829301ee05245d8906d12ad0f1e8b48c8312b6297454a8a52834702dc2a3402b8ce219cc32a83c7111600ac8d886730caa068c5ec884d11e22b4c56a8c5f1866448441f9011101220142e340a3809a13ac27684ef0a423c04300875901461dac01086268347068c1e689bd00990f3633880e301d6042a1e3c02b034619c43398655162222346398bd9110a221c1e3826f01be038c1e643c78ce619546398887110a2f64588888d0056068c3388b211e5a03ac1e34b218dfe01dc0838d3e963f448441f897f901220145a143c786ea17642528e09078e130485c43cd8b823c0458f92610ed620ac3ac897f0a9a0f1c1e6886d0b76368c1184b1f8b82299c299852b0c02415411c84c1105637ea446cb110ce219cc32a8ddb222a40cc63986550ce62db4443888c962300ac0d18225a36219c411284cb04dd08961129169190a294a584c7972145294e890923d148b0f9c8ec41a38ce619540d14a3789da38b42dc423984723d042e0852a8097012c843402b8ce6195401589e8945f0dec3df809f05d60ba41408283160e20d49288758945b0ba48a3853093d30dec8fe489987e22302015c6730caa27a41b78f490ce21954339889913d200ac06f8a2199be32447e04a0d8a9e3c042bc4047952e2a540f38c330292404406d804680570dbc04f87d105d60ba458382a517b237e41e58771005621dc7e9853093d346c44f4880d107e2a546198a9703ce199c32d9011188a274c8a749e98ce226f43e849d3819e036c4e5d0ad1387266c02f8148937b19cc32a80df1cc107fe0ff873492ff21dc3ac86210b8223762a68578844b199c32d8a97152a079c61982251e9a))) (q (ReplayFast.packedGroup 6 0xaa151c0dd01a2272a0ddc2110f4619c4275808702fe195433986670cb6201c405833f0ea20a8c35381bb029221a44aa87211b4106ee10881bb010d0a8e69f81bb80be01ac068899a82fb00ac04387a302fe195433882110cce196c151852b06ce05f402e81c300be14d425785550376201c3c28dd08aab05fc33884ed195106ee35f883e82fb05fc151852b06ce19c433984ed09d600ac04387a30caa0844333865b0aae211c3a6875b0eb221a4421883f0ebe200c43f895512a6320c5ab8bc513f62974445817d0aaa1bd43948a3f091606ea2aac093010e0844333865b0b76155430086a30ab204f452787348ab31a8c0578a1d0acd1556338802b0caa155429a86cf1ade04c22aac0930ce2186c2638623001602fc117417d89d616942d085550ab243fc0be86009117200c3e58c9c90ff052426a80f7193a465c394855921fe05f63678283098e05f40164869951a2a5c54a8b571806079c619814901f6040406e892b0bf21cd411c86f50d4e1d8c4748f0508f6361c5c148478c8e2a3454b8a9516ae079c619814901f6040406e892b141219e625d82388c8f3d4c421883f101640822abc08701c20842295c67102fe13b429542d98ace24d4474403b80760b3a151c2a30caa19c4276802b0f4619cc16c8803107e2a3454b8c03120223c4250884d108d0b660bf8ca8854719c4276817f195219c4276865505b214d432386790d9e017401580870f4605fc15186f50e6a34fc5318a5d1202317c41f849d067e067a151c2110f4619c4276865505b214d4323867901321b3c275802b010e05fc33985bb21fe155c06487590c020a144348bb110fe12844fb89fb01c2300c62f8c9711e207a439082a290ff19cc948484787ee2f6233cc6710d9e017404387a302fe19cc07b8133029225544ad8c03152a3d4c3bf8ca88c8f05fc295cca906771e8c01586730cce46644fb89fb13fa300c62f8c3301ea191c39a42d985b219c4276876d0eb21edc275802b010e024c10886670cb61f343e387cb067614ac005813317e114ae25784c70c021a8c8cc80d113ee2874295433b810e01dc015840d0f4619c4668833b0cf21a8c2dd8601098e29b216cc6710a4219545ad86710a4213b4049876d0eb21f243e6884720e20bac16c85af1221211e33884ed0eda1d643e587cd02fe024c10886730caa0a0c195800b09ae186c310862317b20fdc16a884702662c4a423c093001608440158087108e02fc0708230908f36e42dd848b15dd1e8e338817f0e2114ae5ab8566812705fc33887110ce213bc017808702fe195433982110cce196c049808d0a6212bc2e3852b1ea61afe5468a9516ae30cc11cc2390e6914ae35f86550ce219cc04984ef011a14c42578087005e05fc10886670cb61e142954797963a15da295c4af005e001411c8a27120214aa3c2c0870ce619c410886670cb608e45ab8a2515a62a343bfc8f10e4320fc421880b0eba408211cc56701ba034411c46bf8caa19c4339809309de023429884af010e00bc002817f0422199c32d873514b2298c52e8b571806240462f85c70a5620fc4218567101603740688b3b12562d0c2fc875d247114ae15884651efa15da158c2b10c3614aa2e3c36702720a941748961163914ae5cc84d685632e0c5cc886509ad024e3398671005e024c277817f0a56171c35f87b7107e200c3dc82b10eb22e6458c873485630ac452646bf810e00ac10880770126103435f8a630e691afe8908c1701ba169c06889de8b8f08440438093224201dc7a985010ea234fc07d91748a5708440158087005e024c8908077081a199c32d852b13f227ec4da8c8301a2169c0a480dd1336000c4958c45129e1d4437c8f530235169e3cb82cf0efe2102295d199005514063cb880b10810b7e7a987508127274401540878caa19c42e6808702fe19c438886550ce205fc16f85cd0126169c69b802b081a122c51f8c9513f61be462f852a812719c4015817f0caa19cc16f840d0b9a024c2e28f610b8e19e428085bd0b7643fc27584ed018e155c300875910d21d6c35f8721091628fc64a89fb0df2317c52247218056103433c82628e2b0b241d5827e8d7f351c0d683eb1181140601586550ce619c40bf82df081a171c33c80931ec217142e686bf0916140235fc8030056103411a450184d2099c4138d47018e084c28087150c020fac89146798dea325424587288b8f19c40498f610b8a00ac0bf865505be0dac180919913f6317c5868bf086770f9c015840d0a562a5c60b89010b5a127c19d8f6b059e1d8416445b98e520b72295c8430f46291216fc5cd06fa027c5aa853302ae13b46668f6085bb2e6466a4087810e37520bfc211005619c4339865505ba05fc25780e30b9a0b7c20686be85bf027c29a417f8422038c16e82df042200ac33886670cb619cc32a85cd013e171c5aa84050a562a3454b8a9518062404619817f11de35bc39a86a7149d14ae41f880302fe03d456b8ad3120228946b785670a6e3e6216fc211005619cc206867901c605fa16ec211005619c432a85cb09920b7429584af05be10342dc8a2701c63d846e8887f0acd16e626485cb1202038c24f8f610f0a1c841bc42df8b9614cc071809e85bb16e433884c909de002c27685cb042200ac16f82dd0eb2212c2ac8847081a038c1c548479ba2128437a89fb0b76) (q (ReplayFast.packedGroup 6 0x28fc11a8c2b13ea14cc3bc8bdb013e3eac273492797ba2432484c4d907ee241448587c716b1241640686f5091e045c51f8d650b291a1e0e186730caa19c48e984c50d0e249c2788d728d0f19c432a802b010e1e1c33981c318e60fdc2628b0b046a474c299809f17761a1c92a4235906e203411a46878ce213c433981c30f0e195445d886718e6474c3cb83a907d21e443438bdc898b19cc0e186710caa235446b88d30aee131488291d3117618043ac886709e20ea41f483eb12121e42262c6550ce6070c46b867111a61e5c46a8787010e221444387590c02131434388371c111e1e33981c30ce219543c388d511ae234c2bb8905197a22ec442888711121d6430083a9098a40aa482cb6d120a474a3c3c673038619543c38b6d10c6474c443888905611e1e33981c3121a43d444482b110ce2194300855591fe306a158c2b10ce6070c7f78460856319cc0e1802b0caa0ac41b585550f0e237446a88d3171e474c45d8b6d197923765cc8b6d11ba47ac1d448dd90ce222e5c788ba856b243482b835d110a222415a4787874e2eec17f903318e62db4733455585620dac33981c3010e19c432a809f0aaa1e5c23288d705fe2e645b68bf1079204a2158c6730ce2070c5b9865511161a1c04f879708ca235c46e82b10f0e14c24a7cb8f220923761be800505060b9483883f10f1224323c3c1c30caa19cc5b986870f2e235c65488850f0e243235ec8d512061af48ee4687810e1a1c015488b8386350243fc5d90de7027c37943e787522c748b641c38ce2070c1f3887f06fe222c81d488d81ba45c2445c3e7038621fc1bf86730ce219543fe888b07ee31cc27288851b11222e339867103860f9c43f837f0ffa00ac81884a090ff0f9c0e1801d0ce21954071809f106e0e2c6e743e78386007404386730ce200ac333865b081a21fc6e884a10dee27dc4fc89fb07ce17e46d78c03136a320c5638a9f01d223c4794883701ae3194495855300ca0a5c66e487f838619c482086550ce600ac0e183c1081a021c03b835e8783208c3ed87e722f6221445d8c7317760f0443b890d0bfa2392434c2a5011a0ba23fed17b0ffa2c1c5f64847900a20fa3d1c40507f623ea3c2d06717c91dfe40683468ec715bc41888fa8ec3337c64b41c38056021c333867303861bfc39a8a5914c62974601890118be128420280f48adf0fec80c41c38386021c2b7880d107e00ac04386670cb62a5c54a89011866128424e9011080a0fec22384168eaf300c62f80f48adf070c01580870cce19cc19d89f713f627f46018c5f186603d447881e9108620fc808885b0add1afe1418f6e8677128424e840507f6111c6754263a4c62ccc14292051639084611181b704a1070e01580870ce2199c32d82630422166480887350bf21bfc19d81c311de2b5c56989cd1202317c250849d108610141fd876111f6110c18e41c38caa1afc3ab81c3029223bc2c58c128eaf4534421875d18611afe35f840d2276448235fc5d9013e434492546798bb20dac75c45a5801e0064164459b8ea2202441f4439801a003c0a485d9013e33e49254211810e199c32d8b19202208446224263810e199c32d8b1920223114108826311dd0b6602f8d5484c72b4c56a8a2518be30cc41f88430e6a1d7c69c421191de2b4c0bfcc5f02fb20fc049c809100a18c2043c6670cb6084404387a3087205fc0498c4504c605f416c833b97a6255216cc6730ce2084404387a30872098c41f88430eea05fc049865b0cce31145438a7b0546204c3a6833b0f69098e32d8667012631141088087152e2a540f38c330e6a293c06e80d12282270a0beca87108620fc3ba87b910262d0c151875d1c51024e0bf8a7b042210e43d186730ce2024c35386ab11921cd452c8a5d16ae317c2b38843107e1d7c3ba8b090f69024e21c8b190d4605fc10884390f4605f404986730ce21cd491e86f50d4a166c501914d150e210c41f877504c6204c58482d913c1166e10884390ce2021c39a86f502fe2a1c3d1817d0126199c29f8a8d108620fc3ba826310262c2433c453f96ae14fa0bfc21108721e8c04386710cce196c5038a3b02fe20fc5468a9516ae30cc39a86a50d4e14fe2b386bf0b4905fe333865b14761a8c5038211087205f43d18093010e05fc33986710056200c29f8735247a1bd435286a704c6166c33c813b06ce2fc42df8303230919e610884390f4619cc33886790d7e2a3442182d98e421d7c16c46bf96ae300c2b3876311d119e610887a3010e19cc33886670cb6191c4238a8d00be01ac5ab86788b370cec21c426390061edc403813b0b7e157c06382631a8e244a29fca5914c629745ab8c0303ce240462f88430b42166c29f85670b4b037425d45a18ebe1d7491c85668b371dd44f18a7915021ed44098077093a0cfc0a4459994b229746018c5f11d21d744214559960e32a221cc17f0caa19cc015817d19521d5c3a9882d110a31cc45d910d07d2219c21c83a9112e119446b88fd20e5155e44484211ec906ee4138f5682fb05fc33884ed19520cec0be85990ce2148c2cd817f03760d9c5f28555874a0a046e241bb8f4619cc33881bb0a5727dc4fd8c0318be3d4c3bf41bb805614ac24e86550ce619c40158211010e1e8c32d866702fe13ac0e18557108e21a441f83fb080a120c4ee88fb195a06ec51d452b8942) (ReplayFast.packedGroup 6 0x260e1118983073e0f4c24e89fd18661ce439a862b0d5219244c28fd51281260e11180cd22921abe62c83d7996e02b2101c96d07ae006c39c8a5914c6263c6018901044603640d880cd093a128422283d3040642b43574203930e080c65646af844606c4066844507a6338c4c189d70407080c1d886af11d925b661291d487af06c40e38039039e0f5c06c80cd123e000c4c2873912da29640cb898f180617dc1118c590c91294684081c684f309e4890827e93a33ee43f58cd4936f2b843068caa8e0b122c61e46c1852e0194167425584aa093c0c587048b6b2034401846d0a0206c42d2c717009a17443a487470b4a2e8c6bd864311a6242a2d2c613009a006c13786f10bfe1adc35a86a1121616ec2da88851c75140600d880d00561404693826e8a0306c4236c01b067b2034394880318ee244c0d28d470012493c09b86c12132099a0d2cc0b08da11648584041a24220fc406801b00ee27440208a510e5221bc53c80f7067a1404134800d030a002c0d28c9114f607344bd89b70b4929ee1fb84a694f3006c0208a5380ee3222528c01b00ee041400d8041191127464068bc3199d14067b58807053a03ec080848085bf448428082de8e3f2e8c84b462393f227ec4fe8d5f18be30cc28c88410b0e1cda26bcf091112243a0ffc1ff1d320cae043813107f61ce45318901206e277465680dd111a42b4110c05f191107fe00d822103fe006c110840f06fe0ff409883f709ae1ce453181e7120240dc4ee849114d60bac17480e1111a0a0c142802f17ba0fc40058913040a0cac35944d78036103c1bf83f70caa19bc6c982eb05d20a0c142917b0f1e14c426b862303d9088600d83f713a2298c39c87350caa1bd438f848b01c23dc464b8221040e367c6058233045a06640b7817314a6002a110cf71075205c4110471f87ee006c4e88a630e72195450e873515ae1c7c220903713f6320c06e80e114a21bfc26a807b0e21294631586550c2a01740a48109215a294467287088e3f006c1fb89d114c61ce432a8a1d07f204c4650871e94a7180418286b718cd29360108a4594da4a8a110c22d046e082411086e8943b0dfc272868718e60b8c04483f093a3006c09881e7120240dc38f848709391c7e6568bcd01ba42b47ca468786fe139417545efa14e1a4438f91548923438c44641ff9ade27dc4fe8c0318661ce445188f082630ec4343812302622f546b741318d0e12440718407080a329c0ff83f70d0e101420181310922038c50589d10bde04ca0ffc3f70d0e101420183b102621244071812303fe27444e54a0b86ce3b2480f49dfa03a002a4e8c6870922038c20183ab22922b4c60a8be493970d9c3f441ff86ce3b244e581ff10e5272e1b382eb0506002c0ffc1330dfe07fa248c687024604c42018407080a0eb4014914915ae2b4c56a89cd1202317c6198d6f06e2124439a89c38dfe174c41044919ade20fc39a831d093a200c37f82ed1e7e2fc2098c6870806101c20283f70d2e12445db802918e6221c075813123c126f641a92b089231a1c203840502460fdc248496b8e8a253e85f9230892303840ec4131a46244aa091c6870806101c2028123026212446534927976e2cf2248c0e30bce4162098c1230e360eac34384050262101c091869707ee100c5db81eb03360ea401481ed121203ac0b7849082631a1c1fb84050806101c091869712120eac07080e3206a253c1028905185a249c40681312545253e091871a924f20fc5468c0322912426044819903d524167f38135124d048e3438403080e10141d883ab07ee048c4788ad715a62b540f3890118be30cc48280e3107e210c24e87390e6a1bd432a880301a2038406e890906ce3fa45f28927825e40d2484c655101a0cfc8ad8149206a14440179226920b2edc014883f01d635148ac880d1fee04ac8aa41238d0e100c203840507560fdc4828bb700520e2c174812301d6345c8ac83f11cc5048e5db81231bd524163438407080a038c653477f8506002a343c3f70036102425584a901c60e1a339c4db0c561462338c4df0a2d196e1fc849e898b134c2f28f08856301cc8b04235945247d20e1c0b50efd021e158802b046a070c04386710ce6195434384c50cb51e1e0848e911af1196e8e9865b1901199e4338b8716da243460d88d71979196e0838109091e2db448944c58386199c32d84c50bf208d4035805f1256033c0688d408d0f19cc44281c3046a1a1c06f8ca88d0f19cc0e182350d0e1bd44428ee91952038c23046878ce62214333865b098a17e411a81c3010e1cd453181e705b21a1c035892b019e32a2343c8851a7e03f449580db1951131611a81c30ce61a8c2628885110e180469180e3195113163518673038619c488586550ce6070c8e98235098a01dc04386f71a7e041c0848b6d2135131604386f70ce6070c158802b0caa1e5c46b84c5110e474c64a888716164ae2262c1c30ce619c435182350c02348c071894e8563070c01586710cce196c339865507ee15dc88a8c730882221c3d186010d4617e211ac1c30ce608d444287d70ce608d44448887098a00ac3c381c3010e199c32d880d0562219c43283a90c02110435185f90f4616aa11ac6550ce6070c33891d3098a00ac3c380870cce196c8828c7307ee1a1c30086a3127e282c493880d1212243c24789050916)))) (q (q (ReplayFast.packedGroup 6 0x2ffc489424995762ae41248f1a803f006400e81a705f60134406801b041e104c33a807d0f5e36d47a18a97151e305c6af8ab31eda22c43b3801f08d90bee00c801d034e0bec38d8d41072612ac2698f0908e60fac0d28bbc88db0ed43058fba85f7006400e81a70036083c33a8d2508da11cc26983931a81083e00c801d041e0bec02684d71a46386c00d880d0f5e00ac32744d78032348c23090910aea129c47b84d68aeb2ed445a8b9485f70074107801905f6150e1c984c48697137431842fb80323502107c019041e01341ba82fb003a069c3f58db316da0d2c7c983e391ae0f221a5c34b1e11083e00c820f05f71fac5b6846105f32e445d5420f803200740d3801b00fa00ac74189d0836723cc1e44019803601f400e87af05f60f8c33a841300320134421880d151a2a5c5478db5182e357c55989c51e563db486090051162007c7ad8ff11fba23242a18a030f8a0be46454019803a0bec00d801922d206c44ad8a950081006600d83e3082619d400e82fb00fa1ebc00c80410aea2a5c5478c171abe2acc86386c11eea3a6c84484bd1406033c438401980360f8c2098675003a0bec03e87af0b6a083c69888411b6a25ec55b80cd0032040454781cf039a22c44958d5f036628247f845758ee2006c1f184130cea007417d807d0f5e1b742378041046e2a5c547815d195e305c6af8ab30396271436082d10a32401474d863b032e2a6c83243e38ee22c543b8801d05f6006c03e87af0f0e480a17dc771003601f400e87af15c619d420982fb009a15d48f98a97151e305c6af8ab3218e0b3c7b6877b230e3a6c457908907c612f22bac375009a177400d815b02b21b240548f410aea15e43f08afb0bfe17f435d86a10f050bee00d8ae3082619d400e89af0ee201f43d781b113d647cc54b8a8f01b6079c6578c1715663d340e782fb211225940b649eb803a006c209867500fa1ebc36e846f046e05740e7897b19062d243768d4d13d63dd2571c771162a1dc44d7801d0f5e210c54b81e7241a480a4d7c01b135e104c33a801d00fa1ebc57191f3152e2a3c60b8d5f15660b3c863851b0a323a6c45790890ef612f402183e387c6280c4d482a095c7006c4d784130cea00743b8807d0f5e2a1c107897b156e0734457818510f21c6c56ac1a5121d2a1e1b48e8e935f2a1c00e87711e62480c00d807d0f5e2f0c5478d5f0a3614648c3801d17862a5c60b81e715c61ebc7948149019e037c06d8a0901ee2cec36e89af055e1d34735860309792a1e3b88f310caa2b8c06f8a818dba4702124c1e7195e09224f5c0f9204d275e25283f70a8e2ed24e2c2951c791dc600d802b1a4e0072364c37502b2056c011883487970f2c3b888768aeb15d42b189c5207220bc4e345758d9215d400e872d217627564a586d5841e27ea364c5750ac61b6c36e86c906ea1cb400d90bb1dea134c47386e08d9315d436a86c90dba158c4ea81b10db9275673580df165242c432287488b4f27ec62f89f9136a27dc60181e92242169c3a849c581be1b724c9c5c5098620d40ab4991882249fa120c5c1105a0902326c6990b821d54260864d1e3114862e08097013609742a785210af1046e0438149038e033c01c811a930b1d6458390d70eb1260e442888709f921ee21783a50e3a429c852483b90660d9c41d819f10e520ee4198be505020e941b38dc08e1311d43ff46a98f422fca2bbc8d7097312b42bb43e593ae27ac4c98ad513ba263c52c87390e6a124c043862b148223ec4c88c5f07ca1c2416f86a7179a228c47643e593ae27ac47d898f14b2264462f905b09260b7c5e643d7844602cc22286a901590cee1e9898f06761114111433b931e300c11180b307ad09e624e84871ade40dc250833b07ca0ec41d78bd7003a296454687390e6a198c32b84b9147609e442144b98d4e1aa44768b5304450f9600e84a1206e35bc24e8487067627746568bcd148220ec5468a9518661ce439a8ebd0cae0134384818d05910cee1fb801d0e361a5c57187ed0e8a042440690eb1a620eac5e64279803a128481b849d090e27741d882790f423dac602883e84f319542509037093a121c4ee8403080a0eac1fb8a6b236a007413c8c110b810b264c78c03130509e654b8c05120212742509037090e0ec44ee4203840632220c6c18d04f2021c87b4279803600f44a0898519290636353873514c624040c68161075e128400d418d81c21a9c39a8a63120232bc0f38a59131e233446380ed0bea033406f81b101b22a04043833b138a0634697805f191200e40e6418d810e0074353873514ba317c46688c90bea17dc1e886e1031a01dc02f807906f62cec4959009134a282413c84b91bae1d4443d87931afd06361e886e1010e1cd452d8ab314ba317c5318c17195e32240e6803913aa06341f28b3b134a09e4164837b201222ac4278d7f0f261d424e2c08707ee06f46448a871a5e0f441ff89c4950f0b64080872917350cee04388cd01da298c4808a59131e06c424e84a106760f4c0de8fe11a5d2a0600d9049093a0f4c25049858d4e43dc0438c210035250625089fd18661ce439a862b010e27ec62f89f71806263c4c282230c120364070801d03d233944a08d3b1b222b0c1ce8e9e930b18ac12286a9088a261253cc85d1281261607080ed003a19240f489851316250456486071d3d) (q (ReplayFast.packedGroup 6 0xaa6853816f234101d60b48872807700ec37380750dda00743d58411094227ec0d0cc5f244101d601d80190dce36540cc870b046608dc20f82a9041205cc32d86010c860fd201dc01d007601d40d082f780f226443b29202834300ec36e801905ed01d601d86dd003a01d44c882fa80eb1b7426b403b803a00ec6a4833f003a068401d801900ea0424406883f151a2a5c601893712024184250929522922f3203ac4370e5201d4780868519f6293448481eb1b2a0674780403b803a35240d0801d007601e40438bf30f4202c408dc73914c629740f38c5f1ab205240678847107e036c24040b1810e01e419480b10e72007452c8a6314ba300c4808c5f0942101454240b1810e1ce404381c714c6079c0a4811b007202c406d89508653021c4b6403b803210dc725817302e2424401d92b71209068600c81a10dba08dc0ae82f700f20ca433a84111272128217bc233040a21cc3a541a1803a0bdc19f8d49034122b67a88840867f01e404386af1912007419f881f810e2f8a357c08718010bde00e881f132200743d58c9f07ee0bdc10286ae903f00641b390671c2a2f947f4812f001640e41418b0710022ec23f6c13b23f22f92062c15304ce03145cf47678dba1d9c25347718b8637223b3cf1d08491d96084880d14e51d2e119870b083e4a02385c233046e081c7ed4707883e10ac1d446ed9a461184375d09111e6240a0d0c019086e0bdc102820910e6429c0d046c9810e121c61e46bb9ab2033c93546af8032282a339c80710161d4232dc6e712123652198c17302de3fdc522401f85960cc418e40198032007c207928f0039193e3f78b6c8c77177438d8ee28c4719bc31184a087b70f6c1ef82cf19e222ba313c8f111de1aac696461f93aa0072306c48b101a30aa305c66f0dfe2ff2106c6dd046e08cc0b9816f0dba170c70e874115e2083486f870a8b4f1b7467e45758ce6339438344d7846e36540b98171026a11167358fe6803f1114026801f003a006458a87af0dfe210c5fe8a97152a195c4808c3309421274266923d080612147f942f996da0be2266c4890cb5111600e80190f5e3764222446d820a187a222c01f08da1a5c2228a9703ce1bb408387ec88db006400f8445152e2a540f3890118661bb424e824d0e6911165e1801c803f007c00c80ef00390ca636e82fb846608245ba91c085e3207c420401f803e043a15dc1732121043e6918461212223f447988ff120501d611b86eb24d1007e00e80190f5e007c0148843152e240417d827900320074026880d0f5e210c54b8937151a36bc03a82f1021e0c741a282bb1acd01d600e801900ea0e443d78843152e2404811804d101a2a3c6af8937182e40bc0a980f719f24184006816f21921d941fb91a7230d01d600c801d0f5e210c54b8391009a203449b8a8d1b5e0174034807502a603dc3b282f1177e0c7217dc01f162a007400c87af003e210c54a8c33152e24045468c03009a23bc75e84a1093a111c4f883f90925077e8aa8fe7085e45620eac0b70162164a023c6972381007e00f86971502007c34b871b2382158c0ce81a51739007e03d801d00321ebc00f878705f6011c4218a971ace036c0f3890107f2100c0a4903722f1011e39480470d0a429c7808209045e077c0ea81e11c050bee00f807b003a006413c89f713f6033406c8c031906317c0f4814921c60d4c8908480808f011c2568463040e0bde6cf8f010465011e0238a6d1c4605bc05cc19d04b23c0411740478e524a8c72584750651007e03d801d0f5e007c05c8bf31086195c33180cf008d02e600f807b003a00643d780b90c46083c101873923ce322452e80fd169203646ab420f841e1a14853818d9e02082484581d5045d02e600f807b003a006432a86570cc6083c12481e7120205246ac849d094203641fc8403031a02e422287f08493298c54b8ebd163d083e10784ad08c63c9c898420f841e1b8c7809091033a0a340f5420f841e42440b9822f04b61d0a107c03b08c6325c30a819b051900ee7258d95026a4a8a00fc01d0f5e2fcc394813b0caa007c06f92a310de083c7f3915521b2002c43684cd0c4d007e03d801d00321ebc00f8249094227e42d380cd01b225044da892b0076326a124c01f0032198c32b807b07f2100c1248a6315ae1cd46728a4e8493079c4ca8901031a052424e80b901da1abc1eb8bf8831b265411180d9031a34ea00fcbdf003e083c1178209214d007e00f820f82761b8c5ef8f011fee33ec2178fe6803f2f7c11790d902d208dc103800b192e12b40cd8e22803300743d78019041e09240268b351a821fbc3ac82f7003e2a3c6bc401f841e092400c8771009a1b6c2ee8747003e006c3a5863f0d42350459a87ef0eb20bdc33a807d003a1ebc02b8c75022e20349078c710ee6180c2098c25136a357c5598fbf05a23db413884bd140628145518a9d110622b217bc01b06ea2db4255831909a60eec21f4249803e006c10784130cea01f400e87af04920cd48b48c7512a6255c5ed8c25136a357c0e782d11eea2a6c1d987670c1a12f45018a0710e2322c7b582f68493007c00e801b041e104c33a807d0f5e0924083814912ae30944da8d5f1d56073c16882cf1eea303c8c38a9b0ece183480542498492006461f4249803e007400d820f082619d403e87af1d0620cc12488af10f2) (ReplayFast.packedGroup 6 0xf9c5f8830b061a41d43ac4229951a2a5c54a8daf1806240461984a1093a48f42448485179a0eb41d8831d11d6100406787c10451029600a81b1002a0cfc03c80871d0600641b3883309020f147b480a520720a0c17b448190660d9c2168b1d17ca118c17f813902661dfc5d8433f802a144400c87f306ce209c19f84808a23041c37f848100ba34fa240c01909010cfe4398133060240e45838b1280773ef42fc4015803a006401d8015070e144419f803b002a006407dc3871cfd005601d80150c76007407d8991002a043a271c8850f12244a13ccd23212211843738ee9121e23dc37540fb803a00ec02682790f5603ec40688ac84f3005401d80191a46118413c90911166138a148c29105cd138e89f90a684f32edc21b81eb033a0284691846111fe1baa00ac03b009a006400e82790f56138c2ee85111e6a0dc44218a8d152e2a3c6d789011abe2acc81280150cea104430b807f09322dac2418cad11f6268c557868500e64622342c27d22c50056271801d04f200ec38d8019176e1eac4218a971202128400a83f70d4649c457887828c9f457c83044bd806a0d2200ac0190076138c00e82790a221eac1b88843151a300c38d8fbd151e2a5c48090250c9e357c026880d1fbe281c51d84db0a3214a400a8a230979193e00c803b176e144400e87ab06e2210c5458a29151a300c026880d0caa19743c1819d24e21c1c47888ef088209a4696862701ee1a9c2c9461780ce3bca271d1cb04f101fe4298407163500c6018801500fd09e601d8b150076013400e84e3101a20fc54a8c3304f2170e043873884f30074271803b009a203441f8a97120200645db843704f245648488ddf22aa067412c8cf91e023b722c0c37d1f9a054a271c03b00320dc427185118bba059a271c01d01f6021c271873914b2298c52e8c031202317c47781e9094212747aa83fb080a111c65644e3810e080e5f9801c81f700646a2803b80760064101403b8076007427187ab0a2203ea2b1c7ab0a23185c4fd8fdf1eb2144207dc01d09c6264407d85630db64704578864f1721158e00e84e31322158a267c02d099e1d622b1c0fb0ac6007427187ab0076033406c85c324422a3454b8a8f1806079c4808d5f1ab2052424e84a10d3621c41fe89f11406124c2238443158225fc5b284dd0b021f145a145c38076036406680fb0ac6007427187ab00ba018c3c68871125627c45018843151a2a5c5478c031202357c24e84a107ee0ff42498441088e040c32a8af10d462b047de85f9097a136c28945638b8604ec46c8ffd0ac61c62271c03b01be138a32dcf531ea9138e01d84e31a82188e00e861713f640dc24e84a104f2121c20287a313ba14444ad8a9510861e84339883e8c2f320c62f85110aeb210c7a98e7a8a23438c34d44e38076037c07d871b1c2a244c4429038890310dc1e2d1ef07890cfe00d802b0ced03ee00c80fb040700ec06f84a881f7472c07d411b906604ec5f240fb821e007401d8d49040603ec24e9037094209e4243840500f2021c6568c8901b242b207dc9f713f627f46018c8318be30cc0f490e30e72046c0a480fb01b22cec73d8842840700ec00e801901be0aa403c80870e72080c52c8a5d02c605843ab42a98fe62db415442f7960e1202154c43720ce2f940978a0a83a3312c542411b8a22210a01dc0190076046c0e884730ecd074608d86dd0076006c03c8019003a1c6c3b38f3909521dc43a2846b19220424406865511ce07443d5883f0d422a345458a8f0c06300c5148d5f156615d40678f75218214642c980db09c61aac47741d18dba1c6c3a282af16ea1a248d28e5d0302013c867411b8076006408d8473094e12a4212820715bd046e01d801b0056006400e8677003600ac21984a717e6117c2358e5b1cc23cf4945861710ee42443aa88e5121d02c61b7801b08663f04919816508be11ac66f895d07ce0b8c3aa814505160c54052813506b501d64448b84807700ec08d80b105ee007201dc11b0076006403a828d171901d601d80b102361b7400c85a70e3601d438384511816074c1174075803a0a3464b83950e361b7403a90d508fa0ae46cf8c0b08a62a9c0a080c303a205a2146c71b083e066c6058427051a4a020e8c1d10d8e478208dc11b067e02c208dc01d1a9200ec00c8437023608ac5c6411b803210dc00e80b10076046c084880d0456325c41f8a8d152e300c0f3893712021aec94a906123c61282115c19b21163e84853874305760a3208dc03b003210dc115872922b621cc8ac9155026e29b4154903480eb05c403a8d70816300ec00e80190162046c4c88019007602c408d80790dba1c6c8e082af0caa2dd407b908b234a05240c2815d14a112061b382e2878b0d9c174411b878a046a222c71b25450f1636e870708a20bee896822e82371b7408d887302d204bc1e281730889046e9409271045e47840b9870f24f23a02058c01d05f601e4058811b0f561044311411b81620bec0438079003a00ec2408bf30f42046a240c01906ce325c23a8cdf0842222470a83f517ca3fa41ae841504b206a400583211e0208bc01082e081630bec00e899105f600ec00c84810162043a240c4750fd90bee8e5803b003210dc17d822b9e0208ac67d42fb85f612044398205117d120621b8329a2b242440ef42fb886e04d409790350016))) (q (q (ReplayFast.packedGroup 6 0x44842cd90110e721cd4318898b0df631143048607044615a432440e5803a043c00c849d0942479c1e98ceb088e039452c8a5d0b32300c19d8c5f03d223b400b859b0c1e25a40b540e58e72004480887350df6290c304860724260f5a069c01d0032004410786790f0a029e043840d00ee46644fc89fb184a320c62f81cf05b2052489088470b36005c07e892a811311d40b8842f1c95006600885c1118a2364276854b1292153c573809b09ee40e200ac54b15ce13da008c01d00320054044801b0022029c06980e501f60e1c2bd40fb8f5601e48e884d481cb022400d80d3003a1eac07240d38022034c36d80890032348c6d98a75173a158430088891e124272069c01d014e022400d80150056034c3d5841b003a034c3d580890036039600a80a7009a01e471540d3802211840448019086627441e183870861029e044801906de15ec008c4350112006c00a8019003a0fd402683870022045c053880d01f61eac33a883f151a2a5c5458a8f180632bc4ce89371452357c55980d31f7a123411d8617229e134c1fb84251f7e22bc4588453133621e4429890f195a311437a81f523d1004600c83f505ee022400d80fb0cea00743d583f5009a10d400a80190386296452e8c0318be2d2441c8617100600440b280e501a6288c1efcb3b12fd0596044801902ca1cb2008c809100a1eac00d8675038629745a4861714b62acc531899d195e1bfc1fb84251afe42244588b6b0882214c0498cad07be062443e825303920734008904a82cb0e1c0b28cdf1276053417440fb8112006407d83f5802a06c41fa80890032007425b8015003601e408284cf0866129c2358e5b18e622f43448e52899f1eac8e643f587ea12de0448015003212da21ac089003212a21fac0150112006c03c84d519062974015873887870054044801b00f200ac74143418bfe17f43508de8816703dc8e64089811202cc00c801d06821eac00a921705ed02ce0448341009a0054059801c875b07cc7a7434f86fa0fdc2088bb7137a0014141816f25850d060448b150682007400a8089009a1bfc406848b022e0c3402680150dfe006400e8bb7086e06421a0c2db01120d0458a434d83e623421a0c01d0112013400a86ff06821f7404381c305171e843ca8bcb14c62014480828a8683022402680150dfe006419fc73514b2298c601890111e2127425083b1091212145e6432189161f3a186c08717950bde2ee872c83871bfc0438736811300540e1848b003a02243d58c2e8387070c044801505ee00746ad80888387070c6a0430b885634d20e1c01d01121eac00a820d0386210c17bc0db019e2a5c0f38901202e266c0318f4c841b1eac03c8675243e082e20881e7195e24040a481cd048e46da0e1c015038606c400a8107003a02243d58843151a2a5c5458a8f03ce24045148ab31ab2052480d849d094201bc242840701e602dc05a820b0e9e20143e2823b0b2223247cf85091a5a229a105c015003a02243d58843152e240480d849d090a2a346018a23002a041c00e80890f56405c2508a1f0c62101c40484dd13ba210454b8a8b03ce28a40a485910f1a15140d141c38032005410582f709420fdc0d888330386083217bc01d18320222105c01d1a9202220e1c83306ce11d464b8be519be04cc1ae887306420b82059c7ab0c15022600a80890916041400e80b3093a326c4fa89fb04162f6c62f8843086a39ea059cd4101660054044848b020a0074311849d193627d4031806f17b6070c07940b39a820054044848b020a02cc03c8c9a81670054044848b020a007400c8623093a326c2d389f500c601bc5e28bdb01e602d40598347068224cc127880b0dfa0f844d6408981120b6e69187eb08c236cc5b685550c02221c87a88f70ccd022600e801505b601e4169808924050b6e0448015003210dc0d881d885a7041c0a48c8312b627ec54a884710861e843ca828b8ea202965938762800f0d9c21b87f31416001c5b68a552071022600e8015003202940448079010e3a0c5f987a104520b6c3de80db05160e7420282d30942073c4fb83b317dd0a2e1458489090a322c656899f1e9a09f45f7895485b72f2c41f8a9703ce24040a4824d09390b4e4bb8c251b5e27e418e856f17d61282148cc5b03d10a262168d4f05d62c1c144875884531e543d08a8317c5022600e8015014a00641148843107e1e84044897f1d1a082e067878c811300740528019002a08a442187950f4220fc21b80df10662a0c3db87bd01b6082c02e808910e604cc2a7829105b60b4c1d5828b091212145e68cad207a1282169c3651f960c2c23e83a91112383c1fa4291826620cc21b826b074a21ec2df8983050e245427e85ff11c90a2e24e8c9b13ee0a746d789a5129909ae5f8893b0616205a105c0a5003a005400c8229108620fc3d0879515061edc21b80df05ee09ac1058133069e002c173828b0ff1082e00c82f7106610dc105887b02e20b4c2df854f05210b4e1d28983122a239436285ff0d6e13f411883c321d1082e17b8833086e082c148c291001509ae41f87bd054a0b9c135831d16d22b4c0f44291886e05bc148836505ce3f2c76a828b04621d6478084f513090a4658382d3099d082e003854f0522337c1a683a90416032a17bc833086e3b2417482eb160e1d641449075026610dc1748b071d92) (ReplayFast.packedGroup 6 0x2840448015000e023403540d981120054003806b011a348c6d990910d7a1804443890f11ae06940d483a8811b021c39c8c0101b229644a081bd059101ae044801d000e005406c805f00d604244068011011a02d405b810f0906048454b8a8b126e24045148345094216442c987a30c661e048284121800e304400e410f9032127206cc087202503366bc80b982421642046c087044203ca044c08d011202e4050cd2308c2028484888f50449022604480251e023c941d4408d80221a6404680b91a4636cc84886bd0c02221c2bb890e817302e400a8007003a203463786f70df6004406c80cd093a30044fb8a4318063f52066c4870906250420183e511f60f5c16f8d91180902e600e8007002a042440680b9090e120c4a08bcd075e0b245d640b99936003c0668011093a326c4fa922717b612f2046c0250117325c3854025884608aa00ac007002a480c0128061810e2af2012c025003a001c00a8105091635bc64d80cf13f6036c62f808b05be0184495408b802a0044535810f0171009600885c1011a40e438e872309da38c200ac0110b8242ec00a808b004a037c7804015802a07f40a8c0871ba5022e00a800702a2022c043840d00ee466436489f913f627f46128c83186607344e981490e6e00e431b8971032d022e0a880110b82022c39489d1003a193441387f90a9a388492f41518e520236008903909da20b471691c6802b009400a8f0101be1ca416a9038802b1ca416a8011011a00742e0800720720e540a8808718d200442e0808d0e520b5481c81510b5200547278db8802b004400a42d5802213b441685a883fb004434c81fc804b004434084eb00490a7600885d9013e45fa12ec9470722004404f85d90d322f0488341fd802240e427680248117004409b808b09de252454984a282a30044003869914d610dc6888bc105d237e444c408d802202345234143810e3eca07fc43313d103e644284f8800f001c069c01113b5005e25291ed0dc211a4573888921422432003c007002e00661ba80110bb205647e18150802f00640d88007003600ac00b8738814709b442f401780220064003801b0056007400b80d300ee3a0c2e08a6314ba079c62f80db029220fc42180f7053a200c58487b715da17f434684bf14ce028c29a40d381a6001c1b784330032006c0158e8300ba288456c40d3800e034c219801b00561cdc4198fc10dea1782069c01d0022001c1b7843310d2006c00c8a5d18be20fc4018fc11a0232440d5888919c1005e00c8007003600ac00880d300ee3a0c00b87371066299200bc0070036034c03b846f06d200640158a6303ce32bc0a480f901fe03cc00b81cf07ee1292069c00706d2006400d802b086647bc0fe8ad900ba3a0a003c0190022001c02685d901a6070c531890123321cb2069c01d000e013400c80110d3209740a187eb08c236cc06941438dfe1cd46378a5d100a317c0a1425d8022027434c85d91f9221fa003c0190362001c00e801904ba070c53181e705aa0bb416d42d5800e0064043825d1d0601dc02e836720ce0f9c17f8463176238541e282c585aa0d7212ec007010e006412e9199081a01dc4fc89fb13fa30946418a6084bb0974003801110660b1437a85a909d63c0400a8f96858b007400c8007010e004439b8bcb17fa298c3ba8901014a29f454487b50e9a204a12ec007010e0064008825d00ee20cc5328c8701ee00442e08a372071097624081fd802217043f9882720720f142768a5f0d9d001e00382da81a72db42bb891121ea15543954007800e006406986ff003a07f4162873483fb006406986ff067d001e00c80d3000e1bfc00e8c6f0dfe272400e86ff035e024c6049120835f133424e91e72029034e00c81b101a5043e00885c10d3210dc6f181eb236a13ac27781ae81a720cc008869901a613ac2b68f010a422522069c0110b82385c12e40b98022170453589490ada378a00cc019002217543498e788033006400d802b003a31a405c40198172200c00e8011003217645b684c1107e443c54a80871871006600e80d30172200c00c80110676037c087820f03fa20fc54b89010942479c24e83f9088633aa069ce15017302e4069837501c9034e069801d0172069c00d802b05ee0062162ca6314ba079c62f8f29058902e606980b9010e0cec61d8129002217648cc86f28677021c00e8019021e0bde5d282ed810e033c16c80db167603ee5f9873914b229746018c5f11e220fc3ae897e8173034c00880b901be03ea154c01101be05ae094887e8173004434c80d3003200740b5810f041e0e640fe82ed20ae2fc4097809b001605bc05c90da83fb07f479489551906256c6d789fb152a0aa20fec2c5151a2a5c601890123ce128424e83f903fa33aa162d121108e166a154c31d09420b14421420f8d3229ac21b8b2f22b24244482416b802203ee2ec809d02520552069c01d0032034c00d802b06d2039407d873914c629740f38c5f02d610cc8f7900919920d720b5c8471b62448416c869b168503ee1b4801b246611bc1fb8433176a01dc2a340e58022177a069c0d301ee04d409781290016039407d816580ee0524614919881f700441b390390d9e1afa072c0e5041d034e06980e5010e1ce4531890123321e12072c10f003a006415480e513ee27ec4fe898f1806317c61981e91b62)) (q (ReplayFast.packedGroup 6 0x3cc37a8134825f04bc1014183965e24120bbc707040e0bea097c081003a003c00d801114d6001c32a86590cca04bc37a86f7188a024c9148a971202037c09acb2f14d22412097c655001e037c079c01b002229ac59780f3025e04d474b903481e706a47f3907b2121020600885c1002a2362029c40f1239003e0078053055a006a007c01d000e003c40180b5053a003c401801d000e020405ac7ad0167103c89e4081803a003c40180b301021bfc0c18d688103003c059801d00a6200c0bb808080a73854007c0b3016a1bfc00e800700a6006c0158c0d001d03367558224801f014c00783810022176404f815a80a702cc05a86ff001e014c00e8007019a021c2088c37091630341b580110bb2027c925811f132614ba066c0b50166007400380f30f5a103c306800f019903ce00780110bb202748bf40b5801e09e405a800f0166007400380f30f5a068440687d88343003c00885d906d604a40ab8bf106021712079c0110bb23cd205ac011001e1764029809d1d86441a007c0b3003a001c00880b514ca041c00787ad1a12006c0c1921e801f004405a8a650342007400380b3038629746b68a6303ce021c0e9837b020e34140d882d9001e03cc05b8593101a47bc78f8425167d068605a801114ca006c0d081d38e6e060c53141a1802229ac02980070caa35dc2b98530830700740598007120202f439a8a5d18be068442387930f3e1d4205ed01b04562c9c47d40b58166007400380b50f5a02f440681091af23b5c54b807703c102f600e80b5000e1eb40e9921f00ee001c209801d0f5a079c60b890102920b3c07b8293030624ea05ac0b5017a0ab6059801d04bb203440f42358822359a0d1c80d061905de0038411016605d400e40bd86ce004481c8b0706ba10541918df6816b02cc00e8177101a020605a80811ad102d600e80b3101a08d46b48007003a02d43cf879301660424406801103ce24dc0a48439016e489c01a83450dca1f0c92c80bc81030074406801b000e004448090250212079c49b8081029102d60598109003a203400d800700221e1c6bc8a97151624dc4808a29204a003c04082350b2a1a9405b9227006a0d1437287c3017a3cdc0d14081801e00dc9138081016a250c1a289a919fd05de0088a6b06ce40e405ccb0705d2378420f887480a702cc00e8007002213640bb853700a609742ec80b90dfe0ab46948a5d1ada16342c7880d01ee0dac0ab82c30b890ab60598007003a1eb400d840f0c1a033600885d912cd02e612e8007003a014c3d681770a6e136405980b9019a20344208a971202466413cc38101c9033612e836b01c902e600885d9000e00743d680b3013a04640aa880d01ee02e442040c3901a0424066405382ee004412e85d9013e0df492580530186002c1418d8d207109760bb853709b202cc11a87e120721e2c3c78faf174d08d600e80b3101a042411a85908457101c25042259432220a0bbc007003a05dc110d1f3152a30cc2e181d283fb47cc54b81e19202252c00d41d3800e187c00d41a99e021b8c5804183a3320da20bbc007002205dc3f0903909e21e3c27981830d9e002c5b3832709860a0c01685790bb607820c1d0390f1e02cc00e8183010e06a20c1c01101660074535832707ee060c383417781660074008852302ee021c81c878b0f1e13cc0e9800b05060b941b3880d1a562f2a0e9c087016600740d4cbfb032f0c040af41778022147429185d90166007481c878f09e60c9c1fb87070306002c141802d05ca05bc0bb81d306ce06c4848814104d1060e00d830502be05d640685aa82bf0d9c1ae40d3883e325a059d1cf000e007406987ad009a00440c1854b02ea057c5548077032e1ca4059856a832f034c003801102be013432a801d0f5a29945fe415f830605d42a7854b0a9a001c00e80d30f5a013400885c1032e14b402e809b010e47345fe80f702bd065e00885c1097e130c260860100161d6439188910b7a013c3294183800e007406987ad00223d148e3417580224712069d1cf0022060c069854f02ea0052069c0110b82471c38e872317d2034a02dc64500161d64156805a8307004481c84ed0b8201ac71783cc82eb1b3c8e281218022170400385a91a1e1c8c34f40d98e3a1c8c78080d383061802035c0110b8215342a786cf16cd005600885c12189001e00889db00d601340038015003a203400d802b17c501ae00a801d000e034c0358543002a118421988ff094d034e03580df002a001c008801d1c9a0e4c21984a71cc211ac3468e5e80d7001c00a801b005601ac0828a53095101ae00e8015003600ac003806b0e72297462f80d30a0220fa069c01508660dec524903880d7005400e8007003611bc25384a9083a01dc020870d152e03dc57b4015802a01ac58a408d95ce22cc89f406b80d6021c00e8007002a2fec026406b803a001c00a804d101a0c8400a802900221764003825d003900560038011002a01ac04689db0143122c37f808703863a0c61b8a63037226740bc408d80d606c40358015011a001c265801c811b00442ea817480d70234069806b01be09e2046c0d300d60074003801502122034008883f152e079c48082ed0292128406f869900ba0fdc8ac861503d607b48488207033a06649518f010c0205047d485510d8d022645d842d10ee4924801406b81b2) (ReplayFast.packedGroup 6 0x5d63578121843208fc0ba82871cde1b7c090807523810a1e0ba823f00b60a1c146c483090e001c12089fb0942048c5e6828d243509061208006851b001c151895b152a196c421407580ea2e32143c17500b609e6003849d13f609066418c5f092215d211fc17500b6158c00381751322038c0d04225800e24040f384911fbd088610387068433038400342038dbe1d1a0f1c07919e905d600381750a92038c1534175800e038c0ba41db8e361c1c1038d9f181648c40ed91c083c3001c25984b10fe9074e0cd8c97081506a6140870882eb001c0708175034305fc383818d851a05fc64b83a908160acc72a417f88c60aaa0bac17500b505f63ff8e9c82eb104403c835f054d05ae1b0813b04cd04f666f8b8c826b081c896822c825f001c481891311ae234c47988891d6a1e5c3fd83a90c3221aa090c00701b61b7c73782090bda2dd488e40df850e1f5a06dc6df0465016e00380e300b50206071800680b7016c0408ca9160e037c0d3836701b6048206fc28101bd04865d882e308ca2c744c8870681b702046548b071732016c1b383250646200417187ab02422db406d40df850a0a0c78b80d996da2f92040c05b0102001c1b380d924c60a14594842505c6337c1ab80de81b30d9c7f480d917e20d7478b8cdf0506037e3708bb081b3001c1b3830106060bfc1928df10646002c3fb842519be1dac1758def07510206003805b06ce03644019263107e0a1454b8a8f03ce32bc4808d5f156602045d882ff06ae0b8c172880107ee1c1c02e87ab0cea3dd406880dd01c201fc06f4081800e0d9c534808105c50366003805b06ce0364097813517ca0a042168bb10ffe0bac17183010fee0a9455f886a826b0d9c78b828317620d54400412f800e016c06c83670f56036c1408bb10ffe0c043fb876b02420bac17183cf054a2afa090c00707561eac4218a8f1abe2a5c65781e707ee10ac03c86751eea034406e80e101bf073c6a68b4c81b7016c1b38be501ee3c5c1418bb105fe0d541d48dfd23990366192800706ce0d74040ccdf01c2325a035cb290849016e4e5800706ce45ec4228b07010201ac8bd884500b602ac4e3927b0c01033e003867509662dac49789b080d7001c8bd8b07108a0d9c03580818bd604ec49d406b800e45ec583884500b60d9c0558e6b00d6360469e80e1046d01ae8bd8b0706ce21d468c828305c60fb4489405b86ce45ec42291a3160e0c8c1ae404d85260d9200ecb6d1226244446f88e30eb2224c1d44011908632b43c9879f0c61001e008800713b500161338005219d003e8d2815d094227e411f8e5c800f00740078221000d00660438bf2802b057449e400f80b60074007804d0dfe00544068019003600ac5e54019809a00744068320802b003c02d8015000e013437f91010031005600783710022078a007c05b001e005437f812f01be033a00ac01500b603640d88011010205ac2a7806b0d9e04d4008854f0d9e01ac260851f104e0482040c087002200745f1880301b6016c00780110b82007404085a90b7613ac2778f01027a15e405f84bf098218043fc87c90d8d036602d801500362af402d801501b2006a0b5c0810fde0b546d640d9800e199432c801d1ade27ec4fe8c5f1866491200ac05b002a036437f812e81b3016c00a81b11066004406c80db8a9e01ac36781210a3e04d200ac05b0362016c00a86ff019f1cd402d81070dfe006c00e800f000e00445318a5d03ce26746b68c5f019e052491480db244e00dc01992670b2a163c128848512fe1ab4677820081e7298c52e890118be039680b922902f9005602d81b1002a0366008883301023e5c2d484eb1e01020600885c101b1016e040800700b60394208804d003a05d407940e5870e0392079c0f300b7003c06f805a825f00740078087000e34a45fe8bcb14c61e4c3cf880503ce2d0c06d80cf05b22cea02dc05b010200740078087000e2fcc39c879f14c629740f38c5f01b6033c16c83df107d02661528b0709fd016e00885c1025e016c04c86cf0a4e29b42a787251419016e040805b026b00442e08f0b1e0204d202dc0110b82020400384bf0986130428f8ff70d3e29b437785b700b504d600885c10af215342a78134825f04bc00885c1001e01ac0b580990d9e29b43928f01141a090453f416b802217045828bc10a6a14cc0058a6d097e13ac1028ff71e020c44300412f81020044097854d0a9e01ac0b586cf026905ae00884bf0982147c7fb882b0b5104d600885c1000e3c2c297869f09da13bc30c875900161dbc016412f8022170446c408181020074097804d101a00442ec8a6b220e055426180f7026a05ac785821882d70044261801d009a20342ec85790a6e20fc545903f0a5d04d600884c30bb2310c003412f81020074097880d17c604bc040801d101a006c0038135114a16aa09ac00f019e036c00386650cb2042400e880d003600443c38d79244e2a5c5458037120228a47ef85950dee28ea097c00f01be1ca400a80110b8204bc12088271e2a3c02097c0110b8216a42dd84eb14da3c04908408181020aa4007408181e602040978c3b026904be0088683031a2aa2079c01102d50206003801d025e1e7c040800f0caa196433280df003a03cc09a86f713f605fc622412f8406003c00e812f10822a5c480865501be04d60088a6b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x82413341ad8bfe06b2223c3610a6613ac8d44431962e1ae435b826718162494027c04f1a8d014e10c805286872604660433993020dfc3f4405389da014c4c08881011602044c08cc116e2104449889fe81171a547288efa80a70204029919100a6003c04586ff0e6a298c52d8caf12022acc4a5917b0ee60c8c02e8a6b0d9e364c20880af01ba245a191d17b160e208c8d1832302bd022e029836d1046022c7f4917b160e12d2045c053081e0db4411800f22f61dcc1a180dd0116021c03b82d90e7205242328a6314b603dc4d28c17156624ec27d8e9b05261c52045c08b0137025c04d8f170671022e045909102e61a3c28481e5192e096c218408b9226140c449808a8687003c4aa8c831806297439c901120ba1cd432c8c450dea281448888c7088e23a442782fa80a7003c0ff8053020a122c51f8c9513f627f437f8c831866172c39c8343073245f46bb405380a6172c62b8729099229b48ca917a8a13066c4c68cb080a7003c0ff810900a614246a88c95093e29ac37d89f513f627f45ed8c831866052439c84fd20b6034406e8655138224ac261803508824792284c00f03fe121c24184a113ee27f46018c330e72404432c8ea88a07244448986b70f160c94554861b0a61014e0848053192a127c8d986fb0dee27ec3328c830a05014e08484870906014c6418399195a214c5ea894a8a070e6462244f794da09a48ad8ff889871c1c30a40df887a037a1d5c0870399037e1b980de85770b6c154400f9b2e130c1d58a971202003c24e40b9820a093c26a8c9900660344913400f8986003c05c83ab152e240454a8c330432122c0408dbb097a0aea1d5c0b9001e130c10c924109ee354428189fd186613f428083aa8a07130c27b849c8a0348fc39c8665247a28ea27bc0b9001e130c10c848b18fa30441d5c081057711ec437809b066208dc3698d871552051e0ce81e481730864261800f0172020427b8147152e24044a582ba828f051c1d589fd186612cc27ed0111e0e1ce211ac235152d13de00780871ac2130a1d5d1f3057711ec1d58a6b09420fdc0f682bb03050eae3478aa9049a08247538f1686170e6c249424da12245520a3c7290276455456e8fe681730374007830b13fa30cc05c9141068502e618589fb18be003c0a38081049a052402e91f301710c2e26180dd0616450480b430b8986003c0a38081049a052402e894b01730d9c05c830b07550936641895b14ba2a5412644b3908620fc3cf897e817320cc05c424da28609321d5cb9906ce2db490c8be5027e32a45838414849b20cc8f980b994d60d9c05c8ca884170d7417f8706828f003c2618411010e30f404080d1010e0eac0a3824d0416298c39b43ab890a122427984f7029243cc5cc89dd16da0eac5f284b309eb1bfc88044b386ce3da4099800b19520a0c58389aa801f086400786df010211ec06d8209162e4702007c00f04321b7c26184f505cf122c8db89fb1906317c26a80d121e64902007c2190dbe130c173800f096613d427bc7ad00ee4732173c2190dbe0b9c27ac695075e1d140b98f7e85cf0864261800f01020d9c5cc8b6d0dbe12cc27a814900ba32a43ef8b0714961e4459f8d4f05ce10f2007c6df0e361d1432a8695162e104400744b381ee041c8eb87170b9216ec259874089eb130c279c41118fd05ae2e4836102d643b43a044f18f4e4382261c219098613b60408e948987130c267801b20d2133c3d684c3003601dc10c8787199d13a6619834289c3041464444cf810212a2261c219098311cc04091c2897f0e9421d44bd8e721cd432c86650dee403a1f2c5cb09921f5c3f184ed07c912de3c9879f168512d620a800b050611a2259c81d162d0b9e1f6889313720b9a008cf53002112c6641895b13f62a54072430b8ab20c2a251c47723b91246140855905c911ae3a486cb162d11a620a8df6800f168400341318262001a091c123000d0cae195800683ff07fc00342398472001a232c88d000d118644a8006878f0f1c003426384c6001a223c53f000d0c4e189800684bf097c00342b18562001a221cc51000d014602880068873451400344359b7a001a218c6b3000d10ae28180068837498c003440b89d2001a1fad29d000d0f966e3800687a7467c00343cd9af6001a1e2cdcb000d0f0e77f8006875f390c00343999f2a001a1cacf77000d0e4e2af800686f737ac003436f8be2001a1a2c5ed000d0cfe2f48006867717ac00343278ab6001a192c6e9000d0c463788006861b2f8400343038ff6001a17dc849000d0bde4cb800685db159400342df8962001a16dc539000d035e06b800681ab035400342d58a82001a164c53d000d03460688006856712cc00342ad8a76001a074c0e9000d039e073800681bb037400342ab896a001a075c0eb000d0aa62b38006854b2be400342a396f6001a14ec26704d244e40cd90d4851b2c1c8bd412186f611c480440e3a336001a070c00709c2016e00380e100b60484071824114ba0a8c1468739010e0a72146c28d04f10a8e3d58225243d0a7621b82a282eb27f46198739010e0a72071c05b02ea048411f8483090e001c06880dd01c609cc5b989dd195a07fc3c690ad19010a8e01285d7050f2e346c3870a82eb05d4143812100b612744fe8c33053b001c21b80e30e72195450e42878242016c11fc2251fd9) (q (ReplayFast.packedGroup 6 0x25c0038109101a20fc54b81e7126e24040a48035014e01749138699086e0094261802f22b240d464b870b040e0c148c18324800f00dc04480970432003c2958007014e1a6421b8a6b02ed029e19584a0800f00dc04480970136041424580dd01a2003c81b8a3f02622f341ea8d0d100e001c0f380a7244e0522003ca9715ae289c32388430e421d7c00382a903ba23a2053c10504320204068899d126e499c05c91e50df22624100409b810e0cac382409784320204007846f0866129a044c00f006e086404080dd01a21a4c07f8ccf101a20fc54b81e7126e240401a871b0e8a1b649188887011231ca01ac10909162f2481b8349093e00d409883d50fe100de10c8081001e00dc04b80bf150e05ec0538699026a026c8ac81ed237a09320bdc107228606bc53140bf812e00dc10c808101a2003c34980bf00da1c6c0bd87452462221c60e8bbb18e501b60838181035e2a5c890883f12fe01b40ec83f7190106be0f38901035d06060838164817f0da47264097806e086406e80d1001e20cc05f80c10302025c2068077010e1ce42148c888303003c01b8833043202fc06080dd01f6083c18381af12aa320c4ad8b5714ba2a540c041af873206ba183d141035d0b5e5ec8c73110a33da107c9f713f627f45ab8c5f18660606890883f108648f439c87350eea18ac5418a430f76181415440fb881a01dc0438c3d19121ce412383d281830864040801b08de0da403b89d6817f1a4c38b85c90e822c0c91840378432020400780c1030202fc10780870e72298c0f3803701f502fe0078081043206040608367020e1bfc8a18d3f14c6297402e890118be123c41f886905d20bac4018cdf160e0a141408283192e1d645f283e70016238405f830683030d9c419848110d20602060c00f04321a4c06091c10db248c44438c1d11760e9472940c1810208640078693199e0d9c08382d713f6320c62f8149107e017440180c1058b0d9c2108b1d192e0bfc1628bb085af020410c800f0d26333c2348367096201743678bc90602256c54a883f100629a46398889192e2ec416b815e8963020410c800f0d26333c1b3848f01832f6463988870181123e534846986ce11bc8044135884612b464b813488532c8c01c83d394c632bc1d5417b8d26026c0bf84ad02f506061b380530d9e002c0d88283085a11a40b58be4800b0864040846f0036129c2148bb5040e0f4c11686d90e7600140c0445d888e115422e44478d3215da1e5cd870e3a18044328acb120e4aea046c08d05cf0f2c3698d8715ce221c39382e6811b2e34233842111121e5c1ca848f01190f2e4908afd120621948484395a22a3ad445e42d985b21b4c6c38ae7110e1c8c173cb950f2d0b6641982a59a020a942ab8b8c854b248457e906f120508d636f87451efe219456584b883fb1a4c38b85c90e821c7c36584eb110e474c41381bb11a60a92036c06d197d03f607e82c90b1d06c62e3836713bd06a61b3855912c1065e4c08e6e831b0dcc3fe417ba2b207b473591bd22a903065b780c11459025e394813b09ee025c0ef4177866207b20a3c775204104062e48a6b20fe111a07cc82301f245ea061c8011625030631083ca817b10647db40538266067a007c0c10432014c007810118fa0b9c061808106ce02f4279814701ee04cc09c814900160a0c4d5816b86ce337c1aa8c971761051e38b85c906ce20cc2dd85bd17ca13ac27783a5050211d4918855d176208c4180817b0015040604080c30952086404080bd0186051c0bb8197029203dc28e810102d60d9c08d886f03520e52080c17700a6065c0a4810108ca49f40c64197817a051c2e48729001e0864068805300ba43cc0c689fb18be490409d84b5088d06366dd800e82ef13cc007414798fa003a09fc6b9162d039677886ff184502f605e80c18186133a05ec00f0822014c05e8235001d02f62598c7f006f0b64232400f828e030c00785210432172483f400f828e014c00d80c314d6003c08380f3096203940a491430362034406e8695165e489c01780370066060c0608843151a2a5c5ab8c03133a240405e8a0903fa23c4427885109760aec2fc40c1810206c43c9879f0ea202f44fd8c5f107e200c4068be506ce04fc05f80c1032e337c5838c9707522ec422d828511c21d620a3c0c314d605dc29086950b9208641b08331028e46a20bbc219018614840bb83f7010206320bbc053003616ac2908695018629ac029880d0432130c79281768a431484029801b001e2fcc39c8a5914c6300c48088f111421282290c053001e006c2908843151a2a5c601890111e2228c25045218036229444f8c5483fb2b240c185f70e06165412b8809090a42cc3a84183900a0ab42c840e5946228a44808a8b01c905de9188a6b0e3605dc0c140c3801e014c3d68843152e2a3c6578c17156607f4209807705a20b3c06190051d3622c4428803f81a20374040821904fe267c4d2887101e200fc0b681ca8a3b0d842e48725235243b428e40c383fa030c043851f8432333a273c85304fd07f60fe80528187147c0408219150e020406e80d100a6003c3d68843152e305c28f801b082601dc1688a8f15661b0419b84651256269450780c3200a3a6c13f40c380a619b4330843909ce030a28fc9d500a514762dd91b917a114463678af489db1a5490a44b5962e) (ReplayFast.packedGroup 6 0x2fc01f821900c601bc207800500f61c6c64080f703a609a2060c2ed0a2d02fe01f8219002a1c6c411891306c601041048207002a1f6c4728b7281130db473e406f802a3a62031c03f009f0384002403f807e0014031807b09aa320c4fd8f9b009d018e01f8015000a018c11f82c080c7020400a82a7009e2dcc044821901ba034401f848b020a0014112849d146227dc4fa89fb178a2f6c64190e31792266c495897100c602fc4998179032a08ec037881108920a7a05fc7010e0617e415181950cd2482c308406387360e7c0314089807e122c08281e30009018e01f848b0432020406e80d1020a001403180890f1a266c4fa89c113ba261c5e28bdb23ca0f840bc824f0e020802045c01b0dea1c4c7bf893302e607bc937403f800a00fc00d80dd011601ec20780bf094232044fe914109d102fe01f801b0116103c002807b0432005491781071901022e00a803f10460204045407790460db48bd8b07064601dc43940b983c2146a04bc0af141501be002806f00c617dc26d80fd19710256411808b86e60c8c04a828d1a3101de0998d1a807f0054040807716e6005416084110432037406880050cea01e42e18a6314b632bc4808ab31702245c3cc803e80ef0054040836d009e001403c84f3179239f202fc377104612ac2698c9108de0fb41f48bed121a1f5476f405b86e613443eb831901bd013e00a82c0807f001433a8079184a2acc0e688b10312214c645895f00bd005601f8081043211ec04b805b0116013c36f80db002a08dc26b8205040e05bc0b883971c220c5c3aa828f0ffd005604b80050cea016c03d8219007e1b7c00a83ae80b7025c002805b00ee029e245827881432e644134077800a00fc04b805b00ee3524040821917322db400286df075e3b6c0b78171068a2f9490c8eca812f006c04b84cf20d2086401f808108f6028425384cf0036001436f80db0e360ebc7d291c104120efc1a28619087e18041f5927315b5028600d84cf0826025c002867500f2086406e80d10f56135419a8957133630944da8d5f12ca073c1688f6d07662b8204bc219007e1302046c71b21ba0d8c4898b91034a194430040438e3609a414e819d2272226c46a8958807f00143d5808b011a210c54b8a8f182e357c55980dd0102016c03d840f059e0b4401f8337142e0a5c23289a5155a3f5c32e88831152213c273403f811a013c10c8081011600fc0e980050f56210c5478ab300b6103c8448a97182e01ec16882cf01ba03446af8a8b14522a346018b570e361f942138269068a03dc8d4862900860acc04b8eb104fd025e002899f134e21c426f829b03061d42021c0050a2e0aa40218438807f00143d5808d10862a3c559808b00b6103c8448a97182e01ec16882cf195e19d4067807f007d023604580050f56006c03c867501c2104c5e180cf152e2a3c6578c1715660b3c1689005211200fa045c0050f5601dc00d8843152e240406880dd243a022600280631336405a03bc0050f5601e41068219010211bc8e68105238501b64298cac80bf001433a8079184a357c55981cf056242240b6404f9a920012020c267009e302a01ac6df15fa218c43283031efe1f1c774890a80572bf44328f7f1205003e7338912800f09446638256800b02040028b7304320204002847b001e001c34c8447173200d401b802b004a0104143870b044e367a015c80d0036122c01540378376209c6c383cb20e63ba457e4035801e0014003808108b900ae0158d68800f001c10c8081000a11ec0078035006e017c0368165021216e2036c4a7083a2ed413a8f1c80bf021c5d29168806f00d400380050432003c34986df03fa47044068570806b001400780070432020401a8087006e069c0b2805f14c635a439b86f50b160b7202fd053034d00de04380771d0620cc07d80c0806b11ec34986df17521154017c8db111500ae5e3801a800f003c10c8081000a11ec17380070d3210dc6d24007800e021c007808104320014090802b014200bc1ca886310ce209c44b8d87054900be1fb87048057001c0408005043211ec5cc800f16da0b6404682c524a606cc1ca4007801e020410c800508f61b7c3498921170632a443288851efe243a002c21901020374068800f000a1c441398007021200bc0ff8035005600dc0128c970e1601040b98171044e0c941d481f711c6423c18f845a806f1bfc2458c94806b0014071402f805e001c0028081001e08644c081971d323344045402f800a02040078711000e0424139821901ba034419c838903fe00ac34c8437143900ae04387391912298c02f8901133640dc24f84871959001e0028081001e230c003869901f1001e0078081000a208c8bd8885031a230c1a1871100ee021c1e08e830d1a42444894005843202040078037000e00140158397005e00d40128c970e160104198816f02e605c41138e1121220c941d48267060a423c0a04041845a08241028207095a446201ac037000a0864003802b005e003c08281af14c62b5c91e87350e721bf47ea8a42805f021c61d80a68057006c020802b1a410016003803704320204068800f0d26001428f8109101a01b441f888123822a5c91881e71f62074c6cf8b79040e148c2568614800b003c00380370432006c0208ccf152e079c8b480051101001e01b821901020374068800f0112))) (q (q (ReplayFast.packedGroup 6 0x1439641fd800a3e620fbc0051d65079e0028eb683c7001479641dd800a3cd2093c005024d0496002812483af001469b412b800a04aa0ddc00519f1020e00280828367001424a41b1800a0df20d7c00506d5069e0028386810b0014042409d800a027204fc005013d052e002814a832f0014627418d800a17420c0c0050bc505fe00285cc82fb00142f3417b800a20da0bbc0050ba50536002814c82eb00145d94167800a059a0b8c0051a8905ae002894682cb00145aa415b800a2eda0acc005173d055e002837082ab00141c54153800a05520a7c00502b105260028380828b001441a4141800a0de209dc005070904e6002838c826f00145964135800a3472099c00515d104b60028374825300140964123800a04a2090c0051995047e0028bce823b001408f4109800a0472083c005029d023e002808e820b00140a940ff800a055a07ec00502b503ee002836b02a620d4141816b0b6103e616f866b0a35038e039806716750386002809d1c01037e002900681bb08b4103817c81b700142f1888081a310440438c3681172ec411682370d9a0872040c0050ba23b4a03dc00506d60052027c12322dd00fe00283811d1100de06a8b3a8047001409685d102b1005600285e31f89003e00285e31d710016040804f000a01ec011800f021205244ad8a951e862dcc007804f000a008c045803f00f604240a4895b152a3d0c00a80dd194e320c52e89fb206e07fc75e849f090e2772007c0dd001e005410c8025192e034406d8b99006d036e10c80dd001e00540128c9701a20cc4045822d046e08241028207064a12b41d4886d0e860f3c0cc8ae481a3003c06e8015214e17bc104918e8047022c002802306763304011804f000a1ebc045824901b62fcc0f38a8d152a195c3318d5916ae30cc11c80d120220a8a011c0dd001e005409d821917be037c64b87290fca13dc12681df1fce075c011886d079d037e00780dd002a066c21190930e850376027803f0116360c00240a7874a3a4a045c081001e005404580a681570b2459d408b81560054045803f009e001403d800f081a086473785cf02123ec44ab8c250e3603748e09231110e31cc5dd8c1d16e5037600780150caa2dd40e681851cb902ae00a808b001e1f6c38d88230fce28cc489408b801e005404580a78d2e08640e9809b004a05fc1d4409b885e3952045c03f009e03bc002404f801e013a044c48700f3309c656400f8102003a03bcb89117a31cc70c8bdd0c7e23cc48540639aa6208c48688d711aa429c25c402189a21f5c3f18b0712b900765ba90a4801f00845b9801d004201dc01f800500f6018c32a8087001e07fc7e7400f802a00141b687e906760db43f48823014e10bc256842322f60bfc27d859d001d018e06e801d007e01dc002807b0e72018c644401d80422dcc0448219003a005434b8077000a01ec03c8bc912a62f140ec842f095a118c04587450db247fc91840898112026a053d19d18e5026e010801506da208c34b917b110a271c45d8c73122612b47bf82ff0156189482b908c811300845b9801d807e01dc6688021002a0db43f4803f00ee1034002807b00f22f244ab8c2507821f9c5ba8e07161e1cfc10c801d02ba11d411b4079804201dc01f800500f60224082848b043248bc2068cd280c7018c5314077804200141bf8077014e005403c843700ee008434b8a1d013501e603b802106fe001403c80a786761fa203cc00500f201dc0838021007e026c24580a701be0fdc66940df802a00848bd888518e6381c48940a786fe3f8a04dc015000a208c8bd8323110a271c5838d9880ef008400a803f054e026c5b9807703fe05d451f409b802a0084153803f010e08645b9873914c6240404d81ff147d026e1bf917b09022c1c27282e2806f15dc01b402181ba008400287af00f600fc06d91cd152e018e48083068043008404d80df0dfe041c8a180a71a7e29740318d1281bf3a14002409b8432005404d80df014f00fc053800481bf10dc1b3883b027204cc0058873050605ac170409b800a00841b78079010e026c2708219002a001441984810fbe2e6416b8759079a221470c409b8042021c0028079007e086400a809b17e620cc240822919121edc07b80df17c9008610c801501c2008401f800500f20b4a010c01504320084070c43703b100860028079007e11b410c8015090220cc1b387171ed2087c48980531a0222240d8800b061248c464b80210461037e1b38219002a001423a8aeb05120cb459b814500423da400540db9786001205fc57f0a2d02c605285f8812f1a5c6ce903305f1018e00a8437012e018a037c36705c61d845d8406386ce001402e878d05d60ba473d8285160e3dea01fc08104323a54002801b00c6021c39c8a5d18be2f0c10c803f000a006c03180870e72297400a82410161018e0028015007e3a241c1821908de39bc1a283611cde006c2538063176a04dc2cf81b51a8e4a1a031c4a71c1a447a01fc06308de29ec254803f00c600547268383003600143d7916912ae26d43608079066e256c54a8d5f107a35e440380d101ba47c4205865f00a1018e00d84a9007e45a44ad8a95002a230c00285b506a500fe7988015810201bc03180051b9a020401f8219002a02fc031806f081e001403d835f019f1c6c2e78c571cda1d1c7099230817f) (ReplayFast.packedGroup 6 0x20e45478d5f151628a454b8901151a300c53b822b1322406c80b848513ba251401888f11a5a1184089825e80631eac32e84db047600c42944005807e013c0ff818d00b200140f9815b05360db415f81250506022c06992c283e71eac41c8a9712022e045478ab32112357c5458a29195e19d430b807f0562126c244920913ba266c078810d02da092c0e44059807e1eac41c8a8b14522a5c480899d151a300c4c78fbd11e223bc4298059048a126c1fe835f03e6233411180e701aa34ec38185f286bf0a6c07b823b04be34b2122c4850912482407380d5053641244cd80f70446137c122859480b323c442987ab082219d424d8b81091203541b5404f807e0604027840f002a122c02c87e9093227dc4fa8c0317b603a40758ccf0673045c9634059807e3e24681404f8302027c02782f51656212c5ee876f0eda41c417280590a5d0bd6190803e823b027c08e82811a9e0bac07f83bb06aa2ec2050c09f03020592027c18103fd00fe027803f070e0e34262814906722ee438d80eb020e1b7c157403f809e028401f871b063603ac7268107055e1c3439f841d1ee10286050818d05ea0524096833981d6015a17ac04f1c9a03ac74440a1809e2ddc0508149025a03ac02b83391cc90286050804f16ee0bd41d2835f0e2e2b3c3a485fd0d6e12ac45b8560874b013c72680eb1e610bd602782c588660b12050c04f16ee1a4c3a48f7f0c3a186c3498e331e95013e02780a10e360e6417a84730dbe134c8e0810704ce09a411b82090c8a3a8a1ccc71b02433e941018749174619143218ad4819f060406740a1809e0284090839f00ae0bd61cc804f05e90e7e09684d2873303ac0a4437d834e15ea17ac4d3024311cc0758470819f3be436586d7162e3dfc3a4404f8142006c067871b02420c6c0be81810f5620e45468a97151e305c6af8ab30562185c027835306fa104c03e9089115e2dac8608c0f138a36d443c8883121e2a944d088c7127e278c00182f504fd0df638d801b034e0b14212841909a611442298c8f032d0d4e09682270246134c13483bb07d60ae218dc71b00360a867d287490c260a5418886010c8a190c14cc1b518390a5635c86b70082243a067c2c10142006c06781810cea1eac41c8a8f1abe2acc30b829500ae3ce4096841300fa134c6078c9107a2168c7eb82a1125a2aba14ac01b0f5619d441c8a8f1abe185c1588a8b14522a3418d8294819f028400d80cf0cea1eac41c8a8d15162a3c5148d5f0562185c14c80570637045c12f823b01aa24ac5bf82a30c2217e214cc01b019e19d405087ab10722a3c6af82b115662a2c514812d09a612ac1fb88af10f2339c14a92311e7232443a3807d07a21bd428c81d516c2168a14ac01b0cea1eac41c8a8f156604b425583f7115e21e46af861705622a2c5148a97195e2a3460188ef118e243c37a810d00062a94143807d1d564622143c0eb0951033e050837d1df2033c3d68839152e2a2c6578c1714520a1c14a80a1022e097c00d84130d823be43a486f51efe04341fa85950c06186c26c852d00ba28647958fc6852b02843d68839151e2acc00d84130caa2fa458b88af0d6e21e4485924908350a1e00d812d1dea01ea067c1a706490286067818d0e2e1d1c36f830301d60282067c18d0e2e1d1c3a482870c26006c090826f0d4217fc3148641062205d414a82c1019d0a5603e87b108260d4c2d18a8f052e0a6414a8d5f15663f5c7d18518813711e482f831b214e026a1cbc4db0cae14621c6c12d09890e2e0bb814110490e1e0c68456870b1ac4624438381ee04121c0c1e502d206ca17ac2f505aa1f121bfc18102a5008e0d7802286fb015c096801486d70dac4ee4379823e05bc0dd8304869f05ec1a74031806214621bbc1b10649079e0c681e686eb2d244bd437382223faa09ec15b02ae08fc09e82e8847f08fc15f4371830e0722164c31d01d209f2086c2c90219062e26d865f031618f21b7c477050204d40ac815709210db60b782be86d7038c776897b1692185c1588b3a823b027c0ab8369028a04741418d7d04f20fa421e4369813e055c07f4367813a0fdc207869903da05bc0dd8153020a0e440bd43618f3218c21adccdf06b50d7e00d80fd015239d40a7434f829e042412080fc821b04342c94349893203a44fc89b501ae413a1a2c4eb0a4a46a21a1c11119ad0cee106818d02a50ce63668b74866b0b4c299433182ee0554195c12b029d0a360ab8022814f048c09d80a702b20c04146835a814f048c09d80a701fe21145f240b7816e0aa2056c8fb015a2a8439e43258302027c07e431f831a14cc0a984eb0b5e46a20fbc1b103ee056407e431988ea04d2002c005069d00c60028030862f001468f4309800a193a183c0050b01031600280c4860b00149564303800a1692137c00504dd0be600287d085cf00143df4215800a085216ec005078d0b5e0028a2e85a700147fd410b800a042a162c005229d0afe00289bc854f00144e14057800a015a152c005124d00a60028028853f0014772429d800a377a14dc00525610a3e00292c0850f00144cc4279800a16c2127c00520b1092600286c2848300142e2423f800a463211cc005220d08c600290f0845300145374227800a444a112c005200104660028118843b00148774219800a345a107c005057d08360028f6083ff)) (q (ReplayFast.packedGroup 6 0x5644bc8213163a00720d2c8291eb900ae001802b02fa05543f481a181d638fa0c5c4370549059e21b869702b645647bf896a82430604349911518e63dfc44391aa80570bd401540c98f9e00fa015c003019200ac09086df03fe01d601a87451efe219448388c115962c7201acb7511aa01d401a41218006032406cc0eb005700c40678421163a128c17f88d708b600ac09a8b9d17261ae410b891a819f00c40998ca8819300fc41f8a971202128406c828d02ae00540678003007e0fdc09881d9107e2a5c48080a50ade1f3c564848513ba20fc5458a29151a300c47780c908c1036607580cf82ae00c406781ff01f605640a68301026a0d6c64b40cf80060ddc01f8029107e2a3454b8a8b1806240451488ef0942127405288c7026212145649209043e039c06a899b0193044c26f818304be2342046c223047a0712045c703031501fe4788c4b12fa3902027c0e31cf5010e558804301aa3bb2021c65f0a161da4154403185060a14140814501b1009e0e38223030e039c651400582ae04a4419805302b203fa001c00500061c6c02180268007033c01887b1007e103c0028003008605f409d81410476122c33a807d01d61b7c3a390b50dea1c5c3018117142213741224043819e022c018c1a10e36000c0aa80cf007e00144c8823b21ba041c046400580621c6c090800502fa39b40b38746800b01fc09080310e3600fc0678003000a010c1c8804f03a6469457881e5043a0e041129230800b00fc001807f1a062a5c480840f024200c438d80cf024606bc1348267030a081410480e9093200141268fe7033a066c0d986d912b20eec38540b3831a075c0d980831e1900c601f80cf000602cc0d0840f006204ec0a0848b093227dc4fa89f906262f6c61289b5156603a406b8dab022e48bc33a807d1e56245a018c031034101362dd815300ba06cc16780c90099068601f8003019e05540d08156816702cc07581b0819f069406741278302027434a8de9024e48d49004175813a06042768174834b060409081a51101072e25d82a8834b048403f803f0006252c4fb89f513f6300c5ed8c5f1a0604ec0a08ccf01d2122c19c4121807e01fc00180b3929627ec62f8d0301d604ea03fc00302aa10ac0d8404f888a05bc0dd4043881e1eac41c8a971202305c059807d01ae27148648483093100163d58839151e2acc20790891abe2a5c657867500fa01fc2d181cb0ef60f6c0b68fa71fad000e002804f0e36000c013c17d0241000e002804f0e36099401f802700861b7c10191c1031a19540018e4515e1000e3d58841151e2acc6af8a97182e10441588617163622bc001807d1b6a271416780510ef603e47eb83b514022182001c84d034a21e43d58841151628a454b89011226243c469832f0ee61d4c3c48435171a11e4812849901ae2574241800316760fac55289dd04d2220c42b885501ee18d417b41a588f644cc57e82051bea05645d88105050606ea021c03f000a013c38d82650f5621045478ab3061e010c207871b21ba08ec046814d053247043658ba3033a49c40d290b1177a12fa14cc65515e222bc46a86d0811b0a64134404381d600fc002804f0e360994187815b008606ec141808d19521e241724265830211ac114424b82b20c5a013c005009e0a7c38d812304ce009c3d58269030a00fc12582f104c90a7e38d812304d2437414cc89b033a3d9a132c40f0cea32ea125c1231322010e0ad8042848b125c4fa89f9145226d427882f684773b6c36586d71efe2d2a027c005009e05f46c5422983023be2027c031009d082e0c0869504ca08a20edc7ad1bb1013e002804f02fa04da027c325009e00fc0d0c48b0f5629da027c325000a00fc02786df061e04f605a8b8d083e04f205ac29b028a05bc11b404f864a1eac4208a971202001405a80eb02b6013a05acdbb007d013e08281450506013c22a820b05c1013e0a2828319be0d542518bb0801f04140a2828305d60b9466f843c800b001438d800f006205f43a48747009e02d40b3d2310c8a190c09fc71b053102d630983110bfe1ae435b86a11479013e38d804e8167340c5478ab31abe2a5c60b87ad081e19d403e8db50562014403f8337142e09fc5cb8fd6806302d401f40278e3606043a4813f0e8d003e002800f02fa059a007c005007e003c01880b31ab62a5c54789011abe2acc06b902501d6068424c83f70822056c01341a18342120c11d815b03b6009e9409271060a0bac91881bb004e08ba11dc7ab0cea0ac430b807f0fe106860c6832a81671c6c0c0804f8e921d1c218869480631c6c091826701d608140ac837a801f001438d803f001e1eac41c8a8d151e300c55980310342104433a88af10f22fd2018c03f000a003c3d58839152e24045468c0311de231c25083f708221c6c44d829e800b00fc0278005081e02cc0be8031091608ec24c89f713ea0c4c5ed80e91b56045c410423b816605f43f441f38cea33cc24d89f713f2039c06a8c03184a23bc77688cd18a5034e1ae890d12260bfc790408b811600fa059c03f000a013c045c7b1016500160278005011605f43f480d3022e00fc2458d6f13ee27d46018bdb145212341a3823b04be0bcc092c8f111de21448bb40d382fa2082045c03f06420016002803182fa2d1a002c04f007e0014018828c80b335d423e40318f56) (ReplayFast.packedGroup 6 0x7740fe834101521f2c1c94043805e000c004880d0046200c0c681fd02563ab438d80eb09b204ac0ee804302a60904063826680871eb405c40238006200c0c681fd1cf22ddc35a8b74801300bc38d800310060024208802301b61eac33a8d5b151e2acc45788791225008e075802f0e36048c13482670006200c01181af05862fc449d82ff07de01540d6821a80131c6c091826904ce000c401836312261b1422c88871a8e2dd430080092382086c36c402f8006200c021802f017e203438b818d1cca1d1c91886430c820f342cb890a817f04b41cf84ab08de324422f83e907da497205cc67500fa11fc6ad402f8172466405c86d5005d02e605c802f091646dc4fd8c5f017e210a069c0f101d211840b68370817f000c05c880d008600bc0c681f71322027c24591b701ae27e461289f5178a201c20884b70676290418f8153001a195458b80f716761a8c0c3825501da072205cc02f02ae264400a40a1808e013e5118092808f3ac49044043805e000c4018043008e16d41cf812d09560eec21f83a707d20fb41ae8415121a1f5418a80d308e1011e01781db008500de07380368087000c4018043060603ac0218047009e06c4124404f805e122c0274047805e010c023408d813e0592023c9910141010e0758003101a3cbc001880d0062010c023809f00eb32a45838278809f1eac0c74047932200ba021c02f0822000c40681571012010c0c0811d008e213c5118b6315ae2b44330866d132a2404559849b115212247cf888302c22a9411181f5127d011e021809f082220340ab8809100a25fc04989e1140e267c0239209093627dc4fa8b5718062f147de80e701fe12ec07b82a90b0607c2023c41110a605841b488f1028a2b5c006827b0771010e20887ab0cea2d8c427885312fe024c90481f301aa038a017c043005e000c015880d03c638fc0778180808700bc001802b101a078c71f818110122014401803f00861b7c03a4043809e300c5ab88ef0086210c54b8901014a12745648751090a0acc15d88d08087013c60188ef1b5e1e8473d89e10ea2267c05289f913f6309462f804303a2035c23080e32449010e20287a308960b2201fc157006203ec0ac814d063209aa017c03f070e03ac001880d008600fc0238693071a000c4018121177600bc46e4047808600fc001880d071a20340d7807d0f5e10344048805101a200c05c898f16ae011c2428489017e035404640bf931e1c040fa82db04461ac40b081bf119d023606c80bf143632bc0468eed02c2197c20b40bfa182078405f82a881b32ac41ba80f8808f2014404807d0f5e103424b89f513f22f1461289b51abe2ac416890c101ce035406c870103ea0b6c1118253036e011a06cc1e10ce209da05cc07d081a26cc4fb8a1314560b3c24b90c10526122449d80f7028a003406a8b610a2e0bb40f087010b1d010e01f8043070d01ce0ac82ea809f27dc54680a510861e843a84043807e000c40680d8807f000c401803f0e2e0c0c021818b2331010e0018803007e0c0c38b828d091630844638c768083260c489403f8006200c406803f008204b41cf84ab176a114c22782b4808320148cc89f713f6263c6018c5f11e223bc8908093158a2a74720822303ea0d3201fc2c501d6000c4028377007e06847bf86030082010c25089fb18be035402788428087019c039840507f606f465180d5183e266c90440419012010425089f713f227ec5ab8c03184a317c47888ef108603d442d839d008501064048805101a200c1fb840507f602e44218a8d151e300c6af88ef21820104466888f05b6263c5ab8c0304460aa4159807e8343000c1bb8809100a200c09f88430f421d44052818b959a27da09fcacd151902e6018813302ae3d5427c8bd9195a22241968d06808f110c30b82b307bd010686080f9003a078428b857f0b0e16241548a27144a26544ce8ad31ce6084201fc003101a00c40ab880316ea07fc01f82eb02b20534161403f963a22dc471890c803b430405c4003800600fc38d801d02fa39e45bb8b75052a1a5a00ec03f0006007402380410dbe48c40ce8887027d00fe001803f02fa0684064410782fa05045a340c982761fa201fc003003a1a5c02082350006007401f883f152e24045468c03008212841fb81c100061a5c014803f0e8a3dfc0b98f1320f10106001801d006b03ac014402b831a39a200ec03f0b5a000c015871b003a05f40c58e7916ee0a545ba401d80561c6c001801d031a04ac5d08266803b000c00e802901d6059a00ec02b000600740648e6f00821b7c01a91c08083000c01580c9107e2a346018041020d070691888ef118e2e72020c71b163a081c0208bf4820f000c01580c9020e253c8e041078e3639bc0e28b750cfa1cfc1048e5d055e065c08392a6819303ac00ec02b0e36000c0d8801d038203240e98421163a325c1038267042a01040dd890f0506311a0e9c1dd0e360c1c0e2c159029a35720e0c71b0382108458e84a311ae22e45ce913483831f7c0e0801d0362077417582e3010a0fc45c28c7283831c6c14282810eb229d4442890e8193000c01f802b003a07740c0871b019220fc2418487151a2a5c547898f180624046af88f111de12841d888c7195a0d8c487888500820cbc0f787b704463d5407380d50382185c4cd401d83621c6c0918267020a)))) (q (q (ReplayFast.packedGroup 6 0x20e452d8ab3082622bc5318caf00aa3a6c013804f04dd009e001877d14c632bc20980550f5a29745a4808700fa286475580511bca146200bc003001e0b040438739029200247268b4f04de005c2da82bc802f000c00780090582021c39c8b4f04de052452e8c5f14b2300c01388391006005c20e82dd1769005e0a48016804f000c72682c1010e1ce452e8c5f14c632bc0138055006e211c58440558006021c0328f46804f000c72682c1010e1ce452e8c5f14c632bc52c8c03131e0ffc20482c703a2009a028ca5d169201443d79187009f00dc4bf404d8006170c52d8ab314ba2d245318caf010e01f43d88eab039e422415890051985003e00181510013003c004837c801f000c030800e80871ce4001402380c2000a007c0030012008c043800f0cee2dca007c09f03620dbc0074023806206c40678421163a128c902400980060024021804d0046015c1608d4902150136001804300120134160804f00aa20346a4817e80ab000c16080870e72297462f8d6d14c6267491188390f561e4c13781170dfe0fd412f8ec10c622b1446890f6809f000c0048043009a0b04043873914ba317c6b68a591806013c4068d4904dd013e00182c1244620e43d5879304de027c08b86ff07ea097c2ca8b4309b214cc6878fbd0d3e18a451d404d8006122c6a84047836205640a6819e8087008c16081ff0056000c01881b11652109417582d702b20cfc029402b800600c40d8883316da0cfc03582e68047000c63e800980060024043873914b2298c60189011ade10cc71a81b111121b848044009836200c4004802300de0bac1808158803b0074011c0310362108458e8c972409007601881b100de0d5c1714009800600c40d88087001210cc80486e121ee222405e8de719c2231c487864b035500260d881ff0012208c8bd8323160e0534061401591a22b0c53c83a0801306c40048833051e014c0ac40098006021c0ff873914b2300c47788c714c624046578b57006206c419f809f05ca0bac08283f7028a0d645c0849b001a243448890f5091222dc39580990d4614c425782a901aa0ab44688ac3123e0e840c382428007000c401800902fa005438d8747003a49dc5a5401d801205f400a871b0e921d1c0018803003a2bcc32188f912150076004817d002a1c6c1504015803a0054075800902fa19fa00ec043001205f400180150046122c0158137081a011c71f86df009e1d1c77b87b100fa1bd438b880f1022125c4fa89f9178a26d46af9157009a413c0fc801c809b01c47c3402b80460054021848b001205f40018803008e38fc208849713ee300c027802b0e2e39943a3923111de190c3e9402b8006203c026802a809f00240be822924621c4c33d8748809b10443d8807d0691011e075801480870024160402b801205f4001880302aa212a011c009020d0056004817d0191002600480030046203400a80e1002a000c011880d001202ca011c02301d6002400a871b024609a40cc819d04ce09347f38205040e48c46ca868b03660eec08140158012006c0018015101a122c0c6823b0056010c023840f072212644fd8c5f17860922023c00900060054406818d047600ac07580470d2a0402023c009000600544068043031a08ec00d802b0916356c5468a971b5e300c4808499204a101c5118673134e23ec17782c88087063438b8e268057000c00a880d0012079c0d88029003600ac021809d024e0dfa021c0090052000c00a880d03ce06c400d840f09164492015c7ad081e252c4fb89f9180626d44788a2310a619cc7b589a700260a5c01b4013859e0b2c009827e802b002400d802300aa00ac00a820b0dbe1eac6ad8a97151e305c480813d081e010c3ad8271056613c451a8069109a215421a8b8d09320f4424280d70789010e01580090036000c0118055002a082c36f813d081e356c54b8901151a36bc0408809100a024c24c8485012d0056004801b005601540018015081e011c0ba91f3151a010c54b4047805600543d680090036103c01180031006356c5468a9718060c4c60b8901093200bc38b818d02520132017c093008d00560118009003600ac02a8003051a055c00a8d5b151a2a5c6018901005e006c6ad8a8d18060fdc20383fd047e0164220804f195901660ad815700b2006a015c05500121a5c01586df00ce1d142568f7f10ca2b2a015c0550012059c71f81810f5e000c0158809100a006c0118bc3151a2a5c5478daf120201ec24c8485014209c415980d7063a28d417e885b137e4822050c4850c62025e904826d063a035c92d407b8046002400d805502ce38fc0c08bc3151a03a45478d5f152e305c60187af0056000c404880507f202ec03d82710566035c1668b610a2d01ee05d801b08062d0c4f08a9908c2137c8c385170c0a2792033c009012d01560758023801201ec0118bc3152e240400d894b0051008e0048031000606bc01488030046107c38382ff02be2c1c5d88453224d010e6018901005f028424d402382b600c49364009800600bc38d800906a620340c6831b07310026017800310060024406818d02563ab426c8023008601541248391013e054a02ac7ab0cea356c5478d5f0a261464159806708c23daa021c0430006200c0178009101a04ac0c68ead0e36054c1a28003100600bc004880d0256063402181530046) (q (ReplayFast.packedGroup 6 0x128424e83f707f6120c64589dd153200746a98022803b000c1fb808711e221346468a9108c21a7430b860319b5003e94480028013000c04380090dee1bec013873914b2298c4c78c031202000c0028b7304e61bd4003800f08422c7400e8c97006f081c119830d032d0076002800707ee2c7424d8441090e23ec00e402780060974002401d806e0f5a004c003010e1cc452c8c03001200140078003010e0244398400f83621fa40bd84e50d0e0b8c04283f11c6a008a004c0030346001600380090dea005c00780eb0009003e00380090dea005c075800e802f048c13382050495003e0ab80070246003c00e803f029d003e001800f000e048c0ab81a5014e00c400486fb0dee021c39c8a5914c629746018caf120235b45a4849b004e027c17582e505122c745838be503520bfc3ac88f104c61db42288016804f000c0038087067e03fc02e81cd15620f744f38c4509be00e430b81831ea9003e0018157000e048c0d280a70062002437d86f7010e0fdc20283fb001e04cc17182eb0eb2337c0ac809f0eb6325c25180af05861ce487b8f2314b2263c60188f1015a232c2268e7b1ec6088a004c157000e048c004872910662fc40ab8123018900164198157024600140d2811b008e0a22004c0030012021c7e840178006055c04f82e5160e1d643ad82eb163a11040038123010e005c1ee81c902ba058c720802d153214445a880cb0d460c9a00bc003000e021c249807f13da25bc831400f82ae00c409a807280130fdc0ab80070246003c00b8009013e0dea00bc157000e048c4118bf112761f347e58cdf04c100260018157000e048c004400f8006055c0038123014e00c40d281330eb20b9c004c33f029d001e0018009000e0b040078411002e01340278f9b13ee27e46018c2500aa00f437c86fd004e014401dc03b00af03a406b892a80a31bd462b81771b0a0f943eb814b2329009e001803d0dfa003c00382c1002e013c7cd89fd186627e455989b5184a104404387b10a02009a01ec003002e001c160803d009f001c1c5804d8006001c16084f5001d005e0038155002e05dc026809f0992083407f404d8006013437e86f9000e0b0400b8177026e003c7688d5114b212142448c031d51013600180070582005c0bb8137001e021c39980d114b2298c2428489180632bc478885310a2013200bc003000e0b0400784110386298c480804f147e005a027c003000e0b0400781c314c624046578a59180610444788b811aa2214c4288489009b277400180070582003c2088009010e03ac0694017800e208c160800f00b60022007c017001d00f62458142801f001c0aa800f003305dc410400f8006003c0038155054e0062011c077000500660018117000e0b04004848b010e1cc4531899d126e240412b8373245a062406b80e91fb231847d6400f801e005e00380230581003e00180070282208c00482a713e6212c0bb817b001e000c00480070582021c87b873714b22d5c6018a5d1ada2d2430b8017056223c45318901195e118454f801905da0b7c1598b4310be137409883b70b1e126c12381c88033144c15484db09ba10e442c8b42802f0ab47c888c90b1a0aa406b84db0545003e0018009000e0b04043873714b2300c4788a5d169235b45318901133a2d5c52d90f70eba003c3d987750eee1de4086808b0b2a163408982db054603a423085150872266c563885d2412234424d844d0372094a007c2ad1f22163428282a8800f000c043800f0032005c0034027915e2ab47c7401780062fcc6a484cb0f5a0be2003c0030032021c603801700060064007803d06fa170c52c8c030f561e7c17c809f004e12dc7de800319de281c37f85c314c6267452c8b570012035c07484610976044c0c382a90d5a001a013c0030032003c0968805055a0e0c0724019801e0064013803d00ae042a01ec0eb001100de0b185f8804f003c00480eb03c5006600180270f5e0062013c009001e069c0758e4c801f003c2088be70006005c00787ad0f56070c28080271f124902013c17f0119003e007802382a2000a007c003002e00240758087001e009c01b802305b100de00186ff1796200c40688050eea40843ad803708422c742168b8d07c500de0018157013e0ba41ca8cdf160e219c5c6875911a60f22013c0030e72296452e8c0318be23c40f4883f0eba051a00bc0190005003e00b8a63120235bc0018009002e297462f883f14c624042b78caf14b22d5c52b87950f42009c00780eb15061ee43dd80371b0e0aa401e862905be1be40584037806e1c8c38e860110ca2b2c4838f3c807b000c5ab8009010e0aa416f82ab0a1e035c01e8c3d039a08f41c2403d8006002406b8087080a00f40e38187189211844ec81fb13b900de4198cd9025d009e00180870dfe070c1458bfc801f000c043873917e61aa45318a5d0f2a240462f80a505221d42004c00f001211c40a484d2802f170c001400980060024043800f05821ce452c8a6314ba296c5ab8caf18be2acc00b84130f5a3a6c45788b100aa20e43be8851004e00dc137897f0126281c555804d00e22cec25d80b6809b000c2098087019900de00180870e72296c5599005082622c452e8b4914c632bc52b807d009a0ac428d8a191d56073c48b89b706a21be416a88cd13b1009e00182c1010e1ce452e8c5f0f5a) (ReplayFast.packedGroup 6 0x18a4822402d800619bc52d8ab314ba2d248c4402b8006001c002866f07ea101c1fe8cad13ba25cc00c80090566146c289803309b60652004c3f52212002200cc7a506c1005601a8a631202002c00380050052252c04a400b800e000c005880d107e2a546198a97120212f400a400b800a001c0278019013a0054091800b00460934284868f03da07940cc829b08760eec1de8237045a186c1028b5c801703ac00540139c8a2aa4026400b8006001c00c80150016004c6088a97152a240461984bc8027001404e81188017001c0058019006a298c480802b1ade004a015c00712960052009c005013a00c403a400b800e001400c809d002a00bc027802300a2004c32a8cb103da079464b843b033208b41de8259040a093400584c70059004e002800700060054017804f0032027408c880d107e2a5c02887ad081e2a3c5598c171d3622c40159005115e214437b86fb002501460028019013a046401181b1060a06ec2848283192e0372027c007002a03cc01a402f800a000c0038019013a0054017804f09fa046493e8fde809f001c00c801514c629744808c5f1296304400281b1013a0862017c015006a296452e8c0318be23c40178839113e013a017c0070006005401a8a59180623c44298a2314c624044c78809100a00bc3a8849b07fa0eb447d404f800e005401a8a59180623c44298a231f7a296c5598a6312022d5c00c87931142227424d8b81091248245928a0501ce0ab40e5403f800a008c0b481b320be2e2c20f8707171a425201bc1b50e0d008e0028173004500660018d49002b00140038003006e1a6404e8019001a00a401f8035009a013c4068391107e2a3454b8a8b1b5e2d5c6018901145223c41bd80f700a21bdc37d801480a3000c002872f0b26165430382db0c5a290a027c0050d3202740918047049a1c9c0b9915903ca12b40cc825b045e08b430d844f0a6213fc417878f06c90136002905f0072008c0f24015800e00141b3809d11de23c4811849909060dec0dd816f002a012615682f3055212bc7664047800a048c0ef403f800a001c01b8699013a00640068a5914c629746d78c031202317c41f91211b622034402809313de00fc091824d0c0600e48ac83f7095a03d424c8441061500fe0028029000e028424e403d893a100c24289dc806f000c0038005005200645e18a9518660cfc01a8037072205aa01bc005005200645e18a95186600d43d78a8d16ae2a3c6af801b0caa0034091824d007200dc37a826703be08140d94039800a05cc2fd905f1b0e0e0201bc003000a00a400c8bc3152a30cc01a81230f5e2a345ab8a8f1abe006c3318a8b1452300c6d7833f11de23c407480371012201406b83c300ba00e416d88cd05520acc049925b153a028c18e40398006198c32b8c4503c241da01bc003000a00a407486630cae075401c82db087201a401b403992520aa201bc0030cc6195c622899b09be03042c64035a286000a00dc003230e1cbc37b86fb0036035c1514019800e0014001800d02b610dc8ac80190d3207b401186ff004e203408b848b0321009e002836c80330014001800d02b610dc8ac833f03fe203441f8a97133a009c32a8018804f0014001800703da07ac0c280230dfe05e2011c00502de42440dd92a28037008c289401980060cfc5fd81fe801b001401a4007803600160068027000a04e400c4005800600146358007004e1ca4006812b04ce001446180370216081c3d78bb52186129c4218c91151a22245fb40378006003401388c3000e1ca41a98087067a2f8a013c003000e00340438039006e04e425584d308e6324422f83eb07da422c013872f0dea34ac487881511c9009e0138039001a001c01b813909a611cc74a8005069e1ec403e805f082629645318c03182e035c07488ef1926232c82740138bf228ec4d38aad1f1a004a01cc0eb0006021c003800d006e04e42558005004e134c1dd843f07da0fac56a86f50e6229745a48a63195e0f4420980df00fa1ec41cb8c0f0c2e0eac6bf8975110500de001802718d60012015cbcb0005009e001800d1186021c5fd800d000e048c096839f044e17945da8451000e331463680490209008e2be82a8801b000c0a88005800e00140d3800d0e5204ac2698a1509560eec15c400d8006001c002837d034e021c01180271c9a00ac5468a951b5e300c619872f0dea1bec01b80390376003400188f1144623bc31c885310a228ec56389a504fa0c7417784008073069c133820502b2041201bc003010e001c002837d034e009c0158a9518661cbc37a846f094a109420c80368057001401383891822008a013c005050d008e00281a71dde001c00280230246069c411822709a62fc422784248047001c00280eb024629c401581dc801f16542c984df015500262ca83f5069500160018c7d0012001c0958005013e05fc0a940058006021c0028c3b106100160048005003a000c0438739001e298c2418bc6803b055400c400f8006021c39c8a5d18be3d4c00780891879003e7a983fb00f1002600786f500120014003802702aa0d3c00e8155000e0d3c6a98023121e235c58e401d8006021c39c8a5914c629746018901169220c4250903707f61e8c4ee8aa10039009e12e8002801f000c04380050012003c0aa8007069e1cdc52c8a6314ba300c4808b491062))) (q (q (ReplayFast.packedGroup 6 0x14005800102f60274018824f0046003c0f681e5196210ec1dd91af02a500560028003000e006400a800f006a004c005800102f60274127840f069e05043978b630dee1bec428884f0036120c24c89f513f22f6c5598309115e203c8df401b800e0054009800b00020d3c0a0817b049e003c00d8d2c80330014001800f006a004c005800102f60274127879b0f4e006432c86651b52227c17d84af11e224d41544019800a000c003800f006a004c005800102f60274127840f069e050400a872f0dee1bec00c848305de12644fb89f518062f6c184803b0b16335a00cc007002a004c0058001069e05040bd824f001e006400dc487204a27dc4fa8c0317b6049401d82f3022a335a00cc013001e34b48a9801880270014000809d0062004a00cc007000a0004005817b013a00c4127834f0282003c3cd801504721e9c20780231a5a23c45698ad1144a2acc0248333115500060038019001e0004207801f090612644fe89011866006a00fc021003e298a010c01b003f240400f401b8006003c00087b10cde005450d8a270035007e00380150002003c2078499003240943d889cd182e035c00f80691925007e06b9043003d00660018001001e19bc01580210dea1cbc00380150056002c4118141024624ec149800f00021ec420780188057000c003800f0002103c33786ff1fa1008600281230016208c0a0893b17e200c400a8fe704ce09a41d18fcb033218ba00cca63182e0b3c02e837a8013000c003800f081e273a000c0070006003c3378001186a000c002800908821c1c005815502b6003c018802309862e2c0ce819b1e760ea46b8870a8013008400180190df60022010c0050016055407b83048033000c002815b0062002437a86ff0032417c01b829c80330014001800700121bdc37f8001001605540ad800f0cde00840928ad715a2240455990251a5a00ac45890a900322aaa015c007000a000c0058155060a04240188023001e0de448c819d04b23cec11740218062008c00a800f101e0bcc0108d2d11e22b5c56989cd144a01240dd837a8043001c2438819204900260018007000a00040ad800f0cde00c43978a63120235bc004803f20be361c14e82211b3d00260038003001e19bc3978a631202409452e8d6d14b2300c51188f1001201b2000c003000a00c4017800f0cde00ac3978a5b156629746b68a5918060054000862909b600b4019802108821c1c02c823e80670ab47c8858c805b0014005882302aa056c01880151b0e02d45c6846719be107c1b689bb17160fcc5c340218006001c2fb866f11e223bc42988d115862b141d0801907fa0e3a000c003000e0014007866f00561cbc531899d02b600c40b8829b06da03dc0008441090a1c1c12b818517150006001802b001e19bc00a872f0002296452e8a5b0bea0b6c5ab8c031ada2acc2c782a90b26137c26e85050a0e0acc2308a9f155a2d0c1ec8f9110c200841cd802c8057000c01886f50dfe005a000c0050006001c007866f0e5e296c5598a5d169235b4531899d14b2300c01584df0b1e16540b882ad1966189c010800103c21dd43be88ae8003000c26f8001001e19bc01885150a2600cc00c8251130e0802015c003000a003c337872f14c62674018801501ae03a40b88cb9133647a48b28250801f003c018802b00720094022800700060014018800b0056009401c8023002a003c04e869902f60d9c0f281ed046237440ce8199095a1bd427f82070472206c2818edc804b001401180250136391482f83a9214e0e0413a8742808b000c00a804b0dee1bec0268b5701ae011408a858505460aa2022c003000e005402586f70df601346d78c0311e2013c4778b57008a120c17788cb021e20442c181e10551013e2a9885d235901160018007009a300c477804b0dee011425089f513fa2f6c6198ebd158e27742008487124501160038003000a005406b804b0df602ec1fc83c513ba137c14b89731d7a064c0228a62809b001c00189f714b2408c81b84a11d7a04c44ee404b8006001c00a8dd10e6a04c41fc8a5914c6297460189011ada035c4779037078a23ec26f81151592163c1fa82db11a100e6002803100460094007800b02b610dc0aa915917160ba4848819909c60ada015c0030dfe003c0019103000d003e00581410072013c0078c03005500e6002809d0d3205ec6e7402b800a0054026800b104605040188123049a24ec348803911de231c1bd890d110a012a007c02b000e000c01a8a5d1ada298c48086ff009e300c00a804d0016208c6e8849d099a03a447888ef07ee04c424289dd11f6213446384611592323448881130e56003c3518f9111a1013e0038003000a01340058823028200c44fb8a59006a048c011824d12761a44250873507ee1bd40f6891309c6012a026c00500160504018815b086e00bc1748ec9004e337c8064021800e0fdc005814100420052018c0eb002900be0028170805700140058062802b00140038003002a002c06f80291da2298c48084a10006001401480df1da2298c480802b07ee00140ad83068057252c0034015800e0014014800b027600d45318901002a3e6c0ad80fd02f62dcc0038005000600d453189011f36056c4ce86ff02f206148ab848b022e29745a48d6d14b2300c511849b00120fdc015811f03d611340fd8ff511da) (ReplayFast.packedGroup 5 0x2d24009800900060004022803b005e00cc26c805f00561ec428c805d0785000e0048003005a002c00680510062004e01a8152801b297462f8d5b108600c401a87ad00d5002e00780038006298c480805680070024005800300bd002e07580090006014400c815500aa27dc601800b11de231c0068655007a006a006c00900a200d4018806f0a65002e0048051006a01c2001c00324822a5c480805880130024531890114ba317c005800d000a004c5e180388017015c006800b006200d40238014801700b4005802f0282053a005c02d17860192004c00b00110056037804c801300240148015000a00a400f80eb0049007e014803917862a5c480806d151a36bc06b80e9182e300c5ab87af0086009c01188ef11e2010400f806316a2013c4958a99052e01a42d9401f804e00a446486ab119a0aa428682b3209e007c4b140418d4e018201cc03b008a00bc025803300e600e402040738076054a000c001066101c600083e4800b001400080e0800f08ac00340538002014a001c501000501be002800105a501b6811800680d700040b24029800a00a2033c00520bd0196002829a80c728e400140618002293a02fc0050002083a02dd025000d01667ef800680af35bc00340559f36001a028ced1000501360028de28097000462b4049800220ca023c0050d3101160008728807f00043f2403d98ba000a01dc001025500e60028082806f00140d94035800a0272019c0011b8500c6000817e805f00040bb402d800204a2015c66f0005009e33180028047195c00140218906001a00fc403000d007624e800680371cdc001401581d6004e0028001086e056c09583288017001c0018005000200a40048d6f13ee27ec6018c5f0086002c009809d002a1be437e8a430c0e006c47883e48037001c1c880198002092200ac7350005004e0028007000600240148d6f13f6317c005804313f226d44fa8bdb0cae198c39a86f90bf231140098057000e122c0888069052e335c70282cf05de36da009c00709161ea43ce863105e6035c07483431255002e0018001000a010c32a802902b600740758f5310861cd437c86fd001605fc19a400b8006198c55a4009800a00a400480eb0002001439484f7011e011a004c003000200140218655106604a401487350dea1be437e8009001e002c075817f05a616f2005c0030cc628ec946800a801f00041c5400b800e1284266803c80130014014815b086e03ac01381ec8003001c002801514c6240452c8c030002003c01880091ade004c00c88ef0d1e2aa44639091041228f2004c00b000205ec0a081ff00120d3a00ac0350032195400a4019800e)) (q (ReplayFast.packedGroup 1 0x3ac02481af0232014c01b40018002000c004800b14c629744808c5f000e016c00880210039000600080030012002e0288004800300bc001803b14ba) (ReplayFast.packedGroup 0 0x180450002012401f8007001e005c0338005027e2f0a003c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h6 h16 h24 h30 h40 h46 h63 h64 h80 h95 h116 h118 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z2786 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z643 u9 9),Z3620,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1403,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z165,(R Z3023 u57 57),Z165,Z165⟩,⟨Z920,Z3820,Z920,Z920⟩,Z1551,Z2257⟩,⟨⟨Z306,Z3203,Z306,Z306⟩,Z1071,Z1818,Z2397⟩,⟨⟨(R Z509 u73 73),Z3441,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1241,Z1990,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z2821 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u6 Z676 6),Z3668,(R u6 Z676 6),(R u6 Z676 6)⟩,Z1429,(R u105 Z2151 105)⟩,⟨⟨Z187,Z3067,Z187,Z187⟩,⟨(R Z962 u17 17),Z3849,(R Z962 u17 17),(R Z962 u17 17)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2273⟩,⟨⟨Z330,Z3322,Z330,Z330⟩,Z1126,Z1848,(R u127 Z2424 127)⟩,⟨⟨Z547,Z3489,Z547,Z547⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2014,Z2640⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z738,Z3719,Z738,Z738⟩,Z1447,(R u105 Z2198 105)⟩,⟨⟨(R u65 Z232 65),(R Z3102 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z999,Z3868,Z999,Z999⟩,Z1750,(R u105 Z2319 105)⟩,⟨⟨Z349,Z3349,Z349,Z349⟩,(R Z1169 u24 24),Z1880,(R Z2482 u128 128)⟩,⟨⟨Z581,Z3524,Z581,Z581⟩,(R u89 Z1318 89),Z2057,(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z147,(R Z2971 u57 57),Z147,Z147⟩,⟨(R (R Z771 u80 80) u95 95),Z3763,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,Z1530,Z2233⟩,⟨⟨(R u6 Z262 6),(R u127 Z3146 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1036,Z3898,Z1036,Z1036⟩,Z1774,Z2372⟩,⟨⟨Z471,Z3413,Z471,Z471⟩,(R Z1198 u95 95),(R Z1923 u97 97),(R u49 Z2526 49)⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,(R u25 Z1355 25),Z2073,(R u118 Z2770 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z648,Z3641,Z648,Z648⟩,Z1408,(R u41 Z2121 41)⟩,⟨⟨Z175,(R u127 Z3032 127),Z175,Z175⟩,⟨Z924,Z3825,Z924,Z924⟩,Z1559,Z2261⟩,⟨⟨Z310,(R u127 Z3251 127),Z310,Z310⟩,Z1078,Z1827,(R Z2408 u63 63)⟩,⟨⟨Z518,Z3447,Z518,Z518⟩,Z1245,Z1996,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z2828 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z707,Z3680,Z707,Z707⟩,Z1433,Z2170⟩,⟨⟨Z191,(R Z3074 u64 64),Z191,Z191⟩,⟨Z970,Z3854,Z970,Z970⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u41 Z2289 41)⟩,⟨⟨Z334,Z3326,Z334,Z334⟩,(R u118 Z1136 118),Z1862,(R u127 Z2428 127)⟩,⟨⟨Z557,Z3498,Z557,Z557⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2018,Z2644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 Z2882 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z742,Z3733,Z742,Z742⟩,(R u25 Z1464 25),(R u105 Z2208 105)⟩,⟨⟨(R u65 Z239 65),Z3113,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1010 u24 24),Z3872,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1754,Z2357⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3373,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R Z1173 u24 24),(R Z1897 u33 33),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨(R Z588 u16 16),Z3531,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1322 89),Z2061,(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨⟨Z151,Z2986,Z151,Z151⟩,⟨(R (R Z775 u80 80) u95 95),Z3769,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,Z1537,Z2237⟩,⟨⟨(R u6 Z266 6),(R (R (R Z3179 u46 46) u54 54) u64 64),(R u6 Z266 6),(R u6 Z266 6)⟩,⟨(R Z1040 u116 116),Z3904,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z1791 u33 33),Z2376⟩,⟨⟨(R Z481 u9 9),Z3420,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1229,Z1952,(R Z2548 u54 54)⟩,⟨⟨Z615,Z3586,Z615,Z615⟩,(R u89 Z1369 89),Z2077,(R u118 Z2774 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z658,Z3652,Z658,Z658⟩,Z1413,(R Z2143 u46 46)⟩,⟨⟨Z179,(R u127 Z3042 127),Z179,Z179⟩,⟨(R Z934 u81 81),Z3829,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1576 u63 63),Z2265⟩,⟨⟨Z317,(R (R u127 (R Z3261 u95 95) 127) u128 128),Z317,Z317⟩,(R Z1090 u81 81),Z1838,Z2413⟩,⟨⟨Z530,Z3455,Z530,Z530⟩,Z1249,(R Z2000 u40 40),(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z720 u80 80),Z3688,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1437,Z2177⟩,⟨⟨(R u6 (R u1 Z195 1) 6),(R Z3078 u64 64),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z981,Z3859,Z981,Z981⟩,Z1723,(R Z2300 u46 46)⟩,⟨⟨Z341,Z3333,Z341,Z341⟩,Z1159,(R Z1868 u116 116),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z565,Z3506,Z565,Z565⟩,(R u25 Z1292 25),Z2022,Z2648⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2958,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z746 u16 16),Z3754,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1479 89),(R u105 Z2212 105)⟩,⟨⟨(R u6 Z251 6),(R (R Z3131 u57 57) u63 63),(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R Z1015 u24 24),Z3876,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z1759 u97 97),Z2364⟩,⟨⟨Z398,Z3385,Z398,Z398⟩,Z1181,Z1906,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z593,Z3542,Z593,Z593⟩,Z1341,Z2065,(R u113 Z2720 113)⟩⟩,⟨⟨⟨Z155,(R Z2994 u121 121),Z155,Z155⟩,⟨Z896,Z3776,Z896,Z896⟩,Z1541,Z2241⟩,⟨⟨(R u6 Z270 6),(R (R (R (R Z3184 u30 30) u46 46) u54 54) u64 64),(R u6 Z270 6),(R u6 Z270 6)⟩,⟨Z1045,Z3910,Z1045,Z1045⟩,Z1799,Z2380⟩,⟨⟨Z497,Z3427,Z497,Z497⟩,Z1233,(R u118 Z1958 118),(R u113 Z2557 113)⟩,⟨⟨Z620,Z3611,Z620,Z620⟩,(R u89 Z1382 89),Z2082,(R u118 Z2778 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z667 u73 73),Z3658,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1425,(R u105 Z2147 105)⟩,⟨⟨Z183,(R Z3049 u121 121),Z183,Z183⟩,⟨Z943,Z3842,Z943,Z943⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2269⟩,⟨⟨Z322,Z3318,Z322,Z322⟩,Z1095,(R Z1843 u40 40),Z2417⟩,⟨⟨Z543,Z3464,Z543,Z543⟩,Z1253,Z2009,Z2636⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z2861 u40 40) u54 54) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z724,Z3703,Z724,Z724⟩,Z1441,(R u41 Z2184 41)⟩,⟨⟨(R u1 Z205 1),Z3094,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z989,Z3863,Z989,Z989⟩,(R Z1734 u33 33),(R u105 Z2309 105)⟩,⟨⟨Z345,Z3340,Z345,Z345⟩,Z1165,Z1873,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z573,Z3514,Z573,Z573⟩,(R Z1314 u30 30),Z2026,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2963,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z761,Z3759,Z761,Z761⟩,(R u89 Z1492 89),Z2229⟩,⟨⟨(R u6 Z258 6),Z3139,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1020,Z3881,Z1020,Z1020⟩,Z1765,Z2368⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3395,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,Z1193,Z1913,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z600,Z3557,Z600,Z600⟩,(R u25 Z1345 25),Z2069,(R u118 Z2763 118)⟩⟩,⟨⟨⟨Z159,Z2999,Z159,Z159⟩,⟨(R Z904 u17 17),Z3794,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1545,Z2247⟩,⟨⟨Z302,(R u118 Z3192 118),Z302,Z302⟩,Z1057,Z1810,Z2386⟩,⟨⟨Z501,Z3434,Z501,Z501⟩,Z1237,(R Z1972 u70 70),(R u49 Z2578 49)⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,Z1399,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u118 Z2782 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2787,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z644 u9 9),Z3632,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1405,Z2117⟩,⟨⟨Z172,(R (R Z3025 u57 57) u63 63),Z172,Z172⟩,⟨Z921,Z3821,Z921,Z921⟩,Z1555,Z2258⟩,⟨⟨Z307,(R Z3207 u128 128),Z307,Z307⟩,Z1072,Z1820,Z2400⟩,⟨⟨(R Z510 u73 73),Z3443,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1242,Z1991,Z2600⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2822 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3672,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,Z1430,(R u105 Z2152 105)⟩,⟨⟨Z188,Z3068,Z188,Z188⟩,⟨Z967,Z3850,Z967,Z967⟩,Z1643,Z2276⟩,⟨⟨Z331,Z3323,Z331,Z331⟩,(R u118 Z1128 118),Z1851,(R u127 Z2425 127)⟩,⟨⟨Z548,Z3493,Z548,Z548⟩,(R u89 Z1272 89),Z2015,Z2641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z739,Z3726,Z739,Z739⟩,(R u25 Z1458 25),(R u105 Z2199 105)⟩,⟨⟨(R u65 Z233 65),(R (R Z3103 u116 116) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1003,Z3869,Z1003,Z1003⟩,Z1751,(R u105 Z2320 105)⟩,⟨⟨Z352,Z3351,Z352,Z352⟩,(R Z1170 u24 24),Z1885,(R Z2483 u80 80)⟩,⟨⟨Z585,Z3525,Z585,Z585⟩,(R u89 Z1319 89),Z2058,(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z148,Z2983,Z148,Z148⟩,⟨(R Z772 u80 80),Z3764,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1534,Z2234⟩,⟨⟨(R u6 Z263 6),(R u127 Z3147 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1037 u116 116),Z3901,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1775,Z2373⟩,⟨⟨Z472,Z3415,Z472,Z472⟩,(R Z1199 u95 95),Z1924,(R u49 Z2530 49)⟩,⟨⟨(R Z612 u80 80),Z3579,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1356 25),Z2074,(R u118 Z2771 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2794,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z652,Z3644,Z652,Z652⟩,Z1409,(R u41 Z2125 41)⟩,⟨⟨Z176,Z3033,Z176,Z176⟩,⟨Z925,Z3826,Z925,Z925⟩,Z1561,Z2262⟩,⟨⟨Z314,(R (R u127 Z3258 127) u128 128),Z314,Z314⟩,Z1082,Z1832,Z2410⟩,⟨⟨Z519,Z3449,Z519,Z519⟩,Z1246,Z1997,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z716,Z3682,Z716,Z716⟩,Z1434,(R u41 Z2171 41)⟩,⟨⟨Z192,(R Z3075 u64 64),Z192,Z192⟩,⟨Z971,Z3855,Z971,Z971⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u41 Z2293 41)⟩,⟨⟨Z335,Z3327,Z335,Z335⟩,(R u118 Z1139 118),(R Z1865 u116 116),Z2430⟩,⟨⟨(R Z560 u73 73),Z3500,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1288,Z2019,Z2645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2891 u116 116) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z743,Z3735,Z743,Z743⟩,(R u25 Z1465 25),(R u105 Z2209 105)⟩,⟨⟨(R Z244 u70 70),Z3114,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1011 u24 24),Z3873,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1755,Z2358⟩,⟨⟨Z385,Z3375,Z385,Z385⟩,Z1174,Z1899,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z589,Z3533,Z589,Z589⟩,(R u89 Z1323 89),Z2062,(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨⟨Z152,Z2987,Z152,Z152⟩,⟨Z883,Z3771,Z883,Z883⟩,Z1538,Z2238⟩,⟨⟨(R u6 Z267 6),(R (R (R Z3180 u30 30) u54 54) u64 64),(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R Z1041 u116 116),Z3907,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1796,Z2377⟩,⟨⟨(R Z483 u9 9),Z3422,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1230,(R u118 Z1953 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨(R Z616 u80 80),Z3608,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1370 89),Z2078,(R u118 Z2775 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2813 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z659,Z3653,Z659,Z659⟩,Z1414,(R u105 Z2144 105)⟩,⟨⟨Z180,(R u127 Z3043 127),Z180,Z180⟩,⟨Z936,Z3830,Z936,Z936⟩,(R Z1579 u63 63),Z2266⟩,⟨⟨Z318,(R (R u127 (R Z3262 u95 95) 127) u128 128),Z318,Z318⟩,(R Z1091 u81 81),(R Z1839 u40 40),(R u127 Z2414 127)⟩,⟨⟨(R Z535 u9 9),Z3456,(R Z535 u9 9),(R Z535 u9 9)⟩,Z1250,(R Z2001 u40 40),Z2633⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z2833 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z721 u70 70) u80 80),Z3697,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,Z1438,(R u41 Z2181 41)⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3081,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨(R Z985 u81 81),Z3860,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1724,(R u105 Z2303 105)⟩,⟨⟨Z342,Z3335,Z342,Z342⟩,Z1161,(R Z1869 u116 116),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨Z567,Z3509,Z567,Z567⟩,(R u25 Z1296 25),Z2023,Z2650⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z747 u16 16),Z3755,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1480 89),Z2221⟩,⟨⟨(R u6 Z255 6),(R u127 Z3133 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1016,Z3877,Z1016,Z1016⟩,(R Z1761 u97 97),Z2365⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3392,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1184,Z1907,(R u113 Z2506 113)⟩,⟨⟨Z594,Z3543,Z594,Z594⟩,(R u25 Z1342 25),Z2066,(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z156,(R Z2995 u121 121),Z156,Z156⟩,⟨Z897,Z3778,Z897,Z897⟩,Z1542,Z2242⟩,⟨⟨(R u6 Z272 6),(R u118 Z3189 118),(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1046,Z3911,Z1046,Z1046⟩,Z1801,Z2381⟩,⟨⟨Z498,Z3428,Z498,Z498⟩,Z1234,(R u118 Z1962 118),Z2575⟩,⟨⟨Z621,Z3613,Z621,Z621⟩,(R u89 Z1383 89),(R u41 Z2085 41),(R u118 Z2779 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u127 Z2818 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z669 u73 73),Z3660,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1426,(R u105 Z2148 105)⟩,⟨⟨Z184,Z3052,Z184,Z184⟩,⟨Z946,Z3843,Z946,Z946⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2270⟩,⟨⟨Z326,Z3319,Z326,Z326⟩,(R u6 Z1101 6),(R Z1844 u40 40),(R u127 Z2418 127)⟩,⟨⟨Z544,Z3465,Z544,Z544⟩,(R u25 Z1256 25),Z2010,Z2637⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z2862 u24 24) u54 54) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z735,Z3704,Z735,Z735⟩,Z1442,(R u41 Z2185 41)⟩,⟨⟨(R u1 Z211 1),(R (R Z3099 u116 116) u128 128),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z991,Z3864,Z991,Z991⟩,(R Z1736 u33 33),(R u105 Z2313 105)⟩,⟨⟨Z346,Z3341,Z346,Z346⟩,Z1166,Z1874,Z2463⟩,⟨⟨Z575,Z3515,Z575,Z575⟩,(R u89 Z1315 89),Z2027,(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z139,Z2964,Z139,Z139⟩,⟨Z763,Z3760,Z763,Z763⟩,(R Z1497 u95 95),Z2230⟩,⟨⟨(R u6 Z259 6),Z3140,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1021,Z3893,Z1021,Z1021⟩,Z1770,Z2369⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3397,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R Z1195 u95 95),(R Z1918 u97 97),Z2522⟩,⟨⟨Z601,Z3559,Z601,Z601⟩,(R u25 Z1352 25),Z2070,(R u118 Z2764 118)⟩⟩,⟨⟨⟨Z160,Z3008,Z160,Z160⟩,⟨(R Z906 u17 17),Z3799,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1546,Z2254⟩,⟨⟨Z303,Z3194,Z303,Z303⟩,(R Z1067 u17 17),(R Z1813 u97 97),Z2387⟩,⟨⟨Z502,Z3436,Z502,Z502⟩,Z1238,Z1977,(R u49 Z2579 49)⟩,⟨⟨Z634,Z3617,Z634,Z634⟩,Z1400,(R u105 Z2101 105),(R u118 Z2783 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2790,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z646,Z3637,Z646,Z646⟩,Z1406,(R u41 Z2119 41)⟩,⟨⟨Z173,(R u127 Z3030 127),Z173,Z173⟩,⟨Z922,Z3823,Z922,Z922⟩,Z1556,Z2259⟩,⟨⟨Z308,(R u127 Z3248 127),Z308,Z308⟩,Z1076,Z1821,(R Z2403 u63 63)⟩,⟨⟨Z512,Z3445,Z512,Z512⟩,Z1243,Z1992,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z703,Z3675,Z703,Z703⟩,Z1431,(R u105 Z2153 105)⟩,⟨⟨Z189,Z3072,Z189,Z189⟩,⟨Z968,Z3852,Z968,Z968⟩,(R (R Z1654 u95 95) u128 128),(R u41 Z2287 41)⟩,⟨⟨Z332,Z3324,Z332,Z332⟩,(R u118 Z1130 118),Z1853,Z2426⟩,⟨⟨Z555,Z3495,Z555,Z555⟩,(R u89 Z1273 89),Z2016,Z2642⟩⟩,⟨⟨⟨Z113,(R u118 Z2869 118),Z113,Z113⟩,⟨Z740,Z3729,Z740,Z740⟩,(R u25 Z1459 25),(R u105 Z2200 105)⟩,⟨⟨(R u65 Z237 65),(R (R Z3104 u116 116) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1004,Z3870,Z1004,Z1004⟩,Z1752,(R u105 Z2321 105)⟩,⟨⟨Z353,Z3355,Z353,Z353⟩,(R Z1171 u24 24),Z1886,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨(R Z586 u16 16),Z3527,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1320 89),Z2059,(R Z2705 u54 54)⟩⟩,⟨⟨⟨Z149,Z2984,Z149,Z149⟩,⟨(R (R Z773 u80 80) u95 95),Z3765,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,Z1535,Z2235⟩,⟨⟨(R u6 Z264 6),(R Z3156 u121 121),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R Z1038 u116 116),Z3902,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1786 u33 33),Z2374⟩,⟨⟨Z475,Z3417,Z475,Z475⟩,(R Z1200 u95 95),(R u6 Z1931 6),(R u49 Z2531 49)⟩,⟨⟨(R Z613 u80 80),Z3581,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1357 25),Z2075,(R u118 Z2772 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2797,Z35,Z35⟩,⟨Z653,Z3649,Z653,Z653⟩,Z1411,(R u41 Z2126 41)⟩,⟨⟨Z177,Z3034,Z177,Z177⟩,⟨Z926,Z3827,Z926,Z926⟩,Z1567,Z2263⟩,⟨⟨Z315,(R (R u127 (R Z3259 u95 95) 127) u128 128),Z315,Z315⟩,Z1083,Z1833,(R u127 Z2411 127)⟩,⟨⟨Z520,Z3451,Z520,Z520⟩,Z1247,(R Z1998 u40 40),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u127 Z2830 127),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z718 u70 70) u80 80),Z3684,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,Z1435,(R u41 Z2172 41)⟩,⟨⟨Z193,Z3076,Z193,Z193⟩,⟨Z972,Z3856,Z972,Z972⟩,(R (R Z1658 u80 80) u128 128),(R u41 Z2294 41)⟩,⟨⟨Z336,Z3328,Z336,Z336⟩,(R Z1142 u70 70),Z1866,Z2435⟩,⟨⟨(R Z562 u73 73),Z3503,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1290 25),Z2020,Z2646⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2946,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z744,Z3752,Z744,Z744⟩,(R u25 Z1466 25),(R u105 Z2210 105)⟩,⟨⟨(R u6 Z249 6),Z3115,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R Z1012 u24 24),Z3874,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1756,Z2359⟩,⟨⟨Z386,Z3378,Z386,Z386⟩,Z1175,Z1900,(R u49 Z2491 49)⟩,⟨⟨(R Z590 u16 16),Z3534,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1324 89),Z2063,(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨⟨Z153,Z2988,Z153,Z153⟩,⟨Z894,Z3773,Z894,Z894⟩,Z1539,Z2239⟩,⟨⟨(R u6 Z268 6),(R (R (R Z3181 u30 30) u46 46) u64 64),(R u6 Z268 6),(R u6 Z268 6)⟩,⟨Z1042,Z3908,Z1042,Z1042⟩,Z1797,Z2378⟩,⟨⟨(R Z484 u9 9),Z3424,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1231,Z1955,(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨(R Z617 u80 80),Z3609,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u89 Z1371 89),Z2079,(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u127 Z2815 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z660,Z3654,Z660,Z660⟩,Z1415,(R u105 Z2145 105)⟩,⟨⟨Z181,(R u127 Z3044 127),Z181,Z181⟩,⟨Z941,Z3831,Z941,Z941⟩,Z1606,Z2267⟩,⟨⟨Z319,(R u127 (R Z3263 u95 95) 127),Z319,Z319⟩,(R Z1093 u81 81),(R Z1840 u40 40),Z2415⟩,⟨⟨(R Z536 u9 9),Z3458,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1251,(R Z2002 u40 40),Z2634⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2836,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z722 u70 70),Z3699,(R Z722 u70 70),(R Z722 u70 70)⟩,Z1439,(R u41 Z2182 41)⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3082,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z986 u81 81),Z3861,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1725,(R u105 Z2307 105)⟩,⟨⟨Z343,Z3337,Z343,Z343⟩,Z1163,(R Z1870 u116 116),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z568,Z3510,Z568,Z568⟩,(R u25 Z1297 25),Z2024,Z2652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2961,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z748 u16 16),Z3756,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u89 Z1490 89),Z2223⟩,⟨⟨(R u6 Z256 6),(R u127 Z3134 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z3878,Z1017,Z1017⟩,(R Z1762 u97 97),Z2366⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3393,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,Z1186,Z1911,(R u113 Z2507 113)⟩,⟨⟨Z595,Z3553,Z595,Z595⟩,(R u25 Z1343 25),Z2067,(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z157,(R Z2996 u121 121),Z157,Z157⟩,⟨Z898,Z3784,Z898,Z898⟩,Z1543,Z2243⟩,⟨⟨(R u6 Z273 6),Z3190,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨Z1052,Z3914,Z1052,Z1052⟩,Z1808,Z2382⟩,⟨⟨Z499,Z3430,Z499,Z499⟩,Z1235,(R u118 Z1964 118),(R u49 Z2576 49)⟩,⟨⟨Z622,Z3614,Z622,Z622⟩,(R Z1392 u95 95),(R u41 Z2086 41),(R u118 Z2780 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2819,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z670 u73 73),Z3665,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1427,(R u105 Z2149 105)⟩,⟨⟨Z185,Z3054,Z185,Z185⟩,⟨Z953,Z3847,Z953,Z953⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2271⟩,⟨⟨Z328,Z3320,Z328,Z328⟩,(R (R (R Z1117 u24 24) u30 30) u54 54),Z1845,(R u127 Z2422 127)⟩,⟨⟨Z545,Z3467,Z545,Z545⟩,(R u25 Z1257 25),Z2012,Z2638⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z2863 u24 24) u40 40) u54 54),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z736,Z3706,Z736,Z736⟩,Z1443,Z2195⟩,⟨⟨(R u1 Z213 1),(R (R Z3100 u116 116) u128 128),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z992,Z3865,Z992,Z992⟩,(R Z1737 u33 33),(R u105 Z2314 105)⟩,⟨⟨Z347,Z3345,Z347,Z347⟩,Z1167,Z1875,Z2466⟩,⟨⟨Z579,Z3521,Z579,Z579⟩,(R u89 Z1316 89),Z2028,(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z141,Z2965,Z141,Z141⟩,⟨Z765,Z3761,Z765,Z765⟩,Z1528,Z2231⟩,⟨⟨(R u6 Z260 6),Z3141,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1023,Z3896,Z1023,Z1023⟩,Z1771,Z2370⟩,⟨⟨Z459,Z3399,Z459,Z459⟩,(R Z1196 u95 95),(R Z1920 u97 97),(R u49 Z2524 49)⟩,⟨⟨Z605,Z3560,Z605,Z605⟩,(R u25 Z1353 25),Z2071,(R u118 Z2768 118)⟩⟩,⟨⟨⟨Z161,Z3009,Z161,Z161⟩,⟨(R Z907 u17 17),Z3800,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1548,Z2255⟩,⟨⟨Z304,(R u118 Z3201 118),Z304,Z304⟩,(R Z1068 u17 17),(R Z1815 u97 97),Z2389⟩,⟨⟨Z503,Z3437,Z503,Z503⟩,Z1239,Z1988,(R u49 Z2586 49)⟩,⟨⟨(R Z639 u9 9),Z3618,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1401,(R u105 Z2102 105),(R u118 Z2784 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2791,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z647,Z3639,Z647,Z647⟩,Z1407,(R u41 Z2120 41)⟩,⟨⟨Z174,(R u127 Z3031 127),Z174,Z174⟩,⟨Z923,Z3824,Z923,Z923⟩,Z1558,Z2260⟩,⟨⟨Z309,(R u127 Z3249 127),Z309,Z309⟩,Z1077,Z1822,(R Z2405 u63 63)⟩,⟨⟨Z517,Z3446,Z517,Z517⟩,Z1244,Z1994,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z2827 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z704,Z3679,Z704,Z704⟩,Z1432,Z2169⟩,⟨⟨Z190,(R Z3073 u64 64),Z190,Z190⟩,⟨Z969,Z3853,Z969,Z969⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u41 Z2288 41)⟩,⟨⟨Z333,Z3325,Z333,Z333⟩,(R u118 Z1134 118),Z1859,(R u127 Z2427 127)⟩,⟨⟨Z556,Z3496,Z556,Z556⟩,(R u89 Z1277 89),Z2017,Z2643⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2870 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z741,Z3730,Z741,Z741⟩,(R u25 Z1460 25),(R u105 Z2207 105)⟩,⟨⟨(R u65 Z238 65),Z3105,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1009,Z3871,Z1009,Z1009⟩,Z1753,Z2326⟩,⟨⟨(R u6 Z354 6),Z3372,(R u6 Z354 6),(R u6 Z354 6)⟩,(R Z1172 u24 24),(R Z1896 u33 33),(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R Z587 u16 16),Z3528,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1321 89),Z2060,(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨⟨Z150,Z2985,Z150,Z150⟩,⟨(R (R Z774 u80 80) u95 95),Z3767,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,Z1536,Z2236⟩,⟨⟨(R u6 Z265 6),Z3158,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R Z1039 u116 116),Z3903,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1789 u33 33),Z2375⟩,⟨⟨(R Z480 u9 9),Z3418,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1228,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u49 Z2532 49)⟩,⟨⟨(R Z614 u80 80),Z3582,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1366,Z2076,(R u118 Z2773 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z654,Z3651,Z654,Z654⟩,Z1412,(R u41 Z2127 41)⟩,⟨⟨Z178,Z3035,Z178,Z178⟩,⟨(R Z933 u81 81),Z3828,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1570,Z2264⟩,⟨⟨Z316,(R (R u127 (R Z3260 u95 95) 127) u128 128),Z316,Z316⟩,Z1084,Z1834,Z2412⟩,⟨⟨Z529,Z3452,Z529,Z529⟩,Z1248,(R Z1999 u40 40),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z88,(R u127 Z2831 127),Z88,Z88⟩,⟨(R (R Z719 u70 70) u80 80),Z3686,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,Z1436,(R u41 Z2173 41)⟩,⟨⟨Z194,(R Z3077 u64 64),Z194,Z194⟩,⟨Z980,Z3857,Z980,Z980⟩,Z1712,(R u41 Z2295 41)⟩,⟨⟨Z340,Z3331,Z340,Z340⟩,Z1148,(R Z1867 u116 116),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨(R Z564 u73 73),Z3505,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1291 25),Z2021,Z2647⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2957,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z745 u16 16),Z3753,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1478 89),(R u105 Z2211 105)⟩,⟨⟨(R u6 Z250 6),(R (R Z3127 u57 57) u63 63),(R u6 Z250 6),(R u6 Z250 6)⟩,⟨(R Z1014 u24 24),Z3875,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1757,Z2363⟩,⟨⟨Z389,Z3384,Z389,Z389⟩,Z1180,Z1901,(R u49 Z2495 49)⟩,⟨⟨(R Z591 u16 16),Z3536,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1340,Z2064,(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z154,(R Z2993 u121 121),Z154,Z154⟩,⟨Z895,Z3774,Z895,Z895⟩,Z1540,Z2240⟩,⟨⟨(R u6 Z269 6),(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1044,Z3909,Z1044,Z1044⟩,Z1798,Z2379⟩,⟨⟨Z496,Z3425,Z496,Z496⟩,Z1232,(R u118 Z1956 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,(R u89 Z1381 89),Z2080,(R u118 Z2777 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2816,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z666 u73 73),Z3656,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1418,(R u105 Z2146 105)⟩,⟨⟨Z182,Z3045,Z182,Z182⟩,⟨Z942,Z3832,Z942,Z942⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2268⟩,⟨⟨Z320,Z3317,Z320,Z320⟩,(R Z1094 u81 81),(R Z1841 u40 40),(R u127 Z2416 127)⟩,⟨⟨(R Z538 u9 9),Z3460,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1252,Z2003,Z2635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2840,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z723 u70 70) u80 80),Z3701,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,Z1440,(R u41 Z2183 41)⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3088,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R Z988 u81 81),Z3862,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1729,(R u105 Z2308 105)⟩,⟨⟨Z344,Z3339,Z344,Z344⟩,Z1164,Z1871,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z569,Z3512,Z569,Z569⟩,(R u25 Z1298 25),Z2025,Z2681⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2962,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z749 u16 16),Z3758,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1491 89),Z2228⟩,⟨⟨(R u6 Z257 6),(R u127 Z3135 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1018,Z3879,Z1018,Z1018⟩,(R Z1763 u97 97),Z2367⟩,⟨⟨(R Z402 u70 70),Z3394,(R Z402 u70 70),(R Z402 u70 70)⟩,Z1187,Z1912,(R u113 Z2511 113)⟩,⟨⟨Z599,Z3555,Z599,Z599⟩,(R u25 Z1344 25),Z2068,(R u118 Z2762 118)⟩⟩,⟨⟨⟨Z158,(R Z2997 u121 121),Z158,Z158⟩,⟨Z899,Z3787,Z899,Z899⟩,Z1544,Z2245⟩,⟨⟨Z300,Z3191,Z300,Z300⟩,⟨Z1056,Z3915,Z1056,Z1056⟩,Z1809,Z2384⟩,⟨⟨Z500,Z3433,Z500,Z500⟩,Z1236,(R u118 Z1967 118),(R u49 Z2577 49)⟩,⟨⟨Z632,Z3615,Z632,Z632⟩,Z1394,(R u41 Z2090 41),(R u118 Z2781 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z671,Z3666,Z671,Z671⟩,Z1428,(R u105 Z2150 105)⟩,⟨⟨Z186,Z3066,Z186,Z186⟩,⟨(R Z960 u17 17),Z3848,(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2272⟩,⟨⟨Z329,Z3321,Z329,Z329⟩,(R u118 Z1125 118),Z1846,Z2423⟩,⟨⟨Z546,Z3488,Z546,Z546⟩,(R u25 Z1261 25),Z2013,Z2639⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z737,Z3708,Z737,Z737⟩,Z1444,(R u105 Z2197 105)⟩,⟨⟨(R u65 Z231 65),(R Z3101 u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z997,Z3866,Z997,Z997⟩,Z1749,(R u105 Z2315 105)⟩,⟨⟨Z348,Z3347,Z348,Z348⟩,Z1168,Z1879,Z2472⟩,⟨⟨Z580,Z3522,Z580,Z580⟩,(R u89 Z1317 89),Z2029,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z146,(R Z2970 u57 57),Z146,Z146⟩,⟨Z768,Z3762,Z768,Z768⟩,Z1529,Z2232⟩,⟨⟨(R u6 Z261 6),(R u127 Z3145 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z3897,Z1032,Z1032⟩,Z1772,Z2371⟩,⟨⟨Z470,Z3412,Z470,Z470⟩,Z1197,(R Z1922 u97 97),(R u49 Z2525 49)⟩,⟨⟨Z606,Z3561,Z606,Z606⟩,(R u25 Z1354 25),Z2072,(R u118 Z2769 118)⟩⟩,⟨⟨⟨Z162,(R (R Z3020 u57 57) u63 63),Z162,Z162⟩,⟨(R Z908 u17 17),Z3803,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1549,Z2256⟩,⟨⟨Z305,(R u118 Z3202 118),Z305,Z305⟩,Z1070,(R Z1817 u97 97),Z2391⟩,⟨⟨Z504,Z3439,Z504,Z504⟩,Z1240,Z1989,(R u49 Z2588 49)⟩,⟨⟨(R Z640 u9 9),Z3619,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1402,(R u105 Z2106 105),(R u118 Z2785 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)
