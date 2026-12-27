import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847527) (lf 57349) (lf 57349)) (node (lf 51131384569877) (lf 14093884494345342271550) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228309015) (lf 3244399) (lf 4228309015) (lf 4228309015)) (lf 122609439694991)) (node (node (lf 1138699) (lf 1957999) (lf 1138699) (lf 1138699)) (node (lf 10773348927599102173188) (lf 3358987) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 11658617006051033448476) (lf 6376054855)) (node (node (lf 43431850270727) (lf 13724918087123332661300) (lf 43431850270727) (lf 43431850270727)) (node (lf 58827026554891) (lf 3522857) (lf 58827026554891) (lf 58827026554891)) (lf 55531042054213) (lf 14967087323)) (node (node (lf 954848893111279748) (lf 69827377979483) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 131404458746027) (lf 3244363) (lf 131404458746027) (lf 131404458746027)) (lf 43435877294091) (lf 123710025162959))) (node (node (node (lf 9463472261) (lf 15369576617) (lf 9463472261) (lf 9463472261)) (node (lf 34636696870935) (lf 141304359002361) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515577) (lf 3211639) (lf 1515577) (lf 1515577)) (lf 132505178595529)) (node (node (lf 13624270987) (lf 69826438094895) (lf 13624270987) (lf 13624270987)) (node (lf 25841275035655) (lf 3178773) (lf 25841275035655) (lf 25841275035655)) (lf 139100905906333) (lf 9076798002144061472918)) (node (node (lf 96217938927759) (lf 69827109511255) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124898341) (lf 3522863) (lf 33538124898341) (lf 33538124898341)) (lf 117111747289221) (lf 53332555767885)) (node (node (lf 118209782161559) (lf 139105067032763) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702673) (lf 3227987) (lf 11879702673) (lf 11879702673)) (lf 129207314768011) (lf 1843297))) (node (node (node (lf 4765048839) (lf 8255299691) (lf 4765048839) (lf 4765048839)) (node (lf 10671546511) (lf 141303956250849) (lf 10671546511) (lf 10671546511)) (node (lf 12416524441) (lf 3309947) (lf 12416524441) (lf 12416524441)) (lf 745557)) (node (node (lf 42333143965709) (lf 140203773452463) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875364007) (lf 3522841) (lf 127005875364007) (lf 127005875364007)) (lf 17114325175) (lf 66526963769369)) (node (node (lf 149534722342924) (lf 140204310323383) (lf 149534722342924) (lf 149534722342924)) (node (lf 103915460059301) (lf 3522871) (lf 103915460059301) (lf 103915460059301)) (lf 12027736550504451858438) (lf 139103322218709)) (node (node (lf 10330573028832560988180) (lf 68726792364093) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1499317) (lf 3391835) (lf 1499317) (lf 1499317)) (lf 100344827939107644646129676) (lf 876645))) (node (node (node (lf 92919001325703) (lf 62129722712109) (lf 92919001325703) (lf 92919001325703)) (node (lf 1253521) (lf 3350935) (lf 1253521) (lf 1253521)) (node (lf 12685107371) (lf 1179664) (lf 12685107371) (lf 12685107371)) (lf 102762974726248130400518164)) (node (node (lf 112710479126669) (lf 17248952559) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 3522847) (lf 97318121824393) (lf 97318121824393)) (lf 1564849) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 1693419988130136120) (lf 1220629) (lf 1220629)) (node (lf 61027123585063) (lf 3195205) (lf 61027123585063) (lf 61027123585063)) (lf 180325813133380) (lf 53332690001999)) (node (node (lf 10404369013426366930954) (lf 1153060609204125884) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685090997) (lf 3195235) (lf 12685090997) (lf 12685090997)) (lf 61029271330887) (lf 1876165)))) (node (node (node (node (lf 1106053) (lf 16577781927) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 140204578889951) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7986405399) (lf 3375473) (lf 7986405399) (lf 7986405399)) (lf 131405532684431)) (node (node (lf 5033271307) (lf 69826572574823) (lf 5033271307) (lf 5033271307)) (node (lf 125905692598437) (lf 3490059) (lf 125905692598437) (lf 125905692598437)) (lf 16980091067) (lf 7986667543)) (node (node (lf 25840603750411) (lf 139104933028021) (lf 25840603750411) (lf 25840603750411)) (node (lf 102816082665643) (lf 3309867) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128261) (lf 14967070923)) (node (node (lf 1237015) (lf 69827243630683) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 3391821) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278475) (lf 140202699612367))) (node (node (node (lf 11074117765) (lf 16711753897) (lf 11074117765) (lf 11074117765)) (node (lf 52231030431771) (lf 141304358969585) (lf 52231030431771) (lf 52231030431771)) (node (lf 31339638497305) (lf 3342711) (lf 31339638497305) (lf 31339638497305)) (lf 123709085556937)) (node (node (lf 7453250302387237781643) (lf 132507192090831) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 56627600613383) (lf 3326229) (lf 56627600613383) (lf 56627600613383)) (lf 69823216705583) (lf 53332287348761)) (node (node (lf 113810124955787) (lf 69826975162455) (lf 113810124955787) (lf 113810124955787)) (node (lf 59927477723179) (lf 3277107) (lf 59927477723179) (lf 59927477723179)) (lf 1630279) (lf 53332555702301)) (node (node (lf 819742003801809030) (lf 1144052860663316666) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132503030833321) (lf 3391829) (lf 132503030833321) (lf 132503030833321)) (lf 59928551710789) (lf 1585320401457348696))) (node (node (node (lf 11208302727) (lf 8255266859) (lf 11208302727) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 9482770506747171700960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531963) (lf 3416479) (lf 1531963) (lf 1531963)) (lf 1794261)) (node (node (lf 42334217674757) (lf 9372026984762366017710) (lf 42334217674757) (lf 42334217674757)) (node (lf 1035927981128999046) (lf 3326235) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 105015911243935) (lf 136904298930391)) (node (node (lf 18253750286) (lf 1117028512710705334) (lf 18253750286) (lf 18253750286)) (node (lf 6936768500368374268044) (lf 3391803) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 113812943986823) (lf 139103053717709)) (node (node (lf 14563877015) (lf 14020088513050138345532) (lf 14563877015) (lf 14563877015)) (node (lf 1482805) (lf 3211615) (lf 1482805) (lf 1482805)) (lf 112713566560397) (lf 1925349))) (node (node (node (lf 92918464454789) (lf 68727060930661) (lf 92918464454789) (lf 92918464454789)) (node (lf 1008893188419813520) (lf 3449251) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12550758555) (lf 1376296) (lf 12550758555) (lf 12550758555)) (lf 14832804037)) (node (node (lf 112711552835717) (lf 17248952497) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653541) (lf 3309861) (lf 11879653541) (lf 11879653541)) (lf 17248526521) (lf 9150593986187708924056)) (node (node (lf 46730922074117) (lf 17249018103) (lf 46730922074117) (lf 46730922074117)) (node (lf 11142328850567594852390) (lf 3342661) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14564270279) (lf 53332689936415)) (node (node (lf 981886983952629915) (lf 69827243728959) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058213) (lf 3342691) (lf 12685058213) (lf 12685058213)) (lf 12322920480632667160590) (lf 15369543845)))) (node (node (node (node (lf 1089541) (lf 16711999689) (lf 1089541) (lf 1089541)) (node (lf 14832345243) (lf 140204578693311) (lf 14832345243) (lf 14832345243)) (node (lf 16577405111) (lf 3482023) (lf 16577405111) (lf 16577405111)) (lf 8781650092566125297806)) (node (node (lf 5033385995) (lf 69826572574767) (lf 5033385995) (lf 5033385995)) (node (lf 125906229502117) (lf 3211535) (lf 125906229502117) (lf 125906229502117)) (lf 12685058221) (lf 16577667287)) (node (node (lf 43433863536647) (lf 139104664461493) (lf 43433863536647) (lf 43433863536647)) (node (lf 129205167038635) (lf 3457325) (lf 129205167038635) (lf 129205167038635)) (lf 11953940565910847266820) (lf 16846119067)) (node (node (lf 47830433718279) (lf 13946306041455445753914) (lf 47830433718279) (lf 47830433718279)) (node (lf 8781505959233624260750) (lf 3359055) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12175328519691929477130) (lf 122609976598687))) (node (node (node (lf 13221798021) (lf 1117019166727536808) (lf 13221798021) (lf 13221798021)) (node (lf 52231030431759) (lf 17249067249) (lf 52231030431759) (lf 52231030431759)) (node (lf 11511308765289750364200) (lf 3449251) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 132505178579089)) (node (node (lf 42332338626571) (lf 132507192058031) (lf 42332338626571) (lf 42332338626571)) (node (lf 10847144912192706764806) (lf 3277079) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216672799) (lf 53332287332425)) (node (node (lf 113811198697607) (lf 13798705064517816729654) (lf 113811198697607) (lf 113811198697607)) (node (lf 59926403915789) (lf 3424565) (lf 59926403915789) (lf 59926403915789)) (lf 56630687899719) (lf 68725718491165)) (node (node (lf 963870386419851398) (lf 68727732084845) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16174686377) (lf 3359063) (lf 16174686377) (lf 16174686377)) (lf 59929625468997) (lf 15101321437))) (node (node (node (lf 13355835527) (lf 16040943819) (lf 13355835527) (lf 13355835527)) (node (lf 1302681) (lf 3219847) (lf 1302681) (lf 1302681)) (node (lf 4228341803) (lf 3539325) (lf 4228341803) (lf 4228341803)) (lf 5973385285)) (node (node (lf 81000834017453136196747268) (lf 9372022478413690945710) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1333096278779019300) (lf 3473693) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 140200551833775) (lf 123709622493385)) (node (node (lf 11879456911) (lf 66528440393785) (lf 11879456911) (lf 11879456911)) (node (lf 846771849111306380) (lf 3178813) (lf 846771849111306380) (lf 846771849111306380)) (lf 1035945575462789254) (lf 8265136760400524181660)) (node (node (lf 17044376608779) (lf 139105067245757) (lf 17044376608779) (lf 17044376608779)) (node (lf 7852204085) (lf 3375457) (lf 7852204085) (lf 7852204085)) (lf 990906280989769924) (lf 7852630117))) (node (node (node (lf 110512261111941) (lf 68727060930605) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528357437477) (lf 3514795) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 1671244) (lf 1548349) (lf 1548349)) (lf 14295802005)) (node (node (lf 7527046286980976582794) (lf 68727597867109) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6789194545579406164104) (lf 3260711) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1515697) (lf 6241869851)) (node (node (lf 46732801122309) (lf 16712114393) (lf 46732801122309) (lf 46732801122309)) (node (lf 91277957943849737030778894) (lf 3293511) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14027399365) (lf 69825364451359)) (node (node (lf 15944730714125) (lf 69826975227999) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443154597) (lf 3424615) (lf 16443154597) (lf 16443154597)) (lf 122609573945547) (lf 7449927719)))) (node (node (node (node (lf 2483200005) (lf 16175112393) (lf 2483200005) (lf 2483200005)) (node (lf 14832345229) (lf 9445881521099733975230) (lf 14832345229) (lf 14832345229)) (node (lf 12282290327) (lf 3195253) (lf 12282290327) (lf 12282290327)) (lf 123709085573325)) (node (node (lf 10403029131) (lf 61030076637231) (lf 10403029131) (lf 10403029131)) (node (lf 1026919682362613892) (lf 3440913) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980091053) (lf 14967038103)) (node (node (lf 96216999387275) (lf 1117027413064843444) (lf 96216999387275) (lf 96216999387275)) (node (lf 837765199746654346) (lf 3408175) (lf 837765199746654346) (lf 837765199746654346)) (lf 112713432342661) (lf 68725987057755)) (node (node (lf 10256777044238889312262) (lf 140204713140443) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132503030849709) (lf 3490127) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455051) (lf 9371954918371161194654))) (node (node (node (lf 2617368583) (lf 7449976939) (lf 2617368583) (lf 2617368583)) (node (lf 10551960982613777399822) (lf 17249050873) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416622761) (lf 3187075) (lf 12416622761) (lf 12416622761)) (lf 8855446076609906966672)) (node (node (lf 15944059559941) (lf 140203773485263) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 3408153) (lf 127005338443943) (lf 127005338443943)) (lf 12819325087) (lf 48933972287513)) (node (node (lf 7600842271574581174410) (lf 140204444672183) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11068532857727317475340) (lf 3359031) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 47834057990151) (lf 139103053766861)) (node (node (lf 48932092846103) (lf 68727731888189) (lf 48932092846103) (lf 48932092846103)) (node (lf 450613) (lf 3178841) (lf 450613) (lf 450613)) (lf 12249124504285601153092) (lf 17248821469))) (node (node (node (lf 7305658333200028598407) (lf 15772246187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1286297) (lf 3285391) (lf 1286297) (lf 1286297)) (node (lf 8254873643) (lf 3441023) (lf 8254873643) (lf 8254873643)) (lf 6241820693)) (node (node (lf 112710479093899) (lf 202317723713644) (lf 112710479093899) (lf 112710479093899)) (node (lf 162731479343142) (lf 3408159) (lf 162731479343142) (lf 162731479343142)) (lf 12819341489) (lf 136903762026649)) (node (node (lf 14026940557) (lf 1693419988264583224) (lf 14026940557) (lf 14026940557)) (node (lf 34637770743823) (lf 3326271) (lf 34637770743823) (lf 34637770743823)) (lf 1477229061188665412) (lf 1826911)) (node (node (lf 32437673615371) (lf 1153060609606975676) (lf 32437673615371) (lf 32437673615371)) (node (lf 3557072917) (lf 3490145) (lf 3557072917) (lf 3557072917)) (lf 990904631520952460) (lf 7852564517))) (node (node (node (lf 7379382255801213173892) (lf 59930162339885) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357404677) (lf 3383707) (lf 55528357404677) (lf 55528357404677)) (node (lf 33538661785629) (lf 2031736) (lf 33538661785629) (lf 33538661785629)) (lf 6376071255)) (node (node (lf 25839664226315) (lf 66528305913909) (lf 25839664226315) (lf 25839664226315)) (node (lf 58827026571307) (lf 3408169) (lf 58827026571307) (lf 58827026571307)) (lf 1613893) (lf 8255135819)) (node (node (lf 99516071190661) (lf 16711884985) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403519221903) (lf 3424585) (lf 131403519221903) (lf 131403519221903)) (lf 7969930299079227113608) (lf 105785658228184424664186958)) (node (node (lf 51129237069837) (lf 14093884496544902529118) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228325431) (lf 3457387) (lf 4228325431) (lf 4228325431)) (lf 122609573945487) (lf 1958119))))) (node (node (node (node (node (lf 90117) (lf 16040911047) (lf 90117) (lf 90117)) (node (lf 51131384569869) (lf 115457101795695841518534718) (lf 51131384569869) (lf 51131384569869)) (node (lf 7986470967) (lf 3260783) (lf 7986470967) (lf 7986470967)) (lf 131405532717199)) (node (node (lf 1006739467) (lf 69826572574827) (lf 1006739467) (lf 1006739467)) (node (lf 10773348927599370608644) (lf 3391755) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11658900734477227950124) (lf 6376054807)) (node (node (lf 25840603766799) (lf 13724936101521842143284) (lf 25840603766799) (lf 25840603766799)) (node (lf 10994736874783114616842) (lf 3162411) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 46734143692805) (lf 14832853195)) (node (node (lf 954862087519273109) (lf 69827377979451) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 131403384971407) (lf 3260747) (lf 131403384971407) (lf 131403384971407)) (lf 58829979623499) (lf 140202833862871))) (node (node (node (lf 11074084997) (lf 16712081609) (lf 11074084997) (lf 11074084997)) (node (lf 52228882915351) (lf 141304359002353) (lf 52228882915351) (lf 52228882915351)) (node (lf 31339772715033) (lf 3252619) (lf 31339772715033) (lf 31339772715033)) (lf 114912858284177)) (node (node (lf 11476885643) (lf 110621361578709332567834670) (lf 11476885643) (lf 11476885643)) (node (lf 56628003282983) (lf 3195157) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 1777753)) (node (node (lf 113810124972175) (lf 69827109511223) (lf 113810124972175) (lf 113810124972175)) (node (lf 24741897609229) (lf 3162419) (lf 24741897609229) (lf 24741897609229)) (lf 125907840311429) (lf 68725987057749)) (node (node (lf 100615985488007) (lf 140204578791643) (lf 100615985488007) (lf 100615985488007)) (node (lf 16174686383) (lf 3277139) (lf 16174686383) (lf 16174686383)) (lf 1053962173263995018) (lf 53332690051161))) (node (node (node (lf 9666409167489918418951) (lf 7449960523) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 14966579351) (lf 17249018097) (lf 14966579351) (lf 14966579351)) (node (lf 16711622825) (lf 3342715) (lf 16711622825) (lf 16711622825)) (lf 745559)) (node (node (lf 42334217707533) (lf 131407143362735) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338427527) (lf 3244315) (lf 127005338427527) (lf 127005338427527)) (lf 12819226783) (lf 66526426767385)) (node (node (lf 149534722342924) (lf 140204310192311) (lf 149534722342924) (lf 149534722342924)) (node (lf 95119232770189) (lf 3178809) (lf 95119232770189) (lf 95119232770189)) (lf 12027736550504854511622) (lf 139103322218701)) (node (node (lf 1261056277933662230) (lf 14020088513050675347548) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1532085) (lf 3473755) (lf 1532085) (lf 1532085)) (lf 12249124504285601103884) (lf 876647))) (node (node (node (lf 110511187370119) (lf 68726792478797) (lf 110511187370119) (lf 110511187370119)) (node (lf 15100747921) (lf 3391749) (lf 15100747921) (lf 15100747921)) (node (lf 16845873339) (lf 1245208) (lf 16845873339) (lf 16845873339)) (lf 14832836821)) (node (node (lf 112711552868493) (lf 16175194321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653543) (lf 3178789) (lf 11879653543) (lf 11879653543)) (lf 2105535) (lf 9150593986187843240088)) (node (node (lf 15944596496389) (lf 16712130805) (lf 15944596496389) (lf 15944596496389)) (node (lf 61026049777679) (lf 3227973) (lf 61026049777679) (lf 61026049777679)) (lf 13490512069) (lf 69825498701911)) (node (node (lf 10404369013426501148682) (lf 2089087) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416622757) (lf 3228003) (lf 12416622757) (lf 12416622757)) (lf 52232104501263) (lf 1876133)))) (node (node (node (node (lf 1138821) (lf 16712081639) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 140204578889919) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 93696104730989123407757334) (lf 3408241) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8781650092566125297862)) (node (node (lf 1812062219) (lf 62129856897103) (lf 1812062219) (lf 1812062219)) (node (lf 99517145063557) (lf 3522827) (lf 99517145063557) (lf 99517145063557)) (lf 103916399599773) (lf 103367511432038939215052822)) (node (node (lf 43432789794827) (lf 136905641205941) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218878664843) (lf 3326251) (lf 96218878664843) (lf 96218878664843)) (lf 55530505150469) (lf 16846151899)) (node (node (lf 17044108140551) (lf 69827243499579) (lf 17044108140551) (lf 17044108140551)) (node (lf 8781442908838841073806) (lf 3457357) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 58829979607051) (lf 122610245034143))) (node (node (node (lf 13221601413) (lf 1117024664420122824) (lf 13221601413) (lf 13221601413)) (node (lf 34636696838159) (lf 141304358969569) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524279119913) (lf 3375481) (lf 66524279119913) (lf 66524279119913)) (lf 132505178579145)) (node (node (lf 1155085) (lf 132507192090799) (lf 1155085) (lf 1155085)) (node (lf 30239724199943) (lf 3162391) (lf 30239724199943) (lf 30239724199943)) (lf 69823216705567) (lf 66526426882121)) (node (node (lf 113811198697611) (lf 69826975162423) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926403964941) (lf 3309875) (lf 59926403964941) (lf 59926403964941)) (lf 47834058006599) (lf 68725987057693)) (node (node (lf 963857191877664902) (lf 1135045110511911098) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879686289) (lf 3424597) (lf 11879686289) (lf 11879686289)) (lf 42336231399437) (lf 193520556818524))) (node (node (node (lf 13355786375) (lf 7181262891) (lf 13355786375) (lf 13355786375)) (node (lf 10671595673) (lf 3162371) (lf 10671595673) (lf 10671595673)) (node (lf 4094124075) (lf 3441021) (lf 4094124075) (lf 4094124075)) (lf 1794263)) (node (node (lf 42334217805837) (lf 8855513644349823500462) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 3375389) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551866543) (lf 136903762043081)) (node (node (lf 18253750284) (lf 1144050110474928310) (lf 18253750284) (lf 18253750284)) (node (lf 846773498580123812) (lf 3473723) (lf 846773498580123812) (lf 846773498580123812)) (lf 127008023109831) (lf 121510330736797)) (node (node (lf 14563877013) (lf 114852565098911132447113276) (lf 14563877013) (lf 14563877013)) (node (lf 4094107701) (lf 3244383) (lf 4094107701) (lf 4094107701)) (lf 121509793849485) (lf 1925351))) (node (node (node (lf 110510650499205) (lf 62129722662989) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351717) (lf 3457285) (lf 1351717) (lf 1351717)) (node (lf 16845856939) (lf 1409068) (lf 16845856939) (lf 16845856939)) (lf 16443482325)) (node (node (lf 112711552966797) (lf 16174948529) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524453) (lf 3326245) (lf 12416524453) (lf 12416524453)) (lf 1548465) (lf 1794139)) (node (node (lf 29139004465157) (lf 16712130777) (lf 29139004465157) (lf 29139004465157)) (node (lf 11142328842320922066958) (lf 3162439) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 119310502125705) (lf 69825498701855)) (node (node (lf 981886983818403978) (lf 69827243663455) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685058197) (lf 3391845) (lf 12685058197) (lf 12685058197)) (lf 12322920488879339945998) (lf 1892455)))) (node (node (node (node (lf 1409392645) (lf 16711999657) (lf 1409392645) (lf 1409392645)) (node (lf 10537312397) (lf 140204310257855) (lf 10537312397) (lf 10537312397)) (node (lf 12819292327) (lf 3506545) (lf 12819292327) (lf 12819292327)) (lf 8781650092566125265038)) (node (node (lf 5033517067) (lf 62129856700463) (lf 5033517067) (lf 5033517067)) (node (lf 125905692565637) (lf 3326223) (lf 125905692565637) (lf 125905692565637)) (lf 12685058205) (lf 14564384919)) (node (node (lf 43433863667727) (lf 139104664330421) (lf 43433863667727) (lf 43433863667727)) (node (lf 129204227498123) (lf 3506477) (lf 129204227498123) (lf 129204227498123)) (lf 11953940565911115702276) (lf 9224371956933029609626)) (node (node (lf 30238650327047) (lf 13946297033705294348346) (lf 30238650327047) (lf 30238650327047)) (node (lf 97318524526761) (lf 3408207) (lf 97318524526761) (lf 97318524526761)) (lf 12175328519692063694858) (lf 140202699579551))) (node (node (node (lf 7231862348606289805445) (lf 1117024664419893416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10551816850382935736334) (lf 17249067233) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12416639145) (lf 3473785) (lf 12416639145) (lf 12416639145)) (lf 132506252353737)) (node (node (lf 24740957888523) (lf 140203907735759) (lf 24740957888523) (lf 24740957888523)) (node (lf 10847144912193109417990) (lf 3293463) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 69823216607263) (lf 66526963769429)) (node (node (lf 113811198828687) (lf 13798732086115580952630) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723149) (lf 3473717) (lf 59927477723149) (lf 59927477723149)) (lf 47833655336967) (lf 105181121517887267174711324)) (node (node (lf 1253401) (lf 68727732084797) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 3408215) (lf 132503030800529) (lf 132503030800529)) (lf 51132458639373) (lf 15101321425))) (node (node (node (lf 11208417415) (lf 16040943787) (lf 11208417415) (lf 11208417415)) (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 4228341787) (lf 3359103) (lf 4228341787) (lf 4228341787)) (lf 5973385237)) (node (node (lf 95117487743115) (lf 1974385) (lf 95117487743115) (lf 95117487743115)) (node (lf 1333096278779019300) (lf 3490077) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 140200551833759) (lf 136904298930389)) (node (node (lf 14026940559) (lf 66528440164409) (lf 14026940559) (lf 14026940559)) (node (lf 846773498580074636) (lf 3244349) (lf 846773498580074636) (lf 846773498580074636)) (lf 1035945575865442438) (lf 9298167940976811344028)) (node (node (lf 32437673631771) (lf 139105067049149) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074917) (lf 3408225) (lf 4094074917) (lf 4094074917)) (lf 8117504253868195217548) (lf 7315693637))) (node (node (node (lf 110512261177481) (lf 62129722466349) (lf 110512261177481) (lf 110512261177481)) (node (lf 29139809902597) (lf 3522821) (lf 29139809902597) (lf 29139809902597)) (node (lf 33539064438813) (lf 1687630) (lf 33539064438813) (lf 33539064438813)) (lf 16443416725)) (node (node (lf 7527046286980976582788) (lf 68727597867093) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1400875) (lf 3309863) (lf 1400875) (lf 1400875)) (lf 2105529) (lf 6376087627)) (node (node (lf 10182981059645284720644) (lf 16712114361) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318524510351) (lf 3342663) (lf 97318524510351) (lf 97318524510351)) (lf 14564270277) (lf 52232641437727)) (node (node (lf 33537051025429) (lf 69826975227967) (lf 33537051025429) (lf 33537051025429)) (node (lf 16443154581) (lf 3539303) (lf 16443154581) (lf 16443154581)) (lf 131405666967755) (lf 7986798663)))) (node (node (node (node (lf 4630683653) (lf 16175112361) (lf 4630683653) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 9445881521099197104318) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16577388711) (lf 3277173) (lf 16577388711) (lf 16577388711)) (lf 132505178595533)) (node (node (lf 11476770955) (lf 69826438291535) (lf 11476770955) (lf 11476770955)) (node (lf 1026919682631049348) (lf 3457297) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16980091037) (lf 16577650887)) (node (node (lf 113809185431691) (lf 1135041811574325428) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053944578930204810) (lf 3440943) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125908377215173) (lf 53332555816989)) (node (node (lf 10256777044239291965446) (lf 140204713140411) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11879702697) (lf 3539279) (lf 11879702697) (lf 11879702697)) (lf 129207314784459) (lf 9371954918371161129118))) (node (node (node (lf 4764852231) (lf 8255283307) (lf 4764852231) (lf 4764852231)) (node (lf 10551960982613777367054) (lf 141304224686305) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12416622745) (lf 3219847) (lf 12416622745) (lf 12416622745)) (lf 8855446076609906933904)) (node (node (lf 24740152582149) (lf 140203773485231) (lf 24740152582149) (lf 24740152582149)) (node (lf 100616656707719) (lf 3424537) (lf 100616656707719) (lf 100616656707719)) (lf 17114325179) (lf 66526426865689)) (node (node (lf 7600842271574581174406) (lf 136905775440087) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11068532865973856059404) (lf 3424567) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 56630151012359) (lf 121510733389981)) (node (node (lf 48932092846101) (lf 68727329366109) (lf 48932092846101) (lf 48932092846101)) (node (lf 483381) (lf 3211609) (lf 483381) (lf 483381)) (lf 12249052438445024641036) (lf 15101272273))) (node (node (node (lf 84122371432583) (lf 1126030764498567338) (lf 84122371432583) (lf 84122371432583)) (node (lf 15100780697) (lf 3293443) (lf 15100780697) (lf 15100780697)) (node (lf 8254873627) (lf 3473791) (lf 8254873627) (lf 8254873627)) (lf 7852433477)) (node (node (lf 112711552835723) (lf 202317723713644) (lf 112711552835723) (lf 112711552835723)) (node (lf 162731479343140) (lf 3440927) (lf 162731479343140) (lf 162731479343140)) (lf 1564861) (lf 136904298930377)) (node (node (lf 11879456905) (lf 13872496543863466033208) (lf 11879456905) (lf 11879456905)) (node (lf 61027123585067) (lf 3350935) (lf 61027123585067) (lf 61027123585067)) (lf 1477229061188665412) (lf 53332690034767)) (node (node (lf 50029859659787) (lf 9445872513900345000124) (lf 50029859659787) (lf 50029859659787)) (node (lf 7852171301) (lf 3514795) (lf 7852171301) (lf 7852171301)) (lf 990906280989720716) (lf 6778560549))) (node (node (node (lf 7379454317793297612932) (lf 68726792233005) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528894275589) (lf 3424519) (lf 55528894275589) (lf 55528894275589)) (node (lf 68723570810925) (lf 2064508) (lf 68723570810925) (lf 68723570810925)) (lf 5973401671)) (node (node (lf 43431850270731) (lf 68727329300565) (lf 43431850270731) (lf 43431850270731)) (node (lf 58826892337163) (lf 3424553) (lf 58826892337163) (lf 58826892337163)) (lf 46734412161093) (lf 6107521051)) (node (node (lf 117108257235077) (lf 9445854497302812229816) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015105904807) (lf 3457353) (lf 105015105904807) (lf 105015105904807)) (lf 1663051) (lf 105785658223678075989245982)) (node (node (lf 51131384569883) (lf 14093884496544902529086) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825655847) (lf 3178861) (lf 3825655847) (lf 3825655847)) (lf 131405532717255) (lf 2023655))))) (node (node (node (node (node (lf 90119) (lf 16040911015) (lf 90119) (lf 90119)) (node (lf 10478020865789331144716) (lf 141304358953151) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3691307031) (lf 3285391) (lf 3691307031) (lf 3691307031)) (lf 131406606491847)) (node (node (lf 1812045835) (lf 62129856929871) (lf 1812045835) (lf 1812045835)) (node (lf 99517413531813) (lf 3440907) (lf 99517413531813) (lf 99517413531813)) (lf 12685107373) (lf 7986667591)) (node (node (lf 43432789811215) (lf 139104933028069) (lf 43432789811215) (lf 43432789811215)) (node (lf 10994736881380184383498) (lf 3244331) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55530236715013) (lf 16846135515)) (node (node (lf 954862087250813060) (lf 68727732002907) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 131403384938639) (lf 3293515) (lf 131403384938639) (lf 131403384938639)) (lf 50032947060747) (lf 140202833862863))) (node (node (node (lf 13221568645) (lf 16712081577) (lf 13221568645) (lf 13221568645)) (node (lf 34636696870927) (lf 141304359002337) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279136297) (lf 3277175) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353743)) (node (node (lf 13624369291) (lf 110621361574202983892762670) (lf 13624369291) (lf 13624369291)) (node (lf 30239321546759) (lf 3277077) (lf 30239321546759) (lf 30239321546759)) (lf 1564735) (lf 53332287348809)) (node (node (lf 113811198713999) (lf 66528440279127) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926403964965) (lf 3195187) (lf 59926403964965) (lf 59926403964965)) (lf 1026937276696404100) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 140204578791611) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879686313) (lf 3293523) (lf 11879686313) (lf 11879686313)) (lf 1053962173398212746) (lf 1585320401457348696))) (node (node (node (lf 9597689991) (lf 7449960491) (lf 9597689991) (lf 9597689991)) (node (lf 14966579343) (lf 17249018081) (lf 14966579343) (lf 14966579343)) (node (lf 16711622809) (lf 3375485) (lf 16711622809) (lf 16711622809)) (lf 185823505596500)) (node (node (lf 24740957888517) (lf 140203773255855) (lf 24740957888517) (lf 24740957888517)) (node (lf 1035927981531660455) (lf 3277083) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 17114325167) (lf 103972048137830297584173128)) (node (node (lf 149534722342924) (lf 135805189939383) (lf 149534722342924) (lf 149534722342924)) (node (lf 103915460059277) (lf 3211577) (lf 103915460059277) (lf 103915460059277)) (lf 118211393167559) (lf 123709890863261)) (node (node (lf 1261056277933662228) (lf 14020088513050675347516) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 1532087) (lf 3539291) (lf 1532087) (lf 1532087)) (lf 121510062301387) (lf 194620672491620))) (node (node (node (lf 110512261111943) (lf 68726792478765) (lf 110512261111943) (lf 110512261111943)) (node (lf 1843353) (lf 3416479) (lf 1843353) (lf 1843353)) (node (lf 12819325099) (lf 1277980) (lf 12819325099) (lf 12819325099)) (lf 14564368581)) (node (node (lf 95118293049477) (lf 16175194289) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416524455) (lf 3227941) (lf 12416524455) (lf 12416524455)) (lf 12685090993) (lf 9150562459341049888920)) (node (node (lf 29139004497941) (lf 136905775554777) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 3260741) (lf 61027123585039) (lf 61027123585039)) (lf 110514274869385) (lf 53332690001951)) (node (node (lf 102815008776331) (lf 69827243729007) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622741) (lf 3260771) (lf 12416622741) (lf 12416622741)) (lf 12322920488879339946054) (lf 16443547845)))) (node (node (node (node (lf 1138823) (lf 16175128777) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038557708) (lf 140204578824415) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819308727) (lf 3441009) (lf 12819308727) (lf 12819308727)) (lf 8191291231262545068174)) (node (node (lf 5033287691) (lf 62129856897071) (lf 5033287691) (lf 5033287691)) (node (lf 125906229469349) (lf 3178765) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 14967054551)) (node (node (lf 25840603750407) (lf 136905641074869) (lf 25840603750407) (lf 25840603750407)) (node (lf 129204361732267) (lf 3391789) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565911115726917) (lf 16846119115)) (node (node (lf 30238650343447) (lf 67627146502203) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651726) (lf 3490125) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12175328519692063703115) (lf 140202699612319))) (node (node (node (lf 11074183301) (lf 1117024664420122792) (lf 11074183301) (lf 11074183301)) (node (lf 52228882882575) (lf 17249067257) (lf 52228882882575) (lf 52228882882575)) (node (lf 66524279119897) (lf 3408249) (lf 66524279119897) (lf 66524279119897)) (lf 114912724066449)) (node (node (lf 15944059559947) (lf 140203907735783) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628003266567) (lf 3211543) (lf 56628003266567) (lf 56628003266567)) (lf 34638307647519) (lf 48934106505241)) (node (node (lf 96217938911367) (lf 69826975031351) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538124849165) (lf 3326259) (lf 33538124849165) (lf 33538124849165)) (lf 56630151028807) (lf 51132995575837)) (node (node (lf 963870386419859607) (lf 1144052309766652090) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16174686381) (lf 3473749) (lf 16174686381) (lf 16174686381)) (lf 59929625469003) (lf 193520556818520))) (node (node (node (lf 10134610055) (lf 109412288176133265261412394) (lf 10134610055) (lf 10134610055)) (node (lf 1302685) (lf 3187075) (lf 1302685) (lf 1302685)) (node (lf 4094124059) (lf 3473789) (lf 4094124059) (lf 4094124059)) (lf 14631485652)) (node (node (lf 81000833945388945089052676) (lf 9372026984762365821102) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 3391773) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 119311441666201)) (node (node (lf 9731956877) (lf 2039929) (lf 9731956877) (lf 9731956877)) (node (lf 792728653582860428) (lf 3506491) (lf 792728653582860428) (lf 792728653582860428)) (lf 118211393151111) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 14020088509751603462204) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639461) (lf 3293535) (lf 3825639461) (lf 3825639461)) (lf 121510062301325) (lf 15705358564))) (node (node (node (lf 92919001325701) (lf 62129722662957) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140078370853) (lf 3482023) (lf 29140078370853) (lf 29140078370853)) (node (lf 16845856923) (lf 1425454) (lf 16845856923) (lf 16845856923)) (lf 14832803989)) (node (node (lf 6346382602072256233604) (lf 1153054011731607728) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11342749833) (lf 3162407) (lf 11342749833) (lf 11342749833)) (lf 17248526513) (lf 6376104027)) (node (node (lf 46731190509573) (lf 16712130745) (lf 46731190509573) (lf 46731190509573)) (node (lf 11142328850567594852366) (lf 3211591) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 13490512009) (lf 69825364451407)) (node (node (lf 981886983952621706) (lf 69827243663423) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16443220149) (lf 3424613) (lf 16443220149) (lf 16443220149)) (lf 12322920488879339913230) (lf 7986864231)))) (node (node (node (node (lf 2483134469) (lf 15503794345) (lf 2483134469) (lf 2483134469)) (node (lf 14832345237) (lf 9445881521099734106334) (lf 14832345237) (lf 14832345237)) (node (lf 12819292311) (lf 3539313) (lf 12819292311) (lf 12819292311)) (lf 8781650092016033906830)) (node (node (lf 80396297311661228071944203) (lf 69826438324303) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1026919682631073957) (lf 3375377) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16980091061) (lf 14967038151)) (node (node (lf 81605370723237347941498886) (lf 134705544077493) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 129205167055019) (lf 3522861) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 1810525)) (node (node (lf 47830836371463) (lf 13946306040904549089338) (lf 47830836371463) (lf 47830836371463)) (node (lf 11879702701) (lf 3440975) (lf 11879702701) (lf 11879702701)) (lf 120410416455883) (lf 140202699514015))) (node (node (node (lf 1105927) (lf 1117024664285675688) (lf 1105927) (lf 1105927)) (node (lf 10551960965571011592206) (lf 141304224751857) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416639129) (lf 3506553) (lf 12416639129) (lf 12416639129)) (lf 132505178546321)) (node (node (lf 42333143932939) (lf 140203907735727) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617059377319) (lf 3326231) (lf 100617059377319) (lf 100617059377319)) (lf 11732696719070832541742) (lf 53332287332377)) (node (node (lf 6420178585566483398790) (lf 140204444672231) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11068316684945203691532) (lf 3506485) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 56629748359175) (lf 123709890977997)) (node (node (lf 31337759301653) (lf 68727732019293) (lf 31337759301653) (lf 31337759301653)) (node (lf 16174686353) (lf 3424599) (lf 16174686353) (lf 16174686353)) (lf 59928551661581) (lf 15101305049))) (node (node (node (lf 13355901063) (lf 16846250187) (lf 13355901063) (lf 13355901063)) (node (lf 1843359) (lf 3252619) (lf 1843359) (lf 1843359)) (node (lf 8254906427) (lf 3383707) (lf 8254906427) (lf 8254906427)) (lf 6241820741)) (node (node (lf 112709673787531) (lf 202317723713644) (lf 112709673787531) (lf 112709673787531)) (node (lf 162730472685604) (lf 3522845) (lf 162730472685604) (lf 162730472685604)) (lf 140200551768223) (lf 136903762026697)) (node (node (lf 9731940489) (lf 66528305946681) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 3309885) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9298167940976811278492)) (node (node (lf 50029859676187) (lf 139104664395965) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074901) (lf 3440993) (lf 4094074901) (lf 4094074901)) (lf 936861435992506508) (lf 7315693605))) (node (node (node (lf 110512261243017) (lf 68726792429645) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860077) (lf 1835104) (lf 68723570860077) (lf 68723570860077)) (lf 9003002018649834291348)) (node (node (lf 1171471) (lf 68727597867061) (lf 1171471) (lf 1171471)) (node (lf 32438747504683) (lf 3326247) (lf 32438747504683) (lf 32438747504683)) (lf 2105521) (lf 8255168603)) (node (node (lf 10182981059645553156100) (lf 17249018073) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318524477583) (lf 3375433) (lf 97318524477583) (lf 97318524477583)) (lf 13490495625) (lf 69825364418591)) (node (node (lf 51129237069845) (lf 69826975096895) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002857885867424645268) (lf 3391851) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 114912858300559) (lf 6912794663)))) (node (node (node (node (lf 4630814725) (lf 16711983305) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 9445881518900173848766) (lf 1302559) (lf 1302559)) (node (lf 16577388695) (lf 3309941) (lf 16577388695) (lf 16577388695)) (lf 114912858316945)) (node (node (lf 13624254603) (lf 69826438291503) (lf 13624254603) (lf 13624254603)) (node (lf 1368103) (lf 3490065) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 14430036119)) (node (node (lf 96216999387271) (lf 2023543) (lf 96216999387271) (lf 96216999387271)) (node (lf 1053944579064422538) (lf 3457327) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907571875973) (lf 51133398229021)) (node (node (lf 100615985504407) (lf 139105067163867) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524493969) (lf 3162451) (lf 97318524493969) (lf 97318524493969)) (lf 129206375243915) (lf 9371954918370892693662))) (node (node (node (lf 2617434119) (lf 7315742795) (lf 2617434119) (lf 2617434119)) (node (lf 10671579279) (lf 17249050865) (lf 10671579279) (lf 10671579279)) (node (lf 16711622837) (lf 3244411) (lf 16711622837) (lf 16711622837)) (lf 8855446076609772716176)) (node (node (lf 42332338626565) (lf 131407411798191) (lf 42332338626565) (lf 42332338626565)) (node (lf 127004935774343) (lf 3473689) (lf 127004935774343) (lf 127004935774343)) (lf 12819292335) (lf 66526963769417)) (node (node (lf 7600842271574514024582) (lf 136905775308983) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 90673421238057828838834188) (lf 3473719) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12027736550504854519879) (lf 139103053766813)) (node (node (lf 1261038683667218452) (lf 68727329366077) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 483383) (lf 3293529) (lf 483383) (lf 483383)) (lf 12249124496039062568972) (lf 9445746397716005191888))) (node (node (node (lf 92918464454791) (lf 68727060930667) (lf 92918464454791) (lf 92918464454791)) (node (lf 1286289) (lf 3318163) (lf 1286289) (lf 1286289)) (node (lf 94905178124558541550600218) (lf 3506559) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5704818709)) (node (node (lf 95117487743109) (lf 24696987758) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168335525) (lf 3473695) (lf 101716168335525) (lf 101716168335525)) (lf 17248542909) (lf 136904298930329)) (node (node (lf 14027202705) (lf 13872496543863466033208) (lf 14027202705) (lf 14027202705)) (node (lf 61026049810447) (lf 3547567) (lf 61026049810447) (lf 61026049810447)) (lf 180324806475844) (lf 69825498701915)) (node (node (lf 50031738740763) (lf 1153060609606779068) (lf 50031738740763) (lf 50031738740763)) (node (lf 7852171285) (lf 3539297) (lf 7852171285) (lf 7852171285)) (lf 1695823) (lf 13134604257418382180388))) (node (node (node (lf 7379454317793767399558) (lf 110016382146554406048989228) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10773348927599370633253) (lf 3490055) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 68723570810909) (lf 2080894) (lf 68723570810909) (lf 68723570810909)) (lf 7986683991)) (node (node (lf 17043571204103) (lf 13724936103172250566740) (lf 17043571204103) (lf 17043571204103)) (node (lf 32438747488267) (lf 3457321) (lf 32438747488267) (lf 32438747488267)) (lf 55530505183301) (lf 8255135771)) (node (node (lf 117110136316053) (lf 2056315) (lf 117110136316053) (lf 117110136316053)) (node (lf 96218744414351) (lf 3490121) (lf 96218744414351) (lf 96218744414351)) (lf 50033081294923) (lf 123710025195727)) (node (node (lf 33537050976269) (lf 14093884496544902398014) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655831) (lf 3244397) (lf 3825655831) (lf 3825655831)) (lf 113813078204559) (lf 1892551))))) (node (node (node (node (node (lf 141837671120900) (lf 16577781959) (lf 141837671120900) (lf 141837671120900)) (node (lf 10478164980977407000588) (lf 140204578889967) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7986405415) (lf 3342703) (lf 7986405415) (lf 7986405415)) (lf 122609439662223)) (node (node (lf 2885787659) (lf 62129856929839) (lf 2885787659) (lf 2885787659)) (node (lf 95119098552453) (lf 3457291) (lf 95119098552453) (lf 95119098552453)) (lf 12685107357) (lf 5839052823)) (node (node (lf 43433863553039) (lf 139104933028053) (lf 43433863553039) (lf 43433863553039)) (node (lf 10994736881380318601226) (lf 3260715) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55531042086981) (lf 14832853147)) (node (node (lf 954862087519248516) (lf 68727731871803) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010555477762724118670) (lf 3342667) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 58829979639883) (lf 140202833862815))) (node (node (node (lf 10000375941) (lf 16174882985) (lf 10000375941) (lf 10000375941)) (node (lf 52228882915343) (lf 17249067261) (lf 52228882915343) (lf 52228882915343)) (node (lf 66524279136281) (lf 3309943) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595473)) (node (node (lf 13624500363) (lf 140203907735787) (lf 13624500363) (lf 13624500363)) (node (lf 56628540153895) (lf 3293461) (lf 56628540153895) (lf 56628540153895)) (lf 34638576082975) (lf 66526963769431)) (node (node (lf 96217938911371) (lf 66528440148023) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538124898317) (lf 3227955) (lf 33538124898317) (lf 33538124898317)) (lf 1026937276964839556) (lf 68725987057741)) (node (node (lf 118209782145159) (lf 140204578660539) (lf 118209782145159) (lf 118209782145159)) (node (lf 97318390276241) (lf 3342675) (lf 97318390276241) (lf 97318390276241)) (lf 1679437) (lf 1585320401457348696))) (node (node (node (lf 10134560903) (lf 8255266891) (lf 10134560903) (lf 10134560903)) (node (lf 122606218043535) (lf 17248952545) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150418326558640242840) (lf 3391869) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1761493)) (node (node (lf 42333143932933) (lf 9372026984762366017742) (lf 42333143932933) (lf 42333143932933)) (node (lf 1035923583082487942) (lf 3293467) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17114325151) (lf 123709622509769)) (node (node (lf 149534722342924) (lf 1144050661371723990) (lf 149534722342924) (lf 149534722342924)) (node (lf 103915728511117) (lf 3359035) (lf 103915728511117) (lf 103915728511117)) (lf 127007486189767) (lf 139103322218653)) (node (node (lf 10268893321) (lf 14020088513050675216444) (lf 10268893321) (lf 10268893321)) (node (lf 12483739828) (lf 3244381) (lf 12483739828) (lf 12483739828)) (lf 121509793849541) (lf 1892581))) (node (node (node (lf 84122371432581) (lf 59930564993069) (lf 84122371432581) (lf 84122371432581)) (node (lf 1843345) (lf 3424517) (lf 1843345) (lf 1843345)) (node (lf 16845889723) (lf 1294366) (lf 16845889723) (lf 16845889723)) (lf 16443449557)) (node (node (lf 112710479093893) (lf 17248952529) (lf 112710479093893) (lf 112710479093893)) (node (lf 11342766217) (lf 3260709) (lf 11342766217) (lf 11342766217)) (lf 1548473) (lf 9150593986187843141784)) (node (node (lf 46731190542357) (lf 136905775554745) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142112669538808283150) (lf 3293509) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14027399367) (lf 69825498701903)) (node (node (lf 981871590655615114) (lf 69827243728991) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16443187381) (lf 3309923) (lf 16443187381) (lf 16443187381)) (lf 12322848423038629232654) (lf 16443547813)))) (node (node (node (node (lf 9262121092) (lf 16175128745) (lf 9262121092) (lf 9262121092)) (node (lf 10537361549) (lf 140204578824383) (lf 10537361549) (lf 10537361549)) (node (lf 12416639143) (lf 3457393) (lf 12416639143) (lf 12416639143)) (lf 8781587041621250719886)) (node (node (lf 2885902347) (lf 69826572574799) (lf 2885902347) (lf 2885902347)) (node (lf 99517413499013) (lf 3244301) (lf 99517413499013) (lf 99517413499013)) (lf 139100906021021) (lf 14564384967)) (node (node (lf 43432789794823) (lf 139104664461525) (lf 43432789794823) (lf 43432789794823)) (node (lf 102815948431499) (lf 3440941) (lf 102815948431499) (lf 102815948431499)) (lf 11953940561512800755716) (lf 14698504347)) (node (node (lf 47830836387863) (lf 13946306041455445885018) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715618958) (lf 3539277) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12175328513094859710474) (lf 140202699579599))) (node (node (node (lf 13221666949) (lf 1080990369708572840) (lf 13221666949) (lf 13221666949)) (node (lf 52231030431767) (lf 141304358904033) (lf 52231030431767) (lf 52231030431767)) (node (lf 66524279021593) (lf 3424633) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741)) (node (node (lf 24740152582155) (lf 132507192058063) (lf 24740152582155) (lf 24740152582155)) (node (lf 56628540137479) (lf 3227927) (lf 56628540137479) (lf 56628540137479)) (lf 69823216672815) (lf 66526426882073)) (node (node (lf 113810124955783) (lf 13798732086666477748310) (lf 113810124955783) (lf 113810124955783)) (node (lf 59927477723173) (lf 3391797) (lf 59927477723173) (lf 59927477723173)) (lf 43435608825863) (lf 68725718556701)) (node (node (lf 963870386017198214) (lf 2072701) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11879653521) (lf 3490133) (lf 11879653521) (lf 11879653521)) (lf 59928551710733) (lf 193520556802136))) (node (node (node (lf 11208351879) (lf 16846282987) (lf 11208351879) (lf 11208351879)) (node (lf 15100797085) (lf 3195139) (lf 15100797085) (lf 15100797085)) (node (lf 8254890043) (lf 3506557) (lf 8254890043) (lf 8254890043)) (lf 1744981)) (node (node (lf 81000834017446539126980612) (lf 9372026984762097385646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833174565) (lf 3440925) (lf 31338833174565) (lf 31338833174565)) (lf 105015642808479) (lf 136903762043033)) (node (node (lf 9731956873) (lf 66528440393817) (lf 9731956873) (lf 9731956873)) (node (lf 846773498580123788) (lf 3522875) (lf 846773498580123788) (lf 846773498580123788)) (lf 127007486173319) (lf 139103053652125)) (node (node (lf 1269787) (lf 139105067245789) (lf 1269787) (lf 1269787)) (node (lf 3825639445) (lf 3318163) (lf 3825639445) (lf 3825639445)) (lf 121509793800333) (lf 1876069))) (node (node (node (lf 110511187370117) (lf 68727060930637) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741763391493) (lf 3490053) (lf 24741763391493) (lf 24741763391493)) (node (lf 9224227824150619963546) (lf 1638472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443416773)) (node (node (lf 7526974222789667537028) (lf 2007157) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879653513) (lf 3211559) (lf 11879653513) (lf 11879653513)) (lf 2105533) (lf 6241869899)) (node (node (lf 46732801187861) (lf 136905775325369) (lf 46732801187861) (lf 46732801187861)) (node (lf 11142328850567594819598) (lf 3260743) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 119311039013061) (lf 52232909873183)) (node (node (lf 1286173) (lf 69827243532351) (lf 1286173) (lf 1286173)) (node (lf 12148056213) (lf 3539301) (lf 12148056213) (lf 12148056213)) (lf 114912858300615) (lf 7449927751)))) (node (node (node (node (lf 4630618117) (lf 16712081637) (lf 4630618117) (lf 4630618117)) (node (lf 12684861581) (lf 9445881521099734106302) (lf 12684861581) (lf 12684861581)) (node (lf 16577454263) (lf 3178869) (lf 16577454263) (lf 16577454263)) (lf 114912858317001)) (node (node (lf 9597722763) (lf 69826438324271) (lf 9597722763) (lf 9597722763)) (node (lf 1026915284316102788) (lf 3408145) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12684992669) (lf 16577716439)) (node (node (lf 81605370723245044522893318) (lf 1135043461982748884) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 129204361715851) (lf 3359023) (lf 129204361715851) (lf 129204361715851)) (lf 125907840344261) (lf 53332555817037)) (node (node (lf 47832447049751) (lf 140204713140459) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526737) (lf 3457359) (lf 97318524526737) (lf 97318524526737)) (lf 129206509478091) (lf 8265145767599913156766))) (node (node (node (lf 1543626759) (lf 1925227) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777399830) (lf 141304224751841) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16711622839) (lf 3539321) (lf 16711622839) (lf 16711622839)) (lf 8265082710607389065360)) (node (node (lf 42334217674763) (lf 132507191861423) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218610196615) (lf 3375385) (lf 96218610196615) (lf 96218610196615)) (lf 12819325103) (lf 66526426865737)) (node (node (lf 7600770206283894702214) (lf 140204444672215) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11068532865973856059428) (lf 3522869) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 56630687948871) (lf 139103322218715)) (node (node (lf 48929945346069) (lf 68727732019261) (lf 48929945346069) (lf 48929945346069)) (node (lf 8855234388183685070992) (lf 3473751) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 59929625468941) (lf 15101305041))) (node (node (node (lf 13356032135) (lf 16846250155) (lf 13356032135) (lf 13356032135)) (node (lf 10537345169) (lf 3260675) (lf 10537345169) (lf 10537345169)) (node (lf 3959775259) (lf 3408255) (lf 3959775259) (lf 3959775259)) (lf 7852499029)) (node (node (lf 95118293049483) (lf 202317723713644) (lf 95118293049483) (lf 95118293049483)) (node (lf 1333096278779019300) (lf 3359007) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 9371806279240076607646) (lf 119311307448473)) (node (node (lf 11879456909) (lf 1693419988264583256) (lf 11879456909) (lf 11879456909)) (node (lf 61026049810471) (lf 3211583) (lf 61026049810471) (lf 61026049810471)) (lf 48933166964805) (lf 9298167940976408625308)) (node (node (lf 50031738724379) (lf 1153060609606975708) (lf 50031738724379) (lf 50031738724379)) (node (lf 7852236853) (lf 3473761) (lf 7852236853) (lf 7852236853)) (lf 990906280989769868) (lf 7852564549))) (node (node (node (lf 6198790635083801870468) (lf 68726792429613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528088969221) (lf 3358983) (lf 55528088969221) (lf 55528088969221)) (node (lf 68723570860061) (lf 1966192) (lf 68723570860061) (lf 68723570860061)) (lf 1761367)) (node (node (lf 17043571204107) (lf 66528306045013) (lf 17043571204107) (lf 17043571204107)) (node (lf 25841543503883) (lf 3375401) (lf 25841543503883) (lf 25841543503883)) (lf 1153025970829459632) (lf 6376087579)) (node (node (lf 99516339658901) (lf 17249018041) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 3408201) (lf 131403519221927) (lf 131403519221927)) (lf 14564335817) (lf 69825364353055)) (node (node (lf 33537051025421) (lf 69826438225983) (lf 33537051025421) (lf 33537051025421)) (node (lf 1499191) (lf 3441003) (lf 1499191) (lf 1499191)) (lf 131405666967751) (lf 13208400242012120989734)))) (node (node (node (node (lf 9592613182896179609605) (lf 16711983273) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 17044242358287) (lf 9408965512754617893054) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653869361651826838) (lf 3162487) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709085573321)) (node (node (lf 11476787339) (lf 61029808201775) (lf 11476787339) (lf 11476787339)) (node (lf 30239724216359) (lf 3522833) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 16577650839)) (node (node (lf 113809185431687) (lf 69827109511271) (lf 113809185431687) (lf 113809185431687)) (node (lf 1417261) (lf 3506479) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 68725718605853)) (node (node (lf 118207768879239) (lf 139105067163835) (lf 118207768879239) (lf 118207768879239)) (node (lf 132503030849705) (lf 3195219) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461643) (lf 9371950412022486253726))) (node (node (node (lf 4764917767) (lf 7315742763) (lf 4764917767) (lf 4764917767)) (node (lf 14966579355) (lf 17249050849) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280873) (lf 3277179) (lf 136901614280873) (lf 136901614280873)) (lf 712789)) (node (node (lf 24740957921293) (lf 140203773452495) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059360903) (lf 3490073) (lf 100617059360903) (lf 100617059360903)) (lf 12819292319) (lf 53332287234073)) (node (node (lf 1187857) (lf 140204310323415) (lf 1187857) (lf 1187857)) (node (lf 11068532865973856010252) (lf 3506487) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027664488512367419398) (lf 123709890928845)) (node (node (lf 1261056275853262868) (lf 68727329235005) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 168229171806260) (lf 3359067) (lf 168229171806260) (lf 168229171806260)) (lf 12249124504285601153036) (lf 843877))) (node (node (node (lf 110510650499207) (lf 62129722712141) (lf 110510650499207) (lf 110510650499207)) (node (lf 1843357) (lf 3326211) (lf 1843357) (lf 1843357)) (node (lf 12819341499) (lf 3539327) (lf 12819341499) (lf 12819341499)) (lf 7852433429)) (node (node (lf 112709673787525) (lf 24696987756) (lf 112709673787525) (lf 112709673787525)) (node (lf 11342766245) (lf 3490079) (lf 11342766245) (lf 11342766245)) (lf 1564857) (lf 136903761928345)) (node (node (lf 7674638247921714299016) (lf 1693419988264353848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34637770711055) (lf 3178821) (lf 34637770711055) (lf 34637770711055)) (lf 180325813133382) (lf 53332690034719)) (node (node (lf 50031738707979) (lf 1139548161054572732) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593222676) (lf 3162467) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 61029271330891) (lf 2007269))) (node (node (node (lf 7379454317793767399556) (lf 110016824868412175078228012) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10773348923201055662084) (lf 3522823) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723570745373) (lf 5973401623)) (node (node (lf 25839664226311) (lf 13724936103172250566708) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827831894059) (lf 3506473) (lf 58827831894059) (lf 58827831894059)) (lf 42336097181701) (lf 104576584825608357357895706)) (node (node (lf 117110136283269) (lf 69827377979499) (lf 117110136283269) (lf 117110136283269)) (node (lf 131403384971431) (lf 3539273) (lf 131403384971431) (lf 131403384971431)) (lf 58829174317131) (lf 140202833862875)) (node (node (lf 51129237020685) (lf 14093884496544365527102) (lf 51129237020685) (lf 51129237020685)) (node (lf 7986421815) (lf 3260781) (lf 7986421815) (lf 7986421815)) (lf 131406606491851) (lf 1892519))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x318c042801301fa040c10f8105000e31b463981c3173a296c1ca8421149a29745508be702ea19742b08c6f19ce31dc6488c7d144e131427b4c9193fe222464888de99cf0e5451e8621199f22dc4764a559b1211340f88c6502c202ac0e7849b04361d3439e864d0e2a31d41268c6704b2318c04280130d7e1b046378ce71ab60ee452a875f1b0929563d58bd117ae29e45368c531536052463c8a390cee03f40818105044a001c6368c73149e294c5288a5518422b0c0f086fd104631dc6898c7d126e13146674d5b802607c463a8c6504b2318c1268c6719ce11346c481610156073c24d821b0e2a02146b84ce78d6a0eec0ee817519ce35ca5e3c00703c2360c529444d98f607c4632824d18ce09646318d8918ea02140098d5b178e11341ea8d70915f22a445787cc9ae32e745268aa102ea190435a81e10f5e2b0c5eb8a5514da294c54d8d9c9ab731941268c6704b2318c39186f11b1e356c6b98645000e1d9407e8d6a999331dc6378c7311da22a44578cc89ad735ac3d64bc798f607c4632824d18ce09646318d8918ea02140098bc6890f121c24983c6959329845644d6f831a08ec1fc81c2978f2e745268aa1178e1eac3d7875f0d6a35cc0ba8ba1077635ba5e3cb9d149a2a845e98bd517ae29945348a6d188e2aec54d8bc71ae20ee40ba864103c22b0c52a8a531b3b001c6cdc0fd02912e765258b9d000e03f40a48a9b14da2f5c3d587af0ebe35ca6b8cbc71b360f744e386fd03c22b0c52a8ba11ae635c26cdc3bf02ea2c9c3208d6f94aa2b0c0f04bc7877635ba399cbc70e6536666118ba09b2f0c346cac81b101e1f326c9cb9118aa2dd26adc6f10cb2292c6ad8a529b2316542eb4d8f8de219645ce8ba11ab7293452a8aa11586356a6c6c4cb116a0e3a6c5c6bf0d82346668c8c6e9ab707841dd8174915b22b46ad4d8983e20976632825d18c1361e6358c69050e0d4a6c2cd7303c22e846c1cc231585333e3c78cce9a33208c63c46358c6a31ba414cc691052346265eccbd18d12c8e59183be9b031ebc65389cc9ae3052407e821f000e070c5258a57079e293452c8aa1165235c26bfcaa51afb32b40034adf94e22b7a6bdc78f1166182a662c819198935e63228ce7954230e45ce48b1916222ac6734d77916222ac3e6407580ea31a26bac82318dd35ce35486b50c8935c61df8d6f82ea116c32f89c69adb1ebc6b5c1491ad32f5c6b3cc111535359615081c31ac70b6455e8afd98222bf26b0cd470f5d357e5268b9d0c89332e5ec8ccb1391357643988db1a5e1eaa68fc8ad1a3d356e45387cc9ab3197c4b04d5794e22f643d54d5586da2f446a9cc55162d3546034800e9a9f2b0c6a6cc23164d352e6238a6517a61eaa6a4c7ab1a8f34bc46f4d459822303a6a1cd3d17a9350663988b318ed28a65148c789a7f2f6c5ec4d3d98622aea69dc7831432287442789aa9a73305469bc2d9160329d4580493d927a349269acc5518a534ce6058d319892311a035c06b18dd34be6078d2d98222f5a695ca1918f9329e6538c469a53311c5328d2797a61e92692c97b0cd61f7c48d4d238e02198c690c68d0c99019e033800e9a3f229c68ec8170f99346e4fe89ff0fda24c268cc56118dd103620683c69a2f271c4e487d11201345643788de9a2727fc4fe8889126134464bd87f90fbe1f321a4c34918d533c6440888f19e20e32687c1b70ac1342649c8937126a0f1c3268d090f9913464838909120a19341e388c10f0624dc2688a1c99ff276c4848d050997132c67f449f9332127a3a0c7410e6e1932686c783126e2862682c9051a0a230449b8a169a171e144628a1a9a130fac3f086749a0f341c50c8a1509a223041e3890512f60f844ec4d078996266c50c4d05920e241432688c1093f1dfc50d448f893e123c1e34d039176265c50b4cef8d9233ba680ca15143a266c67fc4d1078d33f648289e0941b2844506838e99f7058c0b38cae99f313fc27d8caf800e32bc3224cf78c8e33d63fe855099e724dc3504cf1824a31ca677c6d30c9933b608e8119001d33ae17e810906d9209e4138c6899d31fe42eb85db10a21f843e64825904a31a21d9c3b3101e23b44538ce790361f32672c81d10221f32460c8bb11821f32412c82518f1338e478896099c32b44588cc111621337e0a38cdd953a223c5388c1311b9336e2628c6c99b31e9c2e18cd797a633566248b8899a704940af4cd193362762667c8c5143933365698ccb97b6313a664c8190f99331e4768c76998b20343e64cc38ed21e9a660cbe70f8932fe17a836c99371cac64d8c97173a30e460b4cbd905231ba65dc7350c9932e611687ac996f040c0a34cb5800e297452d4cb38ed61eb2658c0b31936001c657cba3195b301452b4cab942a31f2654c43308720f1a653cc4917a532964558c6c994731245664ca195ae31545e84c9f8b36175a64ec96118f11b4636386d10c99326e38d87250c89326639587ae82bb05746304c978cae240a64ac5970bad19ce33983f31231324e35e8956857331a415c8c6c992321ac42f87c4991f185c28c860b191b16640074c8b8d7a15622f7c5d90bde176a644cc6918d60a241a94c878c5a145c2ed40a1814216922fac5db0bea17621b9c35106a60dcc18e4c858c16184c05085a2990721cc46f4c818c26185430e85a298ff25844ab83ff1265) (q (ReplayFast.packedGroup 6 0xa141fa4d8d98da363463e4e579cae31b2751ca7515813a8621b8e309d3f074c0e88cac9d0b063c7424c1f9872307a74ecba30c89098e1318c6087c70f8c14c4e9b84d60b6a03ac07518c5369e0c78da69c5f21d47174e9989f215820a7c14f18c13a5e73b814a9d2b1c7c749c1d5041538567268e149ba735440698dd31b2901e600580789d2325fc4c08dfa96fb29c45be495592aa15826a7c3bf1a9e078a747c6251ce93a363228e6715dd3a2e296855e9d1321d4743c4fd0b85394632283051ca22e8203cc00d00f13a163228ba3180a062c52b80069d0717b46c9855e9d0307540e88cf89cff33545bb4e598bd639642f645db81c6176a4edc9db18f539f602281369cf714ac33f855e9cf3176c6384a4b871e31b2267ca4b000d132663684c9099d39de53a8a9e91db0ea4476407180e20194007438b871631b273ac3a9103622bc4764e738c1a184c42885a287230e446364e718af617aa737c91d083d2f1e11d823903162f1a736c18d031632b2717c8f11399375e52c8e2e80ff375c11c407d80fe002403e4e6b833639a63228aad1ccf30ec5cf4be78f8a2f9c0034e65820a1ddc5c84e638d861582730cc7d18f6265c4ee4af587e20a6252dca5d0ab6296c27f800694c3298457a4e5f964a30ec5564e5d93fe28044bf89811cb7248448f8dfa9723050c54a8a79172217b42f5852d1cb314ac7244a1785e611ac1b68881142d395e18483869cab29b46194e538bd6360e0a28d83172139466118b0487330e6463b4e4f85660efc5778c3b16493936010800e9c970184036800e9c9315f42bf8dfb8c8a1f146fd8ba29c8f1e1c50d4e4591262362721ca1b18f939064b987df106138fe05580c306a70d4c6354e3d90f621d41414e3b98d6215c1a54e398fea157a71bc87b08f60cfa71ac29f095e0dba719c2f509520db2718c48509220f1a717cbe50f8938b65f187c49c5714ac2f64e2988760f1a713c57d0b0233e2712c7490e721932711c06300de003a553ca5d154d388643888de9c3f150c0038b6d1876293a6c8c6171b21325630b8c94999f242424e89e0871b040c0828e1e861b03d40838c6d0732135445a838d061a347230dc61b199d387e6398c6d0c3622dc1cc88ec965b2cb43228a61174d387659483be9c370f1c247890913c1384e28981751c262d9270ccdd70465385e6eb81489c2b186c6464e1394b22a92646c5db0bae00946464e118292383e5bc8a989c1b37bc54c4d1f9a3e31f2705ca1d18f932b665683be99a70e746694e0992120a1424e83f49c0f022404185ea9c0b35e40ba41e583ca11ba701c8bd18d92b8653a8ae094bf001c5308a5e9c0314bc2af48bf917e31f2528ca5116d937fe294855a899f133c1e34dfd877e1f145948dfb980a2f925bdc5130ac129b65368b7a980729646014db192021f146d88c16995b001c6568b289bf30e346364df791ba255c3f68c7e9beb224c46e4df3942e31f25f3ca5b179e2f9a5bcca6916f215826d1cda318e122ae4558c6c972f30445cb4c95992a33926f8cbd51bdf30c45bc42b587260e3c1c682b506120f1a6f6c88111b537ae2898dc5800e37145af4de9820205226f3c61b18e5379649b8c7c9bc71d9c50048ab901e206c3e683a911560c341c482df069937862af803b0291377e3df88a49bbb05246edcd690f5535fe6bf81729bb3186c2cb85d49baf362454a4dd5877e29845964dd3874e354417683130699374634686990399373e44088dc9b9b1c543d747578ca61a9c6e547558eae19243aa4d1f9a3e23b26e5cd7902e5372662a8b909b8f033c546c007151a371661c8a4a9b872f443d54dc1921212744ec4dbf8f5e36f669788da9b7723746dccd2f0f5d36de44788dc9b6b0c346364db382ea1f145508db198722f7a6d7c60d18e5095e6308c6504ae318a033c05b00cd354602e8d509b5b302c46f4dab962e315460441f183e2319412f8084927b33bc21b893c9b5313144a18a189b4f1abc0e14da585b62bec5348a99029134764058d1c9b4732546394da182920db46a98a94916331dc4768c6d116231a26cfc1c31b3b30d455fcbdb157d2b1e5e78ac69b1f04140a446338c6631ba206ccef126e349450c83e108be103250cc7831432118c69d4d259a4a0fb44bd4d8998aa2b5a6c2c1dd19f1360e53c8a9499a333944cb89d912e624246684d7585120a145ce4d73884210bc27b8c69050a13126b8cc211261356e20f8d1398d20ad46364ce78f4e2f445ea8a7914d22b5c55d8d6e99a3131427b48b3910222cc2f58c72993b15846ba4a5585420d9a529c97b13a2285a226ca53000d02166c481f10156113452a808518ca05840e7849b04361c546b68c74992329b454d8148973b131427b84431952246466844c5897613041e34085898a07c463281610156073c226849b04361c5463a8d8914aa1ebc5ea8a6915760934633825918c60214009821f03860f3c6b844c583e231940b080ab039e113424d821b0e2a31d46c48a550f5e2f5c5368a9b049a319c262822702912936634828506a513160f88c65089a058405581cf0936086c38a8c751b1229543d78bd714da2a6c26281489047208c64e44c588a6116c1dd81f118ca058405581cf089a126c10d871518ea362452a87af17ae29b46078bd514d22de455d8bd114f2314c3a78c71018631ac1268c6704b2) (ReplayFast.packedGroup 6 0x6cc0f78182894707bc4d7831f0945132e63e84cb18d9111e4a682cd0366111a246cc7b091a31aa242c48518d50c26636830918d512262448c7a934f269c63e49a1934231ea260c4c118f912ee25d8c7c896f12dc63644bd897a31b226acc7d18ce135463644cd98fa133463344c798ce131c63e4cdb99b631f2261cc67098631b225fc4bf18cd12e625c8c668c17182c63946138c2631ca30ac61518e5148e2918c708a2f31c428b8c6e991f31c46398c8f18dd147e28f8c708a2b31c428a8c6e8a431484638451998e21464637451b8a3631ba28ec51d18dd158e2b18c6e949326bc4a687a113c6234c5244cf198c233c4636497b92f631e20e6c1cd18c5098e631826318e933fe63c8c7d18da31ec67f8c7486e70dcc635434b869631aa1a8c35118d527864f08c7a93bb277463d434f869e31aa67ecc7919fa31ea03dc1b30aaa0b3403d48338aaa253446982cd106518ee3d0813f0bba234c2aa863a906b0b344a6855511a620d231bc7a1027e169c2aa85dd0c6d18f63d088d30aaa169c09f863c869b0d3463545658aca31ba032cc6f00ca31a2039cc6f18c201cc634406f98de01bc631406b80d63182036cc6900da318a03ac07518dd01a6634806918c10176630805d18d1056e0ad8c6080ef0b340d9813f00ed01f616681b3027e155403e43b786aa234c09f82cd063e0eda14cc2cd05310a5e166831f052d20c64a68555059a20c2416c2cd129a234c41645c78b8e31c22e4c5c918e1167e2cf8c728b3b167463845a38b4e168a2d2c5dd0b49166e2cd8c708b3331c42cc8c72835706cc10e81aa81db07bc18f813f01d904de2ee813f043a04da09ac355043a04fc09a413986aa087409f85dd027109261248c668c23184463945278b4e149a0c3c1ef030d06160d98184830307bc0d981808a4b155429246e98f4225340d985550dd11b2e63786cb18f11b2663a86c918f106960d28c66868f0d1c635449798d6125c63244a198ca31ac2508c7a893331ec24c8c6a81cb31ac0728c6481c731c463080e318d50d161a28c6a874f31ac63483a718c10e4e6368c6b072631a21d6cc6b075a31da1d5cc61075631aa1cacc6b072a31b2074cc6b01d231c206ecc6101ba31aa1cbcc6b18c20e5c636479f8bba278c10e879e827b0d542ee821d027904ee1aa821d0bba04fc09d415f82be3182073cc7101ce319230ecc7118c21874639461998e231d430c8c7281b731c406d8c6a81ab31c406a8c6081bf31c406f8c608c5b31bc630862d18e118ae63b8c6f0c5631c2317cc7118ee18bc63a463198ee31843188c7099df31e46778c748b8b1714638474f8e9e31922e5c5cb18e1173e2e78c708e9b31ec3a68c648e8f319463d874718e91d0663d874118e91ce6638873918f51cd6638873518e91d2e638874b18c91d26638874918f51cfe638873f18e917362e68c7084330864632474398e231d43a18c7a8ea307bc2d387a10ea11d4e3d089af03de1d4a39ecc7b0e7a319239dcc710e7631923a2cc7118ca1d1463a4755935e07bc3d085a70ea91ee63dc8c748f1f31f43c78c728f0331cc3c08c748f0731f43c18c748f2731f43c98c668eff31f43bf8c748be317c463947b38f6631d23d8c7b118e91e5e3d0821d0bba1e5a3cdc5dd0f42278c10e879a8f331e844f1821d0f311e2e633878b18e51e46633879118e51e566398c7d0f2a319a3c6cc7d0f1a319a11fc23f18cd09161228c66848f091c633478798ea31f43c38c668f7b1ef463a43a398da0e8c63b43a198c20e84636425598ce095463a4a2d98f228b463e4a4598f2291463a43b198ee0ec463443b598ee0ed4630426798c2099c63a4ee98c1e1ecc30a48bd917a230c3e64ee7939a272447a8ee593060efa771c95f14372f5450acc31185d105e50d841714293b8643888730e9f31ec3a78c70873731a41cd8c6c9dbf265c45c8a1a943b28743c4878f0c9928763098611143a1a6c2ca864c9dbb0f640b94937932e340c4ee89371c49294e2448495078e24e45294edb820a051a76cc1071c653b5e38589ac9b07360c2f6438f870e0e3c4298ed09dab10f421b83c69da31fe44634e679242247c2a086451cce2db2174c34f05d20d4254ec8f311e2396a306c0f5020a31cc2ca860c94e303dc7684a59817e11fc0a08a59153a0b645388afe974723cc0b386bb14b9299610481bd159a312455c4a5d838a36744b04a5982822a5c5328acd041608340ea81d302ce05943228ba3174a296452e8a571656001c15283be9da711c423f83529da302b40e88141012a2a5462a8a8089db0d3427683509d9f0a8c1508be6964316643064a7594ea2c82766c16704193aae4108eaa9d9704143bb823a9d93165c3064ec78a8a1832762c8dd1d87051c760cc131d7f2f6c54e4ebd8416082405c80ad02ca32b275dceb512b2255c21686bb16593ae646b8c0b14ca311c75bc9c9139a260c4c08eb591e623d45964e4d812e393265dc73f19753ace3fc87fb143d3ac63e487cb10593abe105820708fa059c596cb2d077d2b5e36087ac9577040c2598da094f31c9c3d54a69861212dc1c4408597a22f5453c8a6915ae2aec11a8085037d3ab6022809f001d3aae40a87cc8f3b1b046b5479b8f36192c3ce4ea986760cfc17a82f904da09c46fe4e299bb6052a21ac4351c51122e245848d0ea93a9e01080ee9d4b))) (q (ReplayFast.packedGroup 6 0x27564ea8c7a8aeb15d4637456d8ada31ba36fcc6f18f21b7c6314d199a3231da149c29318d50a26635828918d10bae1758c6885db0bb46344291852231aa146c28d18d10b7e16f8c6886830d04635428f851e31aa2bcc57918dd207e634881f18f132f665e8c7885e30bc4634428598d20a14635428798d60a1c634428b851631a221cc43918d110ce2198c68995332a4634444398f2110c634481b98ee206c6344825904a31da413cc6f104e31da407cc69101e31da1d9cc7718fa31841d98c688bab175463845d98bb231c20cfc19f18c5153e2a78c7280bf31bc02f8c6080c731bc0318c6280c3318c0308c6880b7318c02d8c6086f30de463645fd8bfa31ca303c60718e50466636811918c117d663985f518e10476636811d18c1047e639811f18c1046e639811b18c104c6639813118d904ae636812b18e5049e636812718cd04b6636812d18cd04be639812f18cd08f611e8c668253319c0948c7284830904633412198ce31b40908c608487090c6334cf78aaa33da483cc79120e31ea36bcc6f0dae318a36ccc790db2318a3c2cc7518fa1e14639454598e61514637459798e6165c63845fb8bf631ca2ffc5ff18e518063008c728c07180c63945f38be631ca2f7cc730bde31c22a4cc6f0a9231ca2a6c54d18e504966398c6d024a3182679cd4118f922de6398c77116e31b2099cc7318da04cc633412398e631840918c66916b31f463688b518ed0bbe1778c6882a30544630439d98da31a41ce8c60874b31ac1d28c68873331ac1cc8c6c91d723ac63b48e591ca31da1cfcc6d18ee0e7c63443af98c20ebc63443a998d631dc1d48c68993f327c638459598e21654639478998fa1e24639477d98e61df463a45d78bae31c22e8c5d118e1174e2e98c70990f31bc6308c8718e133b663c8cf318f9072e0e58c628ae715cc63745778aee31ba2b7c56f18dd1b3663186cd18dd1b3e63186cf18f11b1e63a86c718dd1b4663786d118e915ae2b58c6e8dbb31e463a86dd18c51b5663c86d518dd1b4e63a86d318f115a62b48c6e8db731bc63a86db18f11b863d081b30aaa1b82373c7a10aaa25340d986e68dc706cc3d0894d0dc503ae6328c7101d631aa070cc6518e203846304343868631aa06bcc6b01ae3192069cc6b01a63182109c21318c9055e0ab8c6081b331c406c8c648e6f31ec39b8c748acf159c63745718ae231ba311cc6f18c2188c639461f98ea31cc30f8c6e8bf317e4639461798e231bc30b8c728c5331c463a862918dd18ce63a863318ed188663b8c6f0c4231ca523cc771bce31c2312cc7718ea1894639463598ee18d4630462798ee31843138c728c731e8409f85a70bba234c31c424d98ce0934632425398ce094c630425198ce0944631424f98ce31941278c7484973194633824b18c51ed63da8c74842308446324215842a319212fcc6504be31d212ccc6504b2318a130cc6104c2318a132cc6304ca31d23ddc7bb18e905560aa8c60829b0534630420f841e319210bc21718c9096e6328c6304b631d20a9c15318c105660ac8c608f6f1edc63a4a05940a31f24b4c96918f125d64ba8c7891cf239c63b497792ee31e2470c8e118ed28a663b8a2918f928ae63c8c75145631f251bcc7918f628dc63a4a2598fa31d45128c7a948731e45218c76948331dc63c8a4118e928d663b8c79146a31ea510cc7d18f2288463d4a3998f228e463d4a2798fa289c63d4a2398ee31f45118c7a947b31dc51e8c7a946331dc5188c7c945f31dc63e8a2f18e928ee63b8c75147631ea51fcc7b147e31d2519cc75148e31da4a3cc75146631f2474c8e918ed19ce4a68672922f25344f18946905726bc4a689168dcb25342aa81b30dc90c7e2aa894d11a620aa14dc31f053503ce18f81ef027e169c07940ef83de169c09f80ee929731b46768c6081e307bc18f85a7027e03c2134c1ef0f4206cc10e813f04d1231e2ee88d313c6231a465c9e3129520be2aa88d3059a20ba2a8c5550aa1154e2ee855286ab0d5446985dd1195233e1aa85dd13c6234c46748c986aa234c4f188c8918331f44608c6c923726bc48d4295859a0c7c14a4919929a2462307c60f18e5127e63d8c7d093e31d21c4c38918d9339663c8ce518dd32162d38c8518e5342663c8d0918f926ae4d789aa8143177405048d186aa17744f188d0919b0d542ee89e311a62332640cc61190231ca4d6c9e31359287e50f8c7c9a1b31e463e8d0d18e9342e63e8c6d18e6342c63a41eb83de07aa0f4c1ef043a07a20f3c21d03de079a680cc7b18fa34046364d0798f231f46368d0718f5340e6368c7b1a0631f210dc21b18c90c5618a8c6c86370c7c18d4311862231aa6dacdb518d50e0e1c18c6c87030e046364313862631aa185cc6b061631b218bc31718d90c3e1878c6a86330d5418f8318863b0d5418e49df93be31ea4ecc9d918f5275e4eb8c7a870b0e1463642e585ca31a21bec37d18d90dfe1bf8c6c86f70dec63642e785ce31a216ec2dd18d10ade63682b718d10b2616682c885c70b8c634437586ea31b2161c2c318d90dde1bb8c6c857b0af463442cb86aa0b2a160c2c118d90aee15d8c68857f0afc63642c786aa0b3416342e185c231a226bc355043a278c26b42c5859a0d541624949929a25220d8c21d036106b60d9821d035906be0d981ae835306cc10e81a88307) (q (ReplayFast.packedGroup 6 0x36e46414f2585e637e2791c5971e431e543084f1f8d7e346278ec6a30f5d3c6e16d88dd15f630c46064f198d821afc65e4f1797ae303e6088c0f11b93c562cb854f8a9e1f32789cbd31e2331245864f0f932e2762786c2f71d9d3c2e51a8cc69e1319c40c04f078d86098a782c75904913c0e35e88269e03039c0074eff89f2174277ec5291df7165c3054ef98ece34b654d8d2d0f593bde07a81331deb1d9c6ee4ef38af6183a777c49d07863bba778ca7518bd3bbe14289af0696026c18e4eed8d7a1b0403a4eeb87ea05840e24ee98f5e3b8674b8bdc9dbf23bc4ae4ed7998e229c0f74ed5998e206c2d34ed18e863b266748cc691db0a141a588ed10a607ba763c107028d3a861428ea09d670c4c1a54eb18e9a1cf43264eab8ece1dac0918ea49d4f165c3074ea58eb21d9c3094ea19b6a0d2a747c3e707e20bc21f0c3e107d20bc273eca0b13ad39d63ac8e0a9ce70c2c06983489cbf232c4bd4e57903235da720c5490c252f8e3e28bfd18462f8a5c4cbd317ae31246088b89181e331250dc5c309f6286a70ac18900b214a42af4cf583120162662c85f11aa210c2df4c7d909a302c6248bf4971730445c54c7b92be27ec617cc2f1862316263ccd69028531de4cb81ee98eb247c4fc4c7393b2278438289ac964b30ec59283be98e3066472f83be98db183c308869519e9286e2e185bf09fa392241aca1b12c11b5636586d50c9920ce41a87c71065319663a8ee918e522f663988bd18d9105e20b8c7c94a73b846324a1d98e631ec76f8c7c93c731c463e8a1d18e524de6388c6d18fa31e449b8c7a91a731ec63e8a5318f117764f18ed6871f17744698c6d13c60e3a635ced518f131a646989e30bba3b42174cc6b05d231a2306c60d18e113b62768c6a964331c45908c7298df31dc6628c6e95eb31bc7558c68859b0b3457a43e3859a0f8a3d0cc6b1d4231e22aac2cd0aaa3902042c7a1010935de63b8d7718d901c6637807118d136566398ec718dd22be6388c731c2a31da2d3cc73115e31da0f7cc771b2a31a209fc1ef027e169c75341b398e6169c7394079836604fc2aa8078915b31f44568c7698cf3acc63e44c98992319a725cc691d4a31aa0f2c1e518cd29a66368a6918d538c672b8c6a9ba738c46354c6198c231a463b8dd318d5391e63b8c6918d639d46394e2598ee31ac6348c731d1e31d22edcc7118c2176c6354e2398ce31d47238c7c91db31dc63588ed18d1318e6378e2318c510d621a8c629c37318c7258c68942f285c63e4cbb98e23b246394a4d98e232ec63a448b8f42169c2458c6a929b234c4a682cd1d61087609f821d0bba39f24d7ca4d18d524f663c8c75135e24f26d4cc7d135e36a463a42b598d631b415a8c689c1331a463c8c7b1c1231aa186cc7718fa31e4633830d18d5333e63c8c7b199e31aa1c6cc7118d60e3463b4d1d98ee347463c48ab98ee31a44558c6a991b31cc6468c709aa331846a88c6880cf31840338c629ba337446314d9198de31cc6c88c70992b31c46378c79192a31ca701cc7918ca386c63d4cf58aaa33d26eccc7318ee3764638461b98ee31b4639861b18e1334e6398c6918c2334c6364dc198f231ec6e08c6a9bcf31c47128c7a9a3f31dc68f8c789af731dc63e8d7b18e535d663e8c7b18d235d46354c9d98ee327463c4829905231e2411cc6f104631da668cc7918fa31bc6688c7a9b2f31dc6358c6d1b2e31a26b9cc7d1ae631aa262c4c518f9103663c89af18fa103463a4487890e319269dcc7d135e34ec63a4a19935e31d450c8c7c916731f44598c769b17362c63b4b9d98f631f45ce8c689a4b26bc6928c789a23344463c4d8d9b1a31da45fc8bf18e5230e63988c318d937967018c72917331cc45c8c7c917731b445d8c7c994b329463b48a998e622a463b48a798fa229c63b49a5934a31f24d1c9a318f926764ce8c7a933f267c63d4a0f941e31f24cbcc7b132e31f2503ca0718f924ee49d8c78927f24fc63e4a09941231f2505ca0b18f925064a08c7c926b31f449a8c78921f243c63d496592ca31e24b1c96318f1259e4b38c789217242c63c4911922231ea482cc79120a31ea4e8c9d118f5273e4e78c7a870f0e1c6364943928631f249ccc79127231f20d1c1a318cd242663c890918f5244e4898c7a921b243463c4493892631924d4c9af13c626a20f6c21d03d905ee0bd8c6282ef31940bb8c6282fb05f4631417982f2318a0d0c1a118c5071e0e38c62833b318c0ce8c668393072463146098c1231ca302c60518e517de2fb8c728a8f31bc2a38c728a97152c6394d419bca31e2682cc7d18f631e463a8d0518d9266663e899918f523166398c6d118a31f2268cc7918fa31b463a84d118f5283663e8a0d18d928465088c7c9427284c63e499b98fa266c63d44d398fa134c633496f92de31e2220cc63088231a221fcc79087e31a221dc43b18c510f621e8c78886f10dc63c444598f211146314ce999d231c24b5c96b18f125c64b88c78903b31e440e8c6e902b31bc40a8c68902331bc4088c78904331bc4108c68902731e44098c6892f325e463c496d92da31e24b9c97318f1205e63b881718f1206663b881918dd202e63b880b18f1203663b880d18dd238e4718c76893b31ec24e8c6a892312446354495892a31ea247cc65091e31ea24dcc7b093631924e9c9d318f5) (ReplayFast.packedGroup 6 0x29a61ca8a68893f289424f4c9f8e72327a2edc6310bb522c61cf88b08767288c1d94e09872e39ca21fc43f1c1134365158d0c9dbb006476e402f805e3c227cec4c31bf13c063ac87671f39036606c8f00a09b02fc3959008a0971d2c39d864ca093130c0998a4aa08f146400741298252003a822ce4d0c1d410e2cc860ea083184430580510aa140fe1ab82d2a07b0a7c16c503b8f0624fc7d350399702164281bc29f06cd40d63b48d6aa0671454326501d9af64072818c9411be540be0228135001601da7dac4731f6940b617a8b2aa057292c04f831aa05309b416d5027831e1d9411d5025832a08ea811c91d03121a82810c6c11965407e24a8489078d4076305901b8f12193280cce5b12bd2b0680987a903a607445ee8b5d1582403280bc6d10af140561378fa0a027082c11c8d8915952f9625987a916522f4448f889d18aa2f92808c163041939fe2e18e7f0ac1403e3b48ad6a01b070c0e2818d031605940b18cac9c4f16fc71385c2a01713ec2b04ff1939227344c0897f153a257c61b8b5d1582369c0e1818d1d6d3b9e45b8ff098a71ea448f8ee2988f248c4af4be598a628025ecc5950c023e9a594c6c10ed61cac3d48bd317b231245ed8c47186a27344e488f111e626044bf8e5b0f8a2f946028b291dce109c4af4a59885e369c52c50098d7a3ba2803c1050ed23ffa802c59103322e04557cc23155d376e05f872b1bb63b6a801c389013e04da230c4610635400635e87ae9fff1af46b54ffd8256003a7fdcc790f553fe64788271067e1f745878c3117d93bc617c897f112e27fc778836c9fef24847344a518f8a15045288be09feb0a8c6fe4ff385460a7c6fe4ff18c1e0e2c6fc8549097a0b227f7c7270f5d2d9666d8388962f30145b24b0d82822a5c54a8c4918aa2c3458b8fed9c6a3aa254fcb5d153e32da7f3c60f14960e2c2cc8fe69f67041407e8fb30b253fae34687989fd30ae47b84fe7896e0c6a7f2c0dd001d2e965d286449fc71e143094fe1831633ea7efc97d13fd3f762138fdb831a070a7ecc309069d3f5e3d587af0ed21af43104fd59282374a7e9c0f514953b9e773847708fa0efa7e8cca9057229a27e7c5bf0b8615fc2c084fd09fe2f9a7e6c7db05b53f2e3cb864712353b961848df894af06340c5818f000e293c52b8c3b180a30845948ee51a352c0e61c8b029f930f141e084bd1f453f1e6518a969f8b2d5c25a4fc3890e13da58acb5d16293f0602782c89f7f1dd411d4fbd85460b627d0cfa1067d3c36786836c9f77197400d81749f731bec37982349f6f11d47dac2f5067538de1368e3696572cac1df4fb394be2e1a7d8cd690f5d3ebe6ed8faa9f5b35a43d24fab8186052a7d4c1071ad53e9e6558e0b08ce26aa7d2c16502ce24027d1c4a309ed3e8616d8b0d18922be27cfc42305b12c8e61c8b22899f30e42674f9d898e382a7cdc7690eca164c6ccc6451b322e02786c36f05f23c327ccc77d0c9912fe25c84be9a9b0efc6a68b529f2f16fc3d3857b0eb2182a25fc4bf078d3e5633186e10c961d427c9c76b0966040c11c4f919be63e3e48484c495f730c457d4f8d8f9620c27c5c46106391fa63f48524963b304458e4f898bd63e1e2bd85d69f0b165c42d4f4f809a0732187c7e305310bb638a830f147a12644f08f4f06960d3c01482cd05d93d3e38a830f093228f44ee89e105da3dbc005809b059a0d4a187c7150e4e1cac1898497069e0d4c176830f1f0a0c743e488590bae176431580311e9d3e1600580a70146175c2ec821b0c561fa43388524861f125c1e1846906220c3c10d8259005a061414c86490a3e39e42ec85a5148d0c4e393872b01d50bb638a82ed062628f424c8f6313b90c4e17687150e4e1cac24b8d8701d60c4c1a942ed85da1c9c3958e3b892e03ac1a742ed8e2a28f424c89e113ba0d2c71d8289104a07bc41382ed132e1af41268f838ed63e060818d6a9eff1c243074f7d86960e1c1428f769ef70fc43f3829a9eef12dc7bb4f798c26183c38485a29eef12f41e34f75995213da7b9ccdb14953dc61c58a4b08ca0c6a7b7c85708d60c72388c71103d93db66da834e9eab3d5400740d781ae03940074f4d99523d341e34f6b86120d0c65482f09eab035c7aa4d8781ca361a7b4c921165939360228e4c9ecf025c1c34f65994a215c1c44b5996b62d627b1c85703dd3bbe337852485db267c42b83c719520d2c27b82ed104a105425f82690ce6246433381cc9c773bbc1428e3a9ec332a425e84f69ebf1fe41c44f5d8bba26b438686149eb7192448c4f599b6a1f327abc0db1eab0c2c1a74f5381d2361a7a8c7df13c10b363f382cc9e9f0a641f7821b049a07b4324870f0a4a1762734ce690331365e6cb834e86270a247a781ef104e216418985d90a4a1924338821b03da09327a7c31103dd3ab61c48ead14953d3625e8d130ff20ad402687fb083d39b6023841e959b04142f54a9b82822a5c54d8c4918222b3456e820d041608ec0b2816303a239b27a5c80505913d260a58f479d8223727a2cdb519c93d0e4cb8ce499e322446784f4183860b6479fc1891e7b0a7402c4e1583860b6414e8e149e7722043074f3991de258268fca291a3d3cde15382d893cf279c4e34f358eba1ea2799c5490c1d3cc65ed8bd90f513cbe44888dc9e5b26044e44f2b8f2a184a794c7291e4f)))) (q (q (ReplayFast.packedGroup 6 0x1d4c32586e0a12f357c2988b6aa12b047c08d85d521270094007456580d6017c0a7800f0b32175433485650ea642463808daea11f01ac007508d8d7e36fa5bdc42f0d862e8c5bd508b8206422646e90879d820522401c5fb0a8a174401585170a2a200c32650858af21fe43f0882ca10707543b88981040e420656a8b9ea0ff1b6c52287bca0671e042ff9032a0fb3ad475d8ba5186e2cac216847d02ca0f7a83dc8d717572eac6064803900615243e6800f109e0264389507990a22bd283bc85119c941d605c8163028241ce7e3820ca0e3059c35d88f3168e30d44ab506d82ce1aec4798661157206fa62ad06d18aa41bc3058545149a175c2e880970056003a837cc550b2a17f43688c8f0af13156028804d18a941b63c086010efa2934326906b8a2a174262ac60b0b2a165c36885790fc214543e68c550c99405e25590688ceb405c2a485470a8a2934835809d0b2a165c2e4800f0da219343e680270fbe19d2835ca4d0c2240ce2e8877d2065405e309860f0efa172480b506983a611dc4c18b36a0cf207c40987cca0cb1abc831c92112bd41865d28e9d198209dc6be505f843e06f282eca4d20b719342908e78a0b3415430986110a9215142cc800f149a415e28c8e78a0ab1e043be8a4d0c9a414e28a8e78a0a314642ea8e790b2a17f481dc753206b198c2bc4f618c1e38b62ca85c919a215e26d4c0db01d2003a3f4c0310fd135d63f1829a99a31b5c366864c997332e42ea85d70a32145c28a87530e021c1430580510a8e003c3e6809f1f0932e62ca85970bfa180461c87530c9a39e43668517191e1f340268c558ff61a82624c59715e930ee348864c9873145436b8578986317542eb86110a2a308e3808752983f1cac35f8d609833047c2a48c118c1e30162cb8ce497ff1afc1304bf98d821cac8008bd714da158427c8e790baa16543a9864f0c8e157c2948bd5142a2f747518bf90c2610bc3cc8da712be07140e18ce30fe6058c0c685131266307c5af4bf982be35442cc85d50c1e13e46ff4bf782be01ac02f800f0b3217542b2860e97eb11145168e0b09ee2fce49c8dd297e304c452580570c252fbe48582b497db21c405f8beb82962fa675f8c1311bd242e24889ae851b0a3448583f497c3166418d4bdf8bae1844307869520952f66360842f11be30546098ea31cee2f62160c2c30582003c14783c697b71b0421782db15fe2afc75f8bd99a7e070c65c8148979f0e946ba4bcd8c062f625e2ca2719a124f61e0893c9787251c6d44bc18f9640d2206ca2b08192d6e1cd8f6095272d6c5494aa996b62aa2575cb5b15d52c2e5ad8b0a956b2d6c55a4ba5979e2e925dfcbcf17992ef65e78bbc970b2f3c5c24b71979e2dc25b3cbcf16cd2ace5e78ab2976f30145ff4b83980a2e0a5b7cc0516dd2b9e6028ae6960f30145834af1980a2bc25dacc231c592cf66118b3c877f308c1df444d984611325b1cc2316c52b966118ae4975330ec5d44b3b98762cea003cc3b000d2e9e61d8c1896c330ec5b04aa398762a8a5b5cc39174d2d7661c8b6a95db30e45764aab98722aaa22ecb5d08b9102e5ae840a87bf2d741ef409596ba0252021cb5d0085007e5ae801e95ab2d7456a4b4797b62d1a540cbdb150129ce5ed8a7294cf2f6c5334b8d97b62e325cccbdb17312b4e5ed8ad2976330445d84a7f982229fa527cc11149d2ebe6188bae975730c45d54b4d98622d3259fcc31167d2c9e6188b26950730c45414a6f986229ba476cc3111d92ece6248bb28fbb31243ee46ff98921bfa330cc490cc12ce66248b38951331245444a7b989229ea531cc4914c52d3e62a8b4e969731545a54b3398aa2cca545cc55151529de62a8a7694d73154535484d97ee21325d9cbf510992ec65fc884c8fef2fcc3fb4baf97e21fda3eecbeb0fb92eb65f787dc97572fb43ee47c597d21f125d4cbe10f892e9e5ef87c48dff2f0437f4ba197861bfa5cfcbc50dfd2d3e5df86fe8d172edc3454b4d976a1a2a5a5cbb10d152d265d9868a8cc32ea43304b47975e19825a0cbad0cc12cfe5d586608c8b2e9c3224b3d9742191259dcb9f0c8911765a7845c96732d2422e4b37969a117259acb4b08b92cce5a3845c88172d042054b31967e102a597cb3d08152c9e59d840a95172ce420543df966e0f7a544cb2f07bd2a1e59a83de950b2ccc1ef4a8396620f7a1dfcb27077d0256545809495032a2404a4a7f950e025253eca85012929ee541809494ef2a0404a404394fe010a539ca7d008529be53d804294d729dc021401f94e6007a531ca63003d299e537801e949f29ac00f48ed94ce007a003ca4f000d04ee1d4849d135e0a141a5809b07860c743e583c1147a23b47b789dd0b9a32a40ac821901de002409f82cb05e104e609d800d02712e765138b9c9aeb289c6ba4a1788ca285a5ecc59717b1376e3b48dda9ff321dc7fc4f7d87363df2186c105061924de510893691a728844694cd18932334249ec64b127936a61e08da8a06b192c81d4fd1820a40d2268ca2109a1341e5108d069cfb28844ee4d3b8c9634ea50cc64b143128165028e7c881b192c2064ed991423b62682ca211a0933fe5108cfe9f6702347d94f9b87263f42379c6f31f353a861c98ea09e0f1af47834f61878a3d823abc6c10ead33ae2538ceaa09f288c76b4f098c423322739c62b198d) (q (ReplayFast.packedGroup 6 0x28d632387988bb7165c68e43df8a4a19243cc40cf9e0e18c407a83df019e457c35e91650232252c51a84ef0bb545963b5915b0f59458e68982f08bb718c41a783531b6a00c42ea912b0bb528d66638d7707061f8c1a642578e2a1af435f8ec904ae28d28adcbdd17ae2f445708b971a6a456a067c3df01ea3c1c31890c1024a0044259826104ba1afc0678a3d0932331c1a982930b4d033e783863122ae09843b591530f522f745708239047607440c590cb089a10b423e8a8f019e2b028aacda31a390f7e318915507be457a8b0c7e10a49457e5218ec9198e205c68e8d7710a217543348525027b0024005813c87bf455407a8f070ed618c435e87ad17ba2f5c5e88ae1172e34d48ad83df22bb28f47648cc7116232946bb91598fc202821efc3df08fe09721efc76b01ea1af43d68bdd15c22f5c5cb8bd11a6a456c4a5801104c23a8c5e98d3119460f7c25584b104ba1cac8ac82350412082c0c58165016632b28acc4b1095607540e8900d085a45621efcae10d7a1dac11c823b204e062c0c6825d0e5607540e990cb07be3ada8adc8a1096617b42f589ff047214b4297857b01221bec42385d50bae164488e8669170200445da87cf0a4945666ea8b2b170e32d429785ed0bce22542c842578e56095a8aac63122aa28f466386030b4e1f842ea51558c62455c13090c10022049407a8f0722a645528abca4322a3454466351558d7a0974259876b0f522f74570823b031a062c813823908fe2f940e981d521960f7e75a842d02ca0f7c1988ac0a2a71cac12e5151902e169a8a7d13f02bd44c6898895ea29b288c66388ad114e1f843ef85d113ae26642d2514b96e2309a8a4c5190baa1c0c89587530f96191c33185530af144fe318913f18dd451e143834ca28b144c8a1c19b156a2da28a0c29f1cd144fe02f806b0aea003c89ec59d0ba944ee6ea8c2912653e2e1a68f8b06a544e628c8dd8a26f21044e45135823644ce2cc8c6ca263070c16c8405054624ca897ccc7114e31ba783c6311a3e28c41298cc7110222d467988ad114e07bc63787df0fc244c42ed8ce91e0e174407080d50b4a192c324870d0e12275c13087cf085e1b943de872b225d44c63188a31198e22b43f088a718de07bc67980a12262038a050c5d50e0644ac050800b001a057c03d8260a26309840708a310c62094c66388a703de22d438a88ad0f9e33cc63788811a3e10bc3618267225f044c3b487a719ce2f745eb8b0114ea3a8c53682db038a1584137826d02ce3c3428984a7225b2c5c70e512b8e061692894c783224f1dfc3265125820a02ac0758edb152a36246a98dc904720db4566809103aa074c42583050b22448e5c28b08a24312644f0511f896e38c263accb5223a33044c08c74a23b297c5c38590a2372ed429d844ca23336d4667849905320d2a88bc7ad0f561afc3958258a22b336c4608df8a227336c4608a4aa2232a546b38dc917ae179c3d685290d4615e2887c5150da219343c187bca21b013c026841ea217407c49c8a271a22234a736c0491cd9424e0229092900b0e1c6fc8805118d442602f86bf0ac1441e48389050a492f6e3a186190b2a165c5ed51058a8a365434685789503042417b81d115022c7c1b5484da206309c660893310c20be44af8a151099440e4468887198142d651389e113ba13dc4cb84c512221f325ecc6c117b2040c85a87650f3942c651384e7216144064cd89dca1ff289c66d8d1321fb407c27b50fb8e4a1c6c32250f99242419461789f8a1ef27fc63d8c5f18b231744908b01142a34fc87ac2d312c21ea41368c9a9ed325844ab84271ed143ce30b85170ba143c615b844100c243be3f182f0a1db04c403186170a923d82875cee1204143a6004800d01d9439e78b8ad6a1cb037c06a800ea1c704c415b8a4a91fb2e9460e8b2b11fa4386136816508522a1486fcafd05b5437646c90db9d52436658a8c14a1af125424483c7127231ac51c901b117222fc68889050d9e1b644eb90d59332193280dc48918d6125426288d30d9e406a869c81f117e37cc868c99720cd22fe45f88b90f990a6e17887e31ef60a6c24a89e0a19f2e946138930803f058c137801ea19b0ce419b80b308e632b2865c7a917ba2b84864c239047607440e990c7831a32b25b0cb6116d92fde30e8e7919d214648608bf6a16f28e485b89dd133631aa862c36f05b2430e57d8b1aa0f721b4138907aa183047c08d800ea17f3c5c3d550bd996a297c66089890c8942e630c85d70b2a415436887bc97b733bc3de87810f0a193448389d713c2118c2ee4bd997b210bc5ed87d52172304c57f88dd05b220e43f890bb914a2ed460050b9957e3afc69f81c3029208b456b501b891212541e38939088a28e446986d92036382a85bca3909ee3e3c4f050b582062f6421786c117b61e740a4908b107235b43ea875f1532223469e8cc1038a19645d250b38ed61eaa20ac65b0a2506a629085230c9a1ba43e6893f0d42382c20a81a8a0df18642eb859919d24154038906f20b142c64ee899b195142be30b8c490c1542b630b90a91bce42ae6c8864ca1531d2482950a79472336c46984f6a14b3a743228d7d156a03dc0e88147152a362411c823509620662851cd410f1e32aa850c88711b5427e0a58149015e02ec07e8d7ca13b125c1a9509b8efa16546d750998cc6) (ReplayFast.packedGroup 6 0x28d62958dfa819f1af4050918719662f5c5368bdd1cee1dac0678de11f023f446b5814b0ac2157c45b861b01ea03dc055801709f214a451e844d1cf217543098a8f0b2a034451a87529fcf07bc6da88ab09ba0ba2067c6bd230e02847c180cf147a3f4430d40cf81421af48c38f8319662f5c5368bdd1cee2c043b580cf200e35ac0a5855f209a22dc07a80ab0a52462c7f3829d05b210bc12c40cf81421af48c38f8319662f7473b88b103de23848c780ab028e03d408285970c2231b43078695001243a482580cea31f1af46598bdd1cee462c0a4518d806217528c5c0f5020a165c6d186110c1e1a548c4c7010f313e0e35e8f82a30f02845188cc7116a33cc45681030ed21f840a48a951ace37245eb88b30f4e15ec8c2c7150ba1460e07a8146a3031c8c8bfc765174945f684f8e9ca2f7166430851798d0a24ca12bc9ff04ae28028bbc60f0b2e31ba8bac7151cf145ce5788ab0a29f1d9c3d6513f818a4042050c0a104a5408e234831a9e6b1c6c79a4f3d82ce1c941064f078e362e92593c7d905b504765d28c1d12062582050c0a1023a3462318c98313f9159628b85d4823b047413343df8e86414208ec0a11e0e1dac1ef8b29147a047405580e101be038c872872b129611fc01a805f04c21b043d48bd317aa328c106820b22ba058c0b281d303a219dc0c78921196a2cac5a683f7084e12c45938529035a3cf208ec63101420f7c5948a3d2046159412e913f023945264c189fe823b057c4a5811d0232452212bce5b1092095a811c6311cf214644a5914e9653395c73943df84c218c4050902321ca00d407080e301563c1c259876b0d822ca41ef8113147a39cc4138c6f103210bc427885120a21c543d48ac117aa11c450a89d911de2fda828c9d713ba174433783ed1231408e130825d1e0e02842b288a102261e6c259876b0c621b048288a3d1ce63b2463787151bce21443d485d517ba2f442b1857315c234d4811823aa0a31b04259876b0e561ea45ee8bd117aa2b8469a8a15047208ec81389ff03a61bf40c68eb517ef209c21788228acb18c45fb916f04ba28f42b2815f20a243028b8c1e10a822dbc562516f9ce622a4637516d83a208e2050c0a104cd42f63a190bca2d71d147644f2d8e3e3cb28b4c5991f15459e3f091658fbe20ea768ca3b1da13a664b08a9d12bd34de0b181c497cb0bdc059833a84f323cc39789cc814318c413c80a114863a6466340a18c620284872827904c21afc5f2803501c2038c0558f070ed62b5c5e98bdd17ae2f546518ea314da285469b915d147a331c4588d77085e1f3c0e289610ac2456c0b1816722bf240c2898b6718394576395847f041608340ea915983a233ea69bc18f0a5624845a6427997ca0284872803501c2038c06f80ab1e0e1dac31884b30226228413c8a43198e209468e8837109e214469b8bff217a1c546f387a70cee2f745eb8a7515c22e5c536836d047217ac17b81d5223a16445c085610a062cf285ec9d7220e174269bc2791142044c259876b0e5611fc5ff87a920262f4c5ee8bd717a207540e88ca314ea2b845cb8d35041a38d41b7823b0bd628041518689223a05b486742799142044c259876b0d7a1eb45ee8bd717a22f545708b971a6a08e411d85ed0bd628044ff81d503a60744344852d108e248c88e859117022abc5da8b3d077e066413c816711ee10b4630c47915052f9605090e5006a038407180df01563c1c3b586312182455c13086bd165222dc30d8a3d0e56138c3d48a4b21c62f7414e842f1a6d2ca6783863122ae1dac25983df147a331c44088a90b4e07bc3e787e10fbe10bc41d87151bce1ea433b8bdd17a22c0453a8ea31a6a0b6416d81c513fe0a8c1378167217a0424786483b93ae17444f0870d0dd3118c4d643df89661dac395847f17ca1ea4432887717a62f446518d35041a082c0b1816703a2297c72e889d0f89095e41d833a819f07bc40d85970c1e18442e8854d07bd028631886e904ae457406782610d7e095c3748f070ed61eb45eb8a6d0142329468e8257019e1ba431882610d7e3c1c3b587ad17ae29b40508d770f9e32944408bd11a6a2f74751825d02be3a2c8ad8e9b095612c470e8dd7165233a48ac8c60965311fc4328b289d3727fc74d897f1bad456e216913382ca071274dca0113fe3974491898302ce44cc70e40a18c62057c66384e30ac2292c6fc84f905ce175473c885901413a666528d1c97f33a6473c42578dd2044c3188f070ed6456c8b282570f551ba631880cf22ae098412e86e9116e186c5fc8a3c8dd318c48ab86bd1e0e09843b584b31d3628f47648cc70e2a1d246f388811152169c0f787e10f521ba421785d517ba2f442fd85ff1d4634d40e19023a046280274dcf07096618c48ab86bd019e0974130876b0e561ea45ee8bd116023a8c69a915f1d3622042d38a0113fe1f3c491891f12fe260c72e87c502ce3754899c42d03893a6e318826122ae057c663913309de10bc74d8352a2bf3c1c3b5863122ae1af412e872b0f522f4469a8bdd1d4612cc130847f17ca219443b915f1102397450089ff02ce248c48f8983038a1f142168dd4a2bf18c48ab80cf04ba0984783876b0d7a1cac23f8be510ee1ea45e88d3517ba3a8c58084b302be44cc2178ba3038a070c16c8e5d02ca058c0c58363219544ce6a8805d2265))) (q (ReplayFast.packedGroup 6 0x342269cf531eae003a266c4cd09a60f1a7a6c90b1ea63d5c1a78353001e36d418482891e9a1f326d2ccdb097a31cc1f883c6850339dc0a440cf8142033c52390070501365e24b8d96951b3694068ca8d01a1369600b85609157257c8bc855e8bc745cc0cc42818502033c52385e3093209448e380ab069e0d4c1358da5115610bc8e58aff05b5472e2f18251019e0a045238499238e02ac1a783531b4a22ac217824d0d7a2afc69f81c503fe40026d2c26b04a2028408391cb085e36928e6c2db15f62a628e5c499147a04ec14484bf09ee32a423589dd13b21d2448c51c78bc609441408499147a033c35e80a1238e130c12684f7084222ac8e4c14b153234f457d8def22b6071469b82db0ac2059c3ed851305062bac5b451c78bc609441408499147a033c52386bd01420bb40838143152e2a5454c8d671946354c69e8def17ae1e9c3b387610eb6131c12684f722b610840e281c31a6e059c59e864516a6157c29785e114be39ac1de8401080a120c1b8808f041547164c189c69157130c4558da911c6467a8dbc7d30ac146a652f8d7d0c8a2ac40b391b68bc70a040678a470d7a02848e280ab238e130c12885e30f5a35ac5eb8bd5020203ec5368a152352297c2268b69151e0344455842f19c62dea8d4c0b90499178e35e824d0e5632646b68bd70bc646a28e3c2ed020e35b28e2d0090e5609328d7c64f0c9938362af8e0d02910a0614080a1019e291c8d780bf0d7a46828a1c7250e3643ec7348a5f03a208d2140c0a1235e02fc0678a470d7a0a041289143029610bc54c8d3d15f637bc0e281c31a6e0b6c16c8e8b0ac2157c0b38271008210148e1c2b30a262d9c5795143819e291c14084c3014246bc05f914304a144c68d48bd6850302840678a47235e1af405f8107028e359c5eb8c99147a094405f8107028e2a646f786bd1d16359c5eb8c99142a2bec69e8ad720123ea437687610e2a1c941408ba5085e309c89851c186620b5248ac8f5122946be12680cf148e401c05051ad9baa43ea8d0c769020a45a663c87aca287450c51e916923333b8456b51698eb21d9c45a8c771c85450e35e847f0e5640045e98bdd17ae328c6988e7714da3cf4105913f02863a2c08080fb14be157c29586450dfa271c4e488f110ca1f12775c14b153234f457d8def1c25226638d855f0ac214ac87d8d5f1baa2d7c8c78fb48503052c54c8d3d22b62a546a98a971e22041c6b68fa90f3a1c6c39284c721621d845d284f715e62ba4238901f07ee2cac17a8fb5066a1f54660828111320004158836a9d4f203c85a4e13885e15840e282db1f9a197400d826d1c25391e21a84e722012456215896086870cd417c8dd6819f1af405080cf1c8e3a9c1a18915235e37147c6824d1dd6331c7648d770fc21f8c895c5d5069a0c2c8954eeb885e1af45188a3d0ece1eb45ee8bd717aa3a8c5368a151a6e070c2af906519c6257c5bd803f1246450a48ac3431d4e391c0678915116e186c82487ff10621f8c27783529b8b041c5fc49158142391c75382ed068646bc21789151b8a331c2d388a90fc21f8c6f5d1690ba9371621786bd147a2fe43d7900901fe03e45ee8bd501722c047518a15099e0b6c8ad8ce315c60a0a48ad09d04d60b6c57f8d3f20010d0e75380a11c8e033c35e80ab01d636a401a91a1068609442178915198e22d46bb87670f9e1eb45ee8bd71d4639dc53681c51a6e050c2b0865d01f637aa48ac42f0d7a28c451e87670f5a2f745eb8bd51d4639dc5368a151a6e050c6718b7b01f637121a1c0cf1d4e36a40508e470156468409684c30d7a22dc30d90491bf22fc43ff82bf068a0d0c18487590f1620c41e387ad122a2f7412884f31d4610bc7754f8d8f923e328c3c523001d1e2e3c587910c993a9e75380a1230e028406791aca30f28f476487150e9e02fc80451458176052a7f3c6bd17f203fc08380f90d7a41347f38bdd17ae2f5473b8a6d142a052c2af8561017613e48c98e790cee412a7f3c6bd20021eb438a87190e461d8c73c864509f2297c2b080bb1d2e2dfa753ce470142033c35e80ab02962a6469e8afb1bde157c2b091af085e0b6c16c8fcd038a070c137803d0cba101434391449c8f033c05091991dae1af48d78e471fce0bb43d78bd714da2e5c8c388a1020e1d9c2f5857b0baa13e47314e47815636a472384c3116223848cf4e4781420bb43d78bdd17ae39dc536814301ea041c72381ef11c23a9c2af51bf89f217528dec8f5130625fc6fe51bb9e220cfa8dcc7c90f8e23428dac7230e3219128ccd1991daf28c476b5199a3321af405080ab0296359c5eb87ad236a402454c8def0e2a3ea42b084f90ba2165c0f751b7838a109c0cd81bea36b033c05084c3116228c451e8767209a22dc87180d8a3671c8c38c87630c8946be0678250a3331af405091af2366052c54c8def233146ce06780a1236302fc12651af819e02844588a3d235b413412651ab8fae10528d4ca6d0abd469e34091a58a26468e58b8e9ca3430bb4804519f856e04b4525519d9dc21eb27d4c7671f51466e0578cb4a3332fe40839186a32f215433989de97f305246b68a990e2a37bc5fc51959c3a2b9c1405193800e133c5b68b5f0a861efc48f841512ad4646671896119822d9c20a518f8fa6144a7f3cfe71161461e0f7856109f23762753c5291d4d) (q (ReplayFast.packedGroup 6 0x1acc748894f13f9355e3ac859723be02ac05d85d51b46145438a878b0966355c8fd91e2a3bf165c8ef87150e46368c2e880d909f204bc7fc84b31cba47b68f68c5ea3bf165c8ef84b30499480e63785490ac603646ec49eb86b231bc2cb88190b4e346441b88270e5611fc4f59207095212bc905889d13da480c4e391fb11ea37f2905c4af095211fc39580bf24160502907cb23154205ca906c9c713d2255a905ca97152a2a646b38d311a6a28545eb87a90d4e1acc75b920b13d226044d8864512b210ac6ea520b93f2253e4a789c6a40f11fc39580bf106e477c44e920323f6375c5529206a4131acc74e5207817e050454b8a991ace328c7888afb17ae08343d486c10d663b7419a920586ae0b52901c0bf240331448f6ce770281477e6ab91fb23be05028f1cf0d163e2c7469f8c5b23c5477e54a91ed1a6a26044ff4d5798a2311453a8d4b9a6a0db44ff82f312fa216a4f5c0bf06b231bc68c8837104e27ac0a3482398de20dc68c895f153a208a4f5c7630eba1dac23f872b152e2a546518d311aa6083410591fb23be22744f58dd7138e23cc74e435998de165c40c85a71a3220dc413862b01ea040c07f80f90c1e18442a485630eb21e2c6ec85d10c9e02ac06c871508fe352c25484af06b247f46ab8334a3fb09bc1368cac9a97352c8fe8d579aae2c4a8fec47f23f603e407f91fd1cba47fe6ab8c5ca3fb22741ae8cc1066a09bc65a51fb91e221dc4e64db1817e1cac19d833f041a273417c83db0fb2197c6d851f981ea040c3c58612a3ef2cf40b6844ca3eb15142fd8de721e547ce52f90fb0f5d47c61b791ef963a2b728f6ca97152a359c7888d3517ae095c35987a8a3d71eac3d686a7236941e605f9078a3c71ea43598e5ca3bf38d4719847f0e561d743b18eb5138e27bc786800302d6353a8d4cbb11899450658d8a991e1a02ec0a050798e563fea7e5cf3d227e32ba562d1a902c606fa49bc6c11dd10c3683c90f2819f033c49b8ac51a3e28a41868fcb116a34746da899722f2216c2e289d69f970c3449b849922810c360508937158a033c68f8a47061a3f2c45a8825102e34748ef8db523c60d3c1a683e909960a647d48df90012002c09b8244a3c70c4c6ee4fcb814224dc56280cf1a3e291c1868a2905da478c40b8d1d22821e846e984910292130449c8d671be6382c5eb89a30eb21e9c35186bf12f63f2c1285141819e24dc5628a2923c6347441b80a1104a0bb468f8a47061a052454a8d671b12354c5eb91ed0f4e1afc35286b1088a09448f584f704b20d3c25282f3047608e452a836703aa45028f6c7691e02131c4b684f6a3d736a401a80eb0292359c5eb8a9915f62a546c4844504a213dc3b484a50f4e08ec11c91250d4a1ac40e881d5113e4184734829f05a9478e56280cf11c6347a8e5c44309ed132626482b4a233052c785c0b919692b168e58937019e290c4128ac50932205c68e8d771b6a3c2c1a780e90b9a44625b4c0f5020a3e72562c0a1019e473c3b391cb126e290c88b8bd714da2f7473b8bd31a62328c0a4814b020a040407d80ab04a2130c12686bf0e5602e46be8a5f158a2da48f084711ba60fdc8f189c9138e1f4420a8c9ca3c7260c4c081e31d7947861a784f7061231aa8eec9811e5a1f444e351cba3961d9c0508107126e474e1768ddca397033c8e74a8d951a052a8bcc90912c6132c68150a59a6a346a7e0c74f23a53ea64058d1d145222d47058e431272215c7b28fc11bf124de7d491cb019e028452191cf23b6429466d8d1d1a0645e449b50a5a39602840678fa9239e476c8ee80bf0296359c5eb8a991bde1d9c8f082511a3a20dc8f186a50d6242943d551e9a2da1642852c1050ece02fc0a58a9915f62a546e4871b21f62cf45d28a611702479c2f385910006001485251e78a5a14bc660827123cb0b6c16a83fb0565478e68e88370ece1e9c2af8c9d0e4a1c6c296852b0a5e42945d285051981478606791cf0ece472c0508fa923b6477405f814b1ace2f5c54c8def15f61afc3d387250e36347464e855f106e14b4295852f21f62e945308cc104e23f3416a842305654776521849b0e9e27844ee8d1d12e6267c27b84bd1c05476e8ed8d1d106e477405f872b08fe052c54b8d6719463c445eb820d0416477c3d386bf0d4a1ac41288e9503a2074c59e8d5f160a2a841838edd0669477e52188b51016347466d87590ed23c04721893910ae3d94164804f1f39477668e883704b21afc1268769020a052454a8a991ace362469e8afb1bde2f5c2af8d6f193a1e9c296852b0a5e19548da871914c22e941598cc104e20b528edc767222e2f7473b814b029202fc082824ca3b31e343c98de70c9a241c4eb51d793ba47564cb8d1ca05b39a45d2902d14a9474e24789e0a26710a489951d195922e1a7d4c0a1019e290c8e781071f52347c8e891d30d7e3f446b58d6d0e2a1cac85b901f1272238c78051d3a3a2041c22282510ed23e046ed8ddd0d461c5485b84db11c6234a8e8c259049a1afc3b48f809f53028406791cf020e1d9c45091d104b202fc0a58d831ca63ea46ee8a950a561bbc3588d891d3a09447c98b831576074417c8590a3a31afc7d451cf948e455a8e5c0cf1049471e3ae87aaa3671eb48d987ae9b3336642c851799272407a8b9c007196a2ab45958199130624844fe5007802e) (ReplayFast.packedGroup 6 0x75c4408d7702961f8454b8a95194634c46e482550eee04142f585ed0af614ac29785d10e2a1d1423f820d1d2a082c04891f717021644432913d92fe272273dc0a11ce6186c06781071142052454a8a991b12354c6e48afb1bde3b6471a82550eee12cc76585eb0bda08e46d08e7b0a5e1bec04882f90b2247f45c082db155e0efc21481988c37033c519862f198e169c3e78cf3110209948e78ed5085e028430d81d71ce61b0c12a825f020612cc0a09141152a34f46a98d371e1944e6427885107bd315604e85d08ceb315433a90589f331e047cc51118b2a1b42739c0cf0c5e02845198e73225e2ca4440916f04aa346441381d718e312cc3bb810702822a5454c8d891aa634d457d8ecb1db20dbc71a836d14021a2401e82f723fa0b6c215842f18e1075e067862f014202ac05f916a819f033c31581d7146244ba81dc0af01f6051a80ec08114bd3cae0a58149015e02ec0808a5e9dcf04cc7954cb982663c82470cc6f0b2e18ac28a8563203921f607a81031e411dee35987ae89db1dec23dcb3d1795075e067847b1652075c51e4317801a0c5c04b838b1bf2104c16441d7819e34640eb80cf08f62ca40508ee70ece209c63788e1106e36d45b48e3b0e561eac5e98bdd17aa34c47518e77142a13b4360842f19c6208c4af8143038a260448f81fd176a27245fe887c89db02840eb8ee70ece033c315847b165231bc6da8e3b0e561eac5eb8b9711c22da440c88271972146481d834f09da124414c503b819e2ca46d484e31ffb37e40278388997332e463180db227932e689c8da9197236d42e8885b0e0a33444d4857900ae29a2773c0cf0c5611ec45b882718de20346da859720763b9c21dc51902623ff20ebc0cf1a32033c23d8b290142075c3b3882711c210ec3608ad7085e2f747e8879d1602130c07a875785b20a74525443b8142075c3ab825882ef124c21d817707e916762e88e790af616740558c632222051a89cc5d5197315ec2cd85e719a214a42bc47578ece02fc3958e2883af11ec06787570e56075a3abcc6f0b2e22dc31592030c1e04c409580d92272003a0ebc0cf0c5611ec45b8c6f0b2e40dc0508827017e11fc3ab86c1085e1ea45e98bdd17aa328c5808ea31cee285410582d905b6070c0a088230116075c01c840523f91d5e0678c6f0b2e18ac23d88b70eae3764618857519711d5e05080bf019e18ac23d88b718de165c81b8837104e43a48e980f5026604ac0078011028211fc54b8a991ace328c6988a1517ae083474a91fb0f521d5c35988f50856396c4ac51d38b2e183c30885450ac61744380879904a140de3ac876b0266184223dc0a108f60bb477a80cf206e28f48b7503788f640dc3b380a1020e474a77ac1071de9486641e8590a42f260c59c5037819e31bc2cb862b08f645bc470903b0ac6182c3ac85750a323464050882710320bb481b80eb213a368c135829907de0f8c8258dd10d8210bc90ac7a9240b0b6c8f5cb0117b940de067847b18de18ac8b788e1207614542cb85630c161e2c3ac860f0aea346441b80a1104e47ac17690371846481281bc4b3152a359c6c48d5317ae3e4c11d87a903a607440ea86a70d821acc65c8ba5167636a45848aad006a0c1481b8198a077165c3158dd90ba203ac6d485490c1e182c7268701207547ae067862b08f645bc07a8c6f11c2165c30785490ac636a46ec447b819e18ac05091eb08f602ac05f874f147a3b2223dd1eb014211ec0838767019e346463788190c5628f4739884f10a2414438a8ffaa3d711ec05080cf1a32209c31591eaa427387429b8dd6a3d7041c0a48767020e41e44508a951532359c6a98dc9142a2f5c76c8e350bda17ac3d687ab23d619ec2bd86ef0d661c546ea8eb50bae10ac4ac80d9006a399a905c4b3140111ee067916f08f628f2902cda3015605026abc5450ac6379c2e8447b819e31bc2cb88190b4e18ac68c80a106b227ac901860b0eb2355c23d8475049a12cc8b987151372368c05591df1a6a27f449189211baa46d28efca95028d45ce4f58c6f0b2e20642d3862b2406182c12684b308ea11ec3ac83591a3220dc41391df113a481405580af01760c9c199832d0baa13e4909920b0d82370c2598d891aa634d411d836714aa0a7c8b95213817602bc35988f30f522f4c5ee87dd1602484676782d4a40b12cc68c8c6f106e4814413520b8f522f4c5ee8bd117aa34c45708d35142a08ec90388f110ee255c4f289c2a40f375c90081971c39481644e8141152e2a5454c8d671e2234d457d8bd70f521a9c359920110ee09c49028338a403375c7488e1d124627f28efcdc31a97354c6a54d57819e31bc2cb88190b4e18ac0508d1913d6480c30587590c1e0d6441b88271aae22744a780ab015e02ec2ea8da30a2a1c54825878b0cee12cc69491df0f55478e16d82d904e23b3a8efcbd317ba34c453a91fb1d9e3a441b3832b139134a63598d2923bd253e44e8c6f0b2e20642d3862b13d6480c305860f06b2346441b8827129e1c5439187191b46174406c84f9025e3fe42598dd71d3a19dc35387990e163e141798141104e2a5c54a8a991e22354c50a833506ce0b3c411494f913a48048fd8dd7129e12a425789ed1c3a23d44e3494fa40247ec3ac894f0281477e35988f30f52271c5ea89e5142a255a4a7ca951ace34d45eb87a90d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d74055814b1ace2f5c54c8a151bde2a5c78885610f5e13e438a872521f6174474e85970b322c5c41d80ed11de00444b08513085610943e98fb51ba9459e52380a1075a45dc40d8c6f0b2e355c8dc860f012e459c09a51b98f221e2c6f3906aa2ef2394050481b948e31bc2cb8d570c1515ce2b9881b0d7e45dc7e8824d0156052c6b38bd70d7e32628bbc81b01420ec41d680ab0ae6052c6b38bd7153237bc35f87af0e2a1cac7758a470ac213e42edc5db0ba1206e05083b10ae60eb4055881b020e051454b8a951ace328c7888d531b922f5c128825922df1da423f872b1d2a219410687a70d4a1ac43228e9d15522e0c76e86d7067e21dc6eb481b81420ec42b983ad148e2394128881b1a3a165c8a89167a1d209628a8cc6d229b025c09a481b815632dc54c8def15f61af482690091f0215842af80d90e461c643b280351d3a2c5c5b785430f7e0a8c40d85129e471e4c32645738ae634626d9c59521e5253e5678d3d037d167627082488ae718ac05083b1075a02ac79181030ae61da465b91a1152e2a546b386a70d821acc6a98dc917ae1eac38a87191d3a2e945c18c6f106e167427c86d7198223c443b87dc8daf227c15185eb06d6024c2c845739e46040c05083b1075a02ac36b85730d8210bc0a08a991a7a2bec50a81c519c631bc5fb82d905b620dc47a88f3054609bc6d945738dae03642a480351e4618ac05580a100c6239463785970ae615e447081978c5631bc2cb85730af213e405088e50c161d6408183b1075a12cc8a6894f22e61c8c38c8197028d45366378d4b23bd15ce2b98cd10e76174236bcf23020618ac05083b1075a3a6c055847f21d21cac47289eb18de23842cb85d1208a454436b8a59828241d454b8a99194634f410581d114b11b5e39586d702822a5c6b38ca31a622f5c74a820b03a645328a8c66d004e308c07680970c2141162b69044a29b15e42a284e109e207340d883f7083a382c6f9875912fa1ea44e386a71d691b5e2b486d7225b308c3054f239e460932895c8e522ed3c8e0558f23020e051c6b38bd719321b041284f2381420eb41d88e9b01560944360842f11ca27ac79184c70f2a05047058a99224b247450a895e9e4703d431580a1075a0d644728f2318dd3fe66f7855c80ef008403b4ff79d2a03dc6574f8d8d56418a778c8f30d6e2582764c9ad13bd3a6e47480a0819f033c5954deb99c640625bdce5d1653227466049b9974a31044c947dd84e21f7212bcf350f521c9472d889704ad23463b18e9c91673e143e6486585f2219419d461b912e186a453c7cf0f99206e13782d4832f12cc7788a97152a3c446c48d350476065c4dc89fd12463fda0cbc4b31ff2095c72d889d13fa3a444da81971d510f7e4798660871b21dc0ebc271067d033e17b8cb48143033c31781d7229a331c1ef88b7194a35dc3f087e3014244ac76440a183ae03ac05580cf0c5e453466383df116a22dc4588b29194a34744598d770f9e02844408255071a1ddc0a18a95153236246e48d351a7a37bc2f6852d04ca1b0c2178d6f1a6e3a6c8ad8b7b095644b21efc0cf0c5e075c8a68cc70ff237ac1ef8ec90e7e206c46891b910a621441a6834f0baa00c41f485251f19206e1ef81d7019e18bc8a68cc7115a229c3f087e30baa0d340538f8a87bf37ac0eb80cf0c5e45346638881014245441ef8d1f09661ddc89243df83ae03ac05091511b5200d40558deb020e033c317914d198e22041ef8ed71036209c0f784b30eee20dc13286c302863a0c54a8a990a5a36246e48d351a7a37bc74d82390bd615840ea81d10a0a44721efc1d701d602848a880ab1bd6033c317914d198e0f7c89782650d8610bc8e443df81d636a401a80ab020e1fe444088d1237212cc3bb8837109e21440a083df152a2a646c48d531a6a3b2c11c836d1c6a28040e981d503a20c144908a9d160a2abc22683bf23ee066423e842904e62a0a8a8c0cf04a937ae0eb80cf0c5e453466388a90b4e1f843f18deb01d6075c6d480350156033c317914d198e169c3e78f0901423894679915104ca1b0c2178255071a050454a8a991b1234f457d81c522b6369c69b82db02ce0a0c575864509661dc4864514d819e28ca89cc7c5001e004452f50bd96460a942674f8d8532209a77dc97f107e2722768c5451df631ba73dc5d11cf239ce04e85a49c27257c4b089f111e623c49004c55a1d203b404b8c6c8c370be4432897f1765075e73980cf0c5e28cc30d81d70e863b4466387f91c26206c4598831229a1f8462a481b8c5e07bc40d91389c271d0c3178d1d109e214485e802b0ba122ce067862f198e1fe43a188311f1a459a0ebc0cf0c5e39ec76b80cf0c5e39ec68f8e730142186c5198255020a052466381d7152e2a5454c88ad1946372469e87e11c2645ac2e887bd0af61d64459516b8e2a1d1423f820b03a2099452c86c3085e34da709ce7b019e28cc31780a11a3e095466388ad0fc21f3c739861b020a052454c8def15f634f454a8dc91aa622d444086a30f6a09942e8842f1c2634dc2bd81c31e1a08bc4594e7b9ce6028430d80cf146618bc73d81ef106e331c0eb88b11102041c0a38a951b12354c6e48255020e1ddc25985eb0bda0dbc76582390df60244296852f080a16441588a61170d45065b385129cf739cc050861b019e28cc3178e7b198e) (q (ReplayFast.packedGroup 6 0x347405083b51e7e0d1a586ca4d0f622a166a08e0a90ef0d1c05083b1076a0e8c1d6807d1d3602ac12f825509d6099408186c3085e050454b8a9919463c4469e8afb142a07146d382db05b2059c13882a30bbe1d0c79c89e08bbf11fc4328e951bf50d1e03e8c6f106e2a144138d19015602841d683b5074609540838141152a2a646c48d5315f6097c132842f05b60b64138826f04da0a8414f82a30f8a478c74f8dd505ee33ac2538a710bbe08e2015c0a10056055a10bc52d1b0500ae10b83471a32028403e862f1d3602ac1d188a1020e051454a8dc904aa13ac43b8777159a1d0c2bd89e10ba200ac8834347842e02841d188a12009085e05088e500fa18bc74d8a85161a1d0c6f58bdb0ba200ac88389e1042e31541a35045923e248c1594deb9d3601f431780a1161a1d0c54280ab075a0ec41d1825f04aa13ac1328deb085e040c4ee86c30af6165c2ca8141135a2a642248d3d201a0bdc5384b0d950a028403e862f161a347479fc5971bd723941d182551e7e4542586ca8500fa18bc05088e501560eb41d883a304be09541328f3f020611fc361842f22a205045d1857b152e2a6430d8ca3142a3a546f54a858142239403e862f18de19d42cb904490ef02840ab807d01560eb41d883a304be2a14083847f0f7e21dc58651b99bae30928a5c59519dd2a161d8825f04aa099423f84b30206050454b8a951ace328c7888d5310ca38cc71a836f1e1a0a8c1378163227e2c343e289bb1baa10a4542514383a24472895c6a30f79401603e80ab01420eb41d883a318e2095279fc3ad21d2097a77ec26d08560b6a775c0ff01f235f203ec0a100fa055a502cd1d132e02844728e43195635044b18de71409269e39c899913ad24364cb917913ad203650a8f388e170e8c050407d814201f41d146d98db219322b9cd411272193448683c68633269c38583c7036324e470541398476062c86440e78c5644ac050407d9d3602ac05083ad076215cc0d880e7020e050454a8d891aa6372418c86bf00fa20343a780d909363bac4ee91d5020e22843b385ed0a52093409c84b31d963cfc1b7480d83620c6435f80ab01420ec41d680e7020e05046b38bd7153237bc57d8d3d152a37246a98a971e2215cc74d9133101a22647e884c711ca34744cb91d91c8539be4ee89e1133626644848907078e193449c88af8f26382a44cc6bf226610bc2b0855f038a34dc16c8fcd0a56059c289829f11322d7c3d3875b1abd203608388a10ece3b6471a85ed0f4e375429590fa863315cc18c874f1d36126c4f088ef015606c405083b101ce041c8a144d98a82452c4984319815606c405083b1075a039c08381411532285469e85731d3643a445788e518de203440c8d19132e0b1c21786c10632275c4ee81c311de407c272895d09b2062473748af81420ec41d6862b0156039c08381411ace2f5c54a8dc91aa62a5c78888ae8bb7070c0df83cf02c6375459586450a7232d2073c0a1076206c42b983ad0156291c07390050d7e052c54c8def0ac213e477e874f1dd6176a77ec0a1075a0ec48028a4719e602ac0a58a991bde157c2b08afb1a7a43a477e91510b2e166468e80ed085e00440e281c31b4e0b647e6816703160a8c8b3c51316c32d842a14efd9d36291c679855f0a5202841d884c70f2a382c77e860b0ff6172c41887df243540165238cf3200a31bc47090e90b2e1d3c2e840e7a2ce039c12681b101420ec41d680ab22ce052c6b38bd7153237bc07386bf148e15cc74d91b923a6379c3c88efca37347243d65167836215cc05083b1075a3a6c055900521d21d3c24d89e111de216c081914382822a6450a8d19085e1b044b05005948e02844728c6f10b6165c6ab914d0c1d216e52380a111ca31bc40d8597237106c62b980a107620eb474d81b110b640147348259020e02ac0a28d6717ae2a546c48a971e222a641a182509cd3028473491d709b2407c49c914323aa275a8a1c9d1120a22b46f94e69888a02846f386cf1a8225ec47289cf1f210d0e3b48def15f61af42b0855f1d161e9c295852f0e2a1c9438d90fb0686278447791431cd240f6212903ca28708ec11a84ad08a607440fa81fb1baa47f42158a8286871c6c3928e9d08e2407c1fb8ea922861f4c1378342a00b096408380ab028a2a546e48d531b124014128485b84b206c4083857301420ec41d68e9b0156051c54a8d891aa63724128900511ca31bc40c8d19132e0c6427589dc86331d242e5885b01360c641e1848912322762802c769020e22842598f93159a38d42f68ecb06da07540e88687007e0be480248af91421d9c76c85eb1c6a34642bd80ab0f5a1eac35386b30e2a1c6c5d28e9d0ba22cac5c1851904da11e4076833f010248620d8c2590ae63a6c523916704a2039c67980a1075a02ac65b8d6717ae2a646f78a951b122a5c7888103076243a48a885cb0b2e16542cc8d1d026a22bc07686bd0022009c2b0855f0a52184c3ac878f0f4e1934392871b036213948808434836306c490dc4eb13c106c63ef8667106207343f58189036208d41fb81d103f63aa43e992018a262d7c8efcd5f0a66133a073ca470ae63a6c7c191df0e9e039c24d89e1220e176a8efc0a1075a3e0c52390e911ca34742cb9150a3a7347464e85971dfd3bf652380a111ca347477e855ea39f14a430551c98ec6) (ReplayFast.packedGroup 6 0x1c543a187450bbe041c05f847f04aa296413245df81ce177c05083ad0e8a02fc3a183a30762238412a810302822a5c54c8ca31a7a45aa2efc0e70e86293433b80a1075a1d1438a83a30762099412a80bf08fe12cc081907502822a5c54a8ca31e2234c46a9820d23f6059c786889d0bbd0d0e0828ddc82ef135445740e78bde0d0c05088eb11ca23a40bb80e700560ed41d1874b020e2f7c73c84f902922a646f78a050ac12f7e8258d4110fa1da438a81491ace2f5c3d38a058d7e096243ec4c7115d1d2e05083a3076a17bc40b8d1d068623ac47288e902ee039c0158a470b2e3764825874b17be35046bd878f0a4a0144705800b026a131a2f7c343014223ac47288e902ee039c01583b507461af45fc8dc501ea040c43e84c70f2a16542cb859913c6184c3a5854f0bdd0d0e0508343076922666518208868705dc05088eb11d2039c01583ad07620e8c05f814b152e2a646b38f111a7a2bec6f78bd7209a0d0c35f85610abe13e473c87151bce1e9c33b8759140a226421782d91a6e3f340e282a1054619748b34343a09a05dc05083b1075a02fc0a58d6717ae2a646f78afb152a362454b8f1119460e8c47588e511d2039c0158e690d7a15842af84f90a5239e42ea87151bce1d2412887a70cee47241a187590ebe184c2cc8135006a423c2398479207a2cac896916f974a1974103512d9d3e2cac2818ba4a11f082c10681d1211e197400d8d7ea09b05dc05083ad017e052c54c8def0746413468e916f225a486c523516f82ee02841d883ad017e052c54b8ca3209a359c5eb8a951b92354c78883a3243a45bc523521d81420eb40bb83b1209a02fc0a58a99152e328c68e8d6717ae37bc54a8dc91aa63c441d1921b22df041c8b78250a437028447588e502ee00ac6ec859709f219a42ae8c23239d48660b18d7ca40f11c44f05203926a1f328c3cfcd0a2545de3ad871b0f4d45ce14f8368943f129450f51558d4a3a72896c1070d7e1cac6b6508f84da40b61e782da9b8b1af46e24ff98d9e35046884fe791e631fa0bbc0a102ee0e8a64fc66d0ea518ae384862a93471d3c4ee462b8e1a32aa0bbc62b01ce00ac0508a3102ee42a44728c6f132e327c7fc41779a3202841da8fe7020e0ec40738a31075a18ac01588e518de20640bb89a30bae39e442a859b0a2a3fe632684e11e03390c34b8df29347041c38a8ddc90570a7c16941778eb21da42638f011c8626944d188550bae175438a86690a321d4c326882b052e250c1e381771fe31b046b64fe781ce2386679802b11c2376463740e78142039c1d14e9b8e2a1d3c3d58dff817e3b82694c7ad1be23272523ca47005645524f5c11105420dba40dc16519f635f44c58e1c81cf028407383b48dd309c4169435982ca058c6ea8b2b0c8a162465a40e7814223ac073810711421d9c01581491bba2a5438a8dc91f1107960f283c681cf039c74d83ed06b2206a1f6ca47005639e42eb8da30b2a1ba43f2866f07da246468e43ed8dd20f0c1f689ad13b91ba64eb86e913c10d660738a47005645540738a47005602846d1835918dd216e07f814881cf039c40dc3b501410fce02f908e81cf291c01580a101ce1d241f98d1911ca347440b8dd90b2e149427c8009001631b409a80f50f1605243058a990a523fe21f9c0e71bce19dc3a787490e2a0fcc8008bd5142a2f5c5368bdd1cee1af42af8de11ada40242b080f90172464a1f9ca470056209c2a2917710364724637885b1bb215d428c87591d3602841d680bf07e61b044f543f3817e1d6433b84eb09e237440b0818707e60f244ec897d1a521ea4359814109662a5c54a8ca31b12354c69a8207047627f40ea8923205934a605f8c7893d731e43d440e781ce346438a8a47005645dc68e8817101637642cb84f90cd21494004800b225a31b409a864b0f161d4c12586bf0f5e35b45eb80f514da37fc6d7473ba0ee1752073c0e7148e00ac05083599fce0eb20cbc19b1cd62ab40b4800681cf1c54523802b01420eb41d8917706b227ac8b98c6f2406412c39d8dd90b2e182c28c87590f22039c0078035032e1b0421787a917a62f746988b011cee3fc416d83310281065e2598a4701420eb44f5920318de165c3058759005637642ba883722e60d640cb80af01761eac65a8bd317a234c469a8d4b23f634a45bd40e7948e02841d689eb2406039c63785970c161d648b98359013e3e144be89a908921eac259883717a62f745e88d3115c234d46a591fb138e08ec44e8d2911ea481a618cb851981153e8c3864d0a42147c2a7800e8877175421d8c30a42f04c400751f99302075437f512da09615448964c3198622f7a459c5990baa145c334904b0c9a308c61887050c16027c2a388b2a3ab1dac0998ea4a3a704ac8214c818f16048c64051878a9615348c387cca393041c8fc461b952e2a6430d8a151d31454648f8dd6a29312a417a8475242d441e4c1898116593156254914890ef0b6c16c8347854247f203ec9070c9900ae1a3802b0142239403e862f1d3602ac1d683b1076a0e8c43b8d1d106e097c12a84eb04ca13840818141152e2a5454c8ca31e22354c6e48def161a31544b587590f061dfc326864f1e7e0e34802c90713c10e3623f8e951d3a2e0c36b838d0bbd3cfe29586ad0abd37ae0e984a7047125ae705896b0f79315603e862f10ee))) (q (ReplayFast.packedGroup 6 0x2836235869f1182230e48289d88d3f220446d887313ba276474d89050ece22f20bfc23d04a6008412680bf04a2130c12a86c102fe0204093869f1b0a052c54c8d671a7a2f5c56b87af1e6a1d643b18729049216640c488c300022b12461c6c11ace2f5c3d787251e6a2b5c3b18e9d162e1ca475f8c13153237bc69e81c3085e230c731918f11bd230e6b38bd70f5e1ca430b9037141a22f234fc1270986095451384f71bfe1084261824903120dfa0bfc23d04a60944261825502fe0f14461846b1bb239a46c28a271a56390c40083830d3e2522734c021049a02fc1288dff8eb246626ecc17f118611ac2618dd9118a289c3ca8e429bb304cc0bf88c3062a094426182550d8208f41298021049a02fc6ec8ad70f5e1d6439282490c3606246ff8e11885e0dfa6ffcf491102220c4448fe9114e33026ecc253004237fc1264d7b8a92003a461c17f0986095411e82530042093405f825108de230c4cd4a0d9ace2f5c3d787150e520c32502cbd715ad05fe261825304aa008412680bf02fe08fc65484f7144e0944461cd85026631547ce44f3870e0e2407a88811d8908fe12884c3008e22043c3829d071105fe010831b0f92215c0bf84f313ba27641f381af8cd624620bfc4c304aa094c010824d017e094427b8a2702fe10bc8cc893706fe1e1c3ae87630e4a28120bfc4c309ee289c010831b10b2214c12a823d04a6093405f825102fe0f1c6898a4b209203d466f417fa33e003c1e0828b1b0a04cc0bf878b0492185434e81ae82ff244c0bf83f4847b094c010824d017e09442618255047a08fc461896b1af63e745258121053a1f243e58859141a32a487f831f1b0a371630885670c2936163b3888f21cd35ee1298021049a02fc62a4c71904222f262ac8811e91230e11e82530042093405f84691f3a2204023437f8d82052c0e182d19a7a2a620f2c88121cd04860519022804304841ca80211f3a220424c81e5069d0b06135834a83472bec13582d08043008409083950932130c184830b12d609440d187c704a609541608a4b06fe444a160c29d05821e1c055835286ff2204461876721cd068e2618499072a0c246da802102421f340d18a4b053a0dfc1a980ab04a628364b582510f0f10bc3c382d886ff0c2c184829105260f1c15f800e834736d43e6830b0612008409083950932130c440837f18e20f1c0f2835304d60a4c3f3800f03463154639824d224227643828a0d148d31564b58a2711ba30545808d7b083e31541264d7b88420b6a638c8810f9a1264148835303cb02ac023cf4904a5008609083950932130c01081e506120c2c6da896b1952003c27b82b7233e289c1268251071e1fe445e82890fbe0bc40238c55083e0f1c72581810c9219b47644c55922e192c34b8a4783d609220f2c021072a126426183871f3a344c15c82b7001e13243e6884f1d420792264c289069500861ca8499050e0d2c2618287148e008461d8d1317be009c24c83091b6a0dfc1e387cd1222132261dc3951ed60e1a523c39509320d4a090c499025a049c0078121148d2f7e15c839505e21fe47cd4a47850e0e541a9834b00420df47b54121824204cc07a83950932130c523896b211222044478a2704a20524217824504aa2a6470586c12249291e090813301ea12642618309047a05242378ebf1336304c6db496b98d628e427b44c9899232a472548e581ea2314525478795fe1c2e75f814a8c5f36142b0461b8eba1d8c5d245ef9142041c3b384b30f562f745eb8bd115c22e5c69a8ecb04722b342f68c5514021a1c01f857d0b02247c8b8440b84de47340a243ed9f6e38721c6c29f0815028633186e2805702841da80a100560e8a073c26b06a100ae30d870b0f0e0414073862f07da17bc5238a41005602841d683b104ca097c27584e10bae39e405f8d8f09f22a5c54a8a9919463c446a98dc91bde239468e8c9d1e7e25ac41b88550d721d641c689dc8f0f0fb40738a410c5e17bc52387870f7a33bc01585d70b36347254dce771b1d291e30d85ef01ce18bc01580a1075a0e8c08388a10bae15ec12f8255017e1ddc72948178f7a452c30846d38f7a1b4c677859517be174a30dc5ef07da291a2f7c0a10746039c1f68a41014217bc27088e5161917be30d810701ce1d143a187150142205c2f78777075a11fc05f84b302822a6c75f82f520d11c2e1f68d188c371c2c073825501ce186c5264bf98172404240bc0e704c9186e3c0861b0e7e0fb4073862f005602844728d1d102e165c6ec8bdf8a4a1844004800b02690fb605083ed07692b1e05981d10415296615881e1158e2bca502c03d080a39aa475c7fb106123a67788f8d11c322bc74e461b81ce29343c0861a8d3f1a7c1244129825e04a230dc0e70c5e02844728ed08bbf050416d80ad01721f5476743ed81ce18bc01580a10746177c1f682650c36041c73c84f911c21b0c70848e181ce18bc0158a331cf2175c050910f0a2e13843bf870d115a390a30dc0e7146618bc01580a119e61e143de84e10bae39e470585950cca30ea1f6c0e704be17bc05083a307da0ec41d680bf114231c22f7c0e704a90fb62ef80a107460ec40738a33075a18bc015826507da17bc36182550bae15ec12f8103085e02fc0a08a970c3622be38f874b8ee247e22f7c0e7146600ac85c45df81420e8c1d880e7075a) (q (ReplayFast.packedGroup 6 0x403474f8c070c8a449408580b50dfe157c2f58a77108214b44f6835b1145327686b8d190ed21afc015825d0e521e9c5eb863f14da2f4c65184711a3a32742af8f3f106e13fc27e8e810a5a082c66080b5196932860c78b4a8c7f29b4700401f904a0ed45218d190d7e435c3b4802b0e521e9c5eb8bdd0196328431f84ff003d328686b87691a321ca46fe82610d7e1e9c5e98bd719aa29b46504dfda1ae1da468c87292296435c68c826117ba2b847518bd319461da439480cb0d7e44cc69b81c3219244940c6821f1c3a35fe239820a9943435c3b48d190e52098435f87a717ba3a8c5e98ca30e52032c35f913303861004110818f0416157c71384730a5a219c43c8dfc8c7f2e2c3b487290842328425284f704c218fc35f8d279946349a650cd7f1942459a86bc3b521ad35fe39480cb22ce2f4c6518261084610a47f2912508e6387231fc0cb08e2082c1068fe503a20f3c1fb84231afe407c31f887b1c4d459e394914b97fe1e9a7f2c20b1fca0832892d0c9021635f2880c103029143662558b2aa1af189c8ab508f85e60d2a826d01b21ae22e47fc8de68a4722fc30185230ba940de6f389e09e0b21cc78250238312107a7f4c3d1079627327f2c3cf1d3d34ce69988de9b570dbc6d588dc9e47033c089889306d53c1e60488d89e0b032c72290d9067d3bc674f82089da325ec3ef891a9d93223c85f4e9b81a63f92067c2f5019d39be5108e03091e4402727c457011e32b2711c113047134063b286a50f4d291e11b82330eca020c6574a238ed61da4679470b8fde0b6c16a83fb0082150c44982b28dcf1bb432a86448aef212c2c99123060d15be05e814a89e703dc6be44e5933234aa20eca231a050dfe6f98f011291091e6e98d13033a0e22120c34d033b36d4833417799b60e6c27b41219122223c099402182ee13bc128819d04aa05dc24d8021098604841cd83a109ca18e405f837f221622ec469412182ee126c80f80210986094c05f81210832090462a8a4a824305dc010901f04aa126c12980bf09ce067424484c3024218e411fd0a71176442a090c37f1a2613cc09081270706291c122831b10ae390a090ca4b1102214c87381211e0906761298177203e09540ce823f0936008431c8250847f192432584c30f1a266469589390dc609420d2c56f0bad067612a81770936125480f848908e20084261823f034a067420c841d0c9a193c331866504a602fc123839b04820e1c525885304921c2c5894247817e062435186390296340c54b8a991ace3afc7888d3d15f637bc5eb8c13038610bc36a83851a02092412383908493092418d43858abe220446288d922ee2184503424985e6026c053833b10e6176211fc25304aa05dc24d8021047e1d6405f86a3233908fe128817709ce13ac12a849b004202fc80f848909860e1412481eb0132028c1c38f9d1a26106c4408639029608fc69588c51d7e1b544e98c130c762f846744385817e1a8c07a8133025a049c0a3800f1ace2f5c1c28d13083e1a44326857712721d9c6b545778d461b9c3d780710e520bc4014857721510e1605f8639070a0dfc49c4385883e0e147054d85920e25ea503cf3f174a2bcc8f3417782ee09520bfc127001d05de010817f07360e840bb8a0704a1291e07a8cdf0265281e8d8837f885e1b040a58787126e46641bf8a990d061bb4202803d1cd634f432c81c482ef05dc0bf83a104a2008412682550c7302fc0a58d671d7e2f5c60986690d3e1d345038cc10c3618e2503c8891e911d3643688de8cd31c9435a87ae8c7302fc0a58d6717ae46743d586a90d6a3c1a1bac41b10121a5c465417782fe05dc1bb837507360e842618a3904a200845038e431be63c04711878d0f2a106c404864d1cfa0b2438a874d1bce198c334803500ae012405f814b10e618e454b8a990af233546f78f3f1c4d281e51c899b133231ac1268a470f262824326890712f6198c5034a479c16106c40482c9001a014c5234be190e623620bbc17f09e205da34fc88310c223621bcc1c31c72101401e8e4e82ef1a7c2618a3904a236140bf83a10042093412a80bf02961afc54c8d671d7e37bc5eb8c130abe3a6c4cd899702ee236444083790f4e1c547374379910214a43ac85e102663b9c1c886150c7a2f820bbc02102fe0e8451c84c3049a095412886bf017e052c6b38bd71d7e304c74d8a991bde157c2b08a9719463614439886110da281c38a89cf1bce19dc6a0879302ee25ec1bc88c50d2645dc296859d1982073c8b74a07932e39bc4f08a0712e2344274dc0bf1e6a237446f919d0f5e220c444886d0ec61c946fd4e69905e230449a8df29bb3258c8bc89711a2237ca6c2c02102fe0e846ec8d6717ae28e412a86bf1b0a1eba6ecd1b1029528364b9899f13b11d5e75f8c1311b11a7e6728a3902fe0e8401084c3049a095405f814b1ace3afc5eb8c130d3e215c4278997072236dc099469f99ca1a7c8bc89d88d3f1a7c6ec88df10e6277430b8597206e3a6a11ec78d1e4505fe01084c304aa094c12680bf047a05fc51c896b0296359c75f8bd718261d5c0998245141a11bc6db899a941b11ac1c18dd91c851d5e261817f12d628e48e5802104a6093405f825502962a6457d84f7084228343ab4dd98ece1eac6c2c71513b9283605f814b1d7e304c54c8afb141a0e1c562c29d05b1) (ReplayFast.packedGroup 6 0x1294663888113fd0b5e13582d70386157c14e81890a5205340aa8058915702ac065849906a60d3c0d7846b10ae31cc4d683f10fce3d6a0d7c9d913ba0fc43f381ae8c6b00ac64e801f012a097413086c107662f5450a810f115a28f439483b50c6a331c5fb8c6f1032169c4778ca5109e044c4ec84b308e212640658ac0821f09840158c9d003e025412e842112b60ecc5e98ca317ae22b451e8729076a109c217810f094a12cc27b88b108e2126431a8627019644fc31f8fe4821f007c216842f084e00ac64e825d12b60ecc5ee8ae1115a28f445581b502c608dc11d8e9f021a043c31388b09157007c213842d193a025412e802b0e5227a4456895b07662f4c6518bdd15c222ac1df8b5316563a8c51e88cb037e0754216842707662f4c6518729031e062c74f8ba50a12031c3308f3d11de254423889d912fa27f2465c209040e032c24148ab884228f41da844903a612ac11b81b50412081c2388473089e02ac27b89ff06a60d3c4558db51b4922b600f8c9d012a09744f4802b0e520d6c465895b07662f4c5ee8bd519462b8450a8261084e10b44568dfd1baa074c2558477136708240da8236915b00ac6988427085a10bc45684771baa209c4d989c311e21f1441b81ee936711dc4c0897f13661f1427e8f6902ce0f7a4f4cd3518f5232e00f8c9d06b6025412e88cb12b71b0413048cb80561ca41d98bd317ba2f445ea8d3f15c228546718d31194627a44ad8961152600ac47a88f31cba257c49188cb1baa074c80b8477041608dc11c835d016a00dc08a49e99a6200ac6fe87c512fe270c47989e920c619124f4c5830e95256e25884ab1baa11f447a89c713d2256a465c8f111e627944908d35112a39247098a9d03ba2d3a456ce2f139246f44e648ab9102228446540958056301c650826114620ed44568627003e3b7c35e8c9d06b600ac3d38bdd17ae2f54536863f142a097479f86bd0ac213f427d8e4909fe2b84751915b1d02370c27b84210386063404a8c29115502565708a5f1baa042c05a809508a243226e1c4a51c46336a2acc1d103aa32d46be8cc109fa15642958cfb1d3a23dc59f4ca184ba0ed451882611dbe32744568627003e1af40158d590f4e2f5c31f8a6d17ba3a8c5e98d31194611c41ad8f3f0ac213fc27e8ca11d0210bc10581ef016a20dc5f34d598e4e1ca424d4ca19b4e11c435e8e810416032c05a85b5093233e48068987139122b600f83b514623b7c64e835b00563b5c663888119e622d445681130f9e098421786bd15ae2f745eb8bd51d462e5c50a81c51ab2396264ec3b50ed61da45118a3111950d6e1ad826098f700ac3948dc287671ca43d4435b803e0ed401586c106b628f451887270ed61ea45e88bd5142a0ecc69a891f18f6220490588b698f7189c69a891f12ae257c47a88f3085e109c0f7882718f6441c4fc89fd113a129409290e31bf221646364c7b831e14c45a5435b876a0d6c3b48a231197189c663435b803e0d6c0158727076a232c76f900117ae29b43608c7b0fe6157a63dc01f06b600ac39383b511963b7c8008bd714da1b04629842f1dae3a2c31348cb80561c9c360876b123e1ea45e88bd5142a0ecc4af8627085e3b521d9cd35123e1dac360889b1bc627e425884ab13023aec29b8ca086b7007c36083b506b6126446587690766226c48f8ad717a22f5469a8a1518f6378a1d9c3b5003e0d6c24c88cb0ed21b0476f83b313ba1c5464e43b3876a007c1ad849911963b7c29686c10fd6265c1d987cc9dbf18d489743b38ed244921adc01f0d821fac1da835b11961da41d9891d0fda247c3f98edf132e1f34892cc6f0fbe157c4f08def0e2a3f3e5ea87a69dbf1da44ee87150f4e2f5c5cb85ed0226336c45a8df287670ed400f835b11961da436083b311362b5c5e88bd51a6a28545008c7b93f212944be84f713b2108476f43b398f60ed400f835b11961da401586c10766097431a8729193b1e9c5eb8a6d1d1531ee1da801f06b6232c3b4842f18a71b047718ad691971b043138ed5198e10bc4408cf3116e169c259891f0fbe31ec4be89d886b7007c36083b5005611c424d901f0e520fdc1ad86271daa331c2178cf31446314a1adc0cb0e521b043b487a717a62f446518f3d227e082c10681d303aa05946ea8e9f0c8a062c29d89251695007e130802b180e346486b825d0ed22ffc3d38bdd15c23a8c5eb835b0c7e129400f8421088631ac0e18d37226611240c691251c39007e1ad84a51486435c68c87690056301c12e8c9d17fe1e9c5eb863f003e29b45ee8ae11196044c81382391d021582465c49919b612f425b83c71212333c6e08c731f2a1c143e5897b0ea2191c465401f8056301c68c90d704ba1da45ff87a717ae098431f801e993b09740158c0721ae1da468c82610d7e1e9c5eb8a6d0c7e3a2c64e80c7016a297c7e7914b89fa15827e7c7c51c4f20dc68e4dfd90ea218c3e24c9da1ae34643b4802b180e097413086bf0f4e2f5c536863f1d162f4c66a8ca317a23f3c6fe802b1a32435c79f8c9c9bfb328c35f84fb02ce3cf44de8660993b21d44318dd71c923a740ea8b4f136e3a52603c72904b90d6e1da8a4304ba435c68c87690d7e00ac39487a717ae18fc4128a6d172e2f745708ea317a22f4c8998c9d09ee10846358d3703860714224818d031e059c1ac8dd51c3a)))) (q (q (ReplayFast.packedGroup 6 0x43c1d182eb02e610442498e3f0286359c5eb8a991a7a17bc12c83c9084210f41f386c12042369c0e28fef13c2276438a89970f4e31bc3af8bf709f635e47dd441185d6043c1d18173003e00ac7bb85ef04b218bc3ac876b0ed2288c70584111b16331c48e87271f5218842178ee3200110461d188b5198e09647bb802b093613dc20e84470822103c6818e0b1b1a31bc31b85f8883b3474564841c8c5f0e8c12c802b0c5e126c71f81431ace2f5c56b8f1f0f5917be00f802b147a28c43b5862e85d7043c00f802b05d617bc51e862f8e4e37722f7c10f05d605cc00f82590bde1e7468c45ef821e05cc00f82eb1ffe0e8c3f18d770056096435f880b1a3a17bc25b84bd090e0f1c1f8862f1eda030c8ce462f815608640a189e11ace2f5c88b45ef8bde0e247fe82c9078210dc14a849709ed17be6da8315052a31ac24984f685d70e8c3ac876b0ed2288c5188cdb198e382c7d487e311d61882087c173003e00ac08780ab0162030c1d68d7f213a09ac65085ef0d7e0bac8808a991ace2bec6f78bd71a021e9c3af856105aa0a8467c42eb994217bc35f810f015605cc00f802b01860eb484e8d7f092e242c175876b0f4e2f7400f802b021e030c6bf8ca10bde1afc1d68173092e02ac84e890b05d61dac3d38bd11a6a2f5c5368ce709660d3c05880bd1d462b847c9823b204e07c40c581c5196a2a7c521842d0c5e2caa54fc02b104a07bc2b0883710ae13ec27e8b7b035d0bae51884c505d613da2f7cca1003e00ac08780c3075a35fc2f78a311e121da454f8abb0f4d2a7e3608d188bdf328400f802b021e030c0b9849701560eb484e8d7f193a2a7c68c88a109661dac81085ef17a206bc69a8fde993b0eb400f862122ae408455dcbdd1cee440254fc173003e00ac51e85ef1485043e00f802b153e043c55d86b109f62fde707814295772a7c0878ca100561c8400f8ff11a312a7e55d8765193a2a7c6808bf6953f007c54f8bdc993b19dc518801f00561c543938d59194227744f0814713322a643268d3d120e244c2628da7084210bc1d884f6821f043c64e9169003d043e6508c9d02e6007c015875f0ed23a743228ba51c46209408781ef028620dc54a8a991ace354c6f78a150abe158427e84ff198238e43f785350fe635f476f8f031baa10b44af4f03831a12b42138b2e9dbf129c17e83709c472aa45b7802b22022a5454c8d531a7a2bec6f78e131c46375476f842f1a32157c2b08fbb09fe06fc0c58d7d0a861fbc6754edf838a05d400c82da9c4710a40e283d905b5384e2118fda994305cc12c4c9d82e6362c12c4ac9927235047588e6e957705cc00f81471ace2f5c55d902104b12aee0b98259003e32840a38a951b123e4c6b38bd7152e3c4464e84b30ed6409c55d8f1f0f4d2aee0b9801f00561c5c74e8645159235fc55d8457011e078255dcabb112e22746eb8dc384e221e419c4d7f875a0bb2650c01f104e3e0c4124c9d80561c843b58ffb003d31ee3948ffa980f12c486c44f381fa13ca5fbc7a70d4e3462560c95b1be21eaa52ac29707e9256e35e856091c713fc2b04173803e00ac060872902e61dac714479b9ba60c2c1a5471383aa07440608e811d3a298c6be470581fa050a31fc3ef030d18d6188846e8c4f1e6c3894559835e0d2a0b9c70502e63c0c41241738c4e05cc68c42c18e021d420b9c01f11c6040c160802b0182052c54c8afb152a354c54b8cd519461c1435886a50ab21ca4560875f0c8a2aa45fb81730de616ec4ad84ff0c7e33e431a8a550452081a0b9c003000a05ca5fbc6271c4d2b0600f802b153b1ca40608e2892b70be417b85bf0b7621e419284ff2421238e00f802b0e520304160814b152e328c4558cd51e22156431384450e0a1a8c1d188b5214e21ec23f91db0b7e0cec74a8577812615da160c5590c4e1c14518802b0e52007c1d68d1f11c6346468e86a50d6218dc41b84450182052c54b8a951532328c6c48d5315f637bc4ad84f7094a336c262810307920b04150829f054627a45b987c51527150c27e855c93d32ad40cc8dd503a608ca160c36705aa0bcc160495b88e2406c6e9820d04163a541fb81d30c8a37541ec902c8c4f007c38286bd1462189c8978621020a00ac0608729028e359c5eb8fd68c4f1c1400f802b01821ca41d683a30c4e2a5c54c8d6719462bec5eb895a82e72aa452f81d10416081c23c817292b722ac35986a7207a3bf46ea8645115b1d7c3d548ab83a635fa382c01f005603040a5802b0e523ec231fc4fb01820b6c16c8edd05423a041034635879e372a313ccb707451566134801e8767081c1adc223037d0b5e6f58165036e08d411d81d5095a2cb2087c3b10ed61da43108ed6812b0d2c1a989d901363dba00fc02b076a007c04a825d115a28f4455810f04c2327436083b317ba3a8c5e98ca30e520b5c238820b03a2074c80642d780560ed400f809504ba22b451e88ab021e098464e86c107662f7475186351a6e2f5450a8bd714da2c045e989e90e520d6c16b895b12fa258447789e10e0a1d4432785590c4e331c44088b7096627fa2acca151f1a29b466a802b0c7e286c43c88671c92156437f901892b71b0446542d7947a0b5c465cf3913b10b5e51e897d12c223bc890870505ae11ac42b89ac85af28f41da834f0696034c06e800f05ae0bac1da84f702b2) (q (ReplayFast.packedGroup 6 0x2fc05680ab02f6356435886bd0d7e3a7457384f31af6383c6cb83a5121613145fa4d9782922a6475f8afb18260b5416c88df079a1f541414d7b8156030405f817b1ab21afc35e876b0eb200ac6948d7a9aff15743e988de9ae30e4c3b58cdb1ae1356605580c1017e05ec01580b9015a35646bf8e0d1b2d383e3fa80411c3d38363b587650ebe1d6405c80bf015a1c54392872b03f243ec74e8a2114be13cc667803f02922a546c48233094a382c721893913360f1a6cbc7650ed21ebc6b68bd701fa35140038b6d0a861fbc46e4d7f8ed61d943af802b1b2e1c946bf90011ada15845eb8bd509e6196c6a28a15184a37da6cbce9d09e6052454c8def142a365c2b04dcb81ea040c5f74d979d3a2e9458b8d7d184e144c29a8d8d8fae31fa6b8c76b0eb235c26acc0ab018202fc05c8d589ae309a45fa4d5982f61d943af8d710e4a35626bfcdef17aa1eba6bdccdb072a2fd26b8ce9d09e638326acd1310f5d27a626284db13d1350e54c8def0abd34a63b2875f22022a6475f8def182615742af86b1174a237c46e87d3220532761ca911282f71dac3b48759116616542cc8597193a33446318af5033e32842a485450a8e003c326817b0f99328630b86130af204c46474c9d8ed21d6445985970ed600ac64e90af17b2301264ec76b0ed200ac2a387cd10422f6467248b38c2e182c2a485450baa42b42eb85191166003a0cfc02b0b2a16642cb8c6319ca067c2a485450a8e003c326882d02f705ec149419f8b32318c2ca8cd10b2e185c3098c390af204d43268517033e1f3449f86a093d30e944d7416f898e336c449876919b613141e484c7094a237453990bf1b563054353829f05422b8412c89e921f505b6106820b03aa07440e98e9d02de05b470e8ecf095a0dba5fbc1670d760eca5d3c88f0eee17b21ccc8b50732331a5bdc65d0036372a560c861110a23620ebc86d03ad2aee460882f1cd22a7c3e5899b14960e2408c831a953f1ffc4174a358a5a28d2539cf170f59295e06f862d20ad288e35f842f038a350c3d6498d91ce006c00b820d040a1c6c475c1d32259239e74f88e70e4a1c6c8d248e7841608240b3851316be2c8c2678d5f16d602244c68b4e90eb157c1f948358ed61da4462459f8c22184c2cf8d7a90631514326480b801a15247bc451d8e4e21ec2e142938a3a0a4c019473d83160a840868a728c6f47442c9462f96c62b0a315c70d0c56105c4a446219efe184a2fcc729049917be0e1822d029112362468fd8892706340c78b251ae1111e5d38c20881f17942f5803b0a810f9e18483c685d7074c5d28c411329085674e84f30291043e0588cb4803f007c0878103020a0e8c45b82eb042a18842718cc6842b007c087810305d63ddc1e48173097a121c66d876b096e129410a83a301ee00ac1f387c90f96103c12c86bf106217bc7018d2909fe13cc24984468bdf1c5410c87a71eda2f740618e96888f1dac53c8bdd17a23a8c69a8a57037d103e1f38837003e043c08182eb19b61dac0158a3d1486111c39384fd15810f9e015801f021e040c1758cdb0ed6103c53c8bd714da2f7475182151eee0f240b982590d7e34742b0842f07cd124e5528fba881f05cc00f810f02060bac25e84871eee12dc66d8215147a31cc12c88ef1212408435f842f10690bae10a801f021e040c08288b7074603d40b9802b149637e41758a3d0936331c27b86210ffe103c2aa82c913c2276400680570e7a3ac423588571eba168c3c7861485d7007c08781030746041445b80f51bf203dc07e817300561c9c175886310ea21ec24b8db518de111c12c84f70d7e34742108fef17ba2f5c5e88bd51d4629b450a81c31b4e256c4b0821f045a33e42d489b1169d111e10a801f00561c9c08780f701fa28c4521876b0f562f5c5e88bd514da34d450a86bd1582157c48a84fb09fe32d46608c070fde3972175c01f021e040c08288b7074603d4525829d1bf2085401582eb1b6a111c5188a4318de1c9c3b587ab17aa28545ee8b0101ee03f435e8ac109fa13fc65a8ae9122a0a0c16a4447803e043c08183a3020a22dc07a8df905d636d40b9849700561c9c525821504b23c2427b87ff1a3a1afc210840f1062111c80087e307922f7471f8ea31cfe0f9e0e284ff1f7613cc55242eb803e043c08183a3020a22dc07a8df905e6085407b80fd02e600ac06182eb04b2331c0a58621152e2a6435f8f111a7a384c19c833b08ea47f2175c01f0056030c0b98a31148643ac12c4215803e043c0818105116e03d40b9802b042a1dac1f38a3d14f22f4c66a802b147a1c9c17588b70746209c0f788e7092631b427190e2892715ec42c85bf1bf221ec26e841d9d423dda1f3c173021e03d400f8103020a22dc10a876b01ee03f401582591162209431081ef0d82408441b8bd717a22f545368d35142a157c2b084fd09fe32d4660891f0fde28044af842d180d08561d18a3119b6292c1728d131f85043e0b9810f042a0f9c51e849b104a2d6c20e8cdb116a203c63b837e883b043c10a8173104a096400f82eb18f24082208c45513250f9e0158727003e05cc087821505d620944138c7920010bae1d1802b0156030c6cb4215803e00ac08783a305d605cc20884931c7e0f041e185ef028609646b38bd707ce13dc66d876b204229e44848e03042a0fd21f3c01f0056) (ReplayFast.packedGroup 6 0xe947ed8f930291406652685451ff742bc7efc821117d254e0c58a3f148a251c23e84b3112208cc56e8adb15be2c7469e8c5d06de06f40df82ab0d76254c357910713f53e4e54a8a991b1234f411981bd094a12cc2108f929fb70e942694fd797d205227e1c86910ba0f341548dd68327064c15284250962248c5988fad95be08ca70cc08504ca02b405c8cb50156030405f808508e238647c18f5d08ee113458281f7031a3eb408184ad04662b7458e8fb1053e0ba27d8c36706de21141824fad815602fc2388e191f1b0e541a74e198156030405f8085015a02e465a8f8d03fa07dc23885251eba09940c68fad020612b470c91009f5b0e541848353078e09ac1428423037a3ea686f8abc9f27251c27b4913874a242a292c743147e44844ee846b078e0fc4489891106a60e547b7800b014e175c2ec85250c513e3623883f71eba1d0c51f8bf51ddf44844ee8f831ede002c05385d70bb218a43f28eee9f0728fc3a189dd22420d3c1a883a5059a002c01885d91cf21c3442a80e697eb0e545fa834e9ebb11dc23e8b2a97eb36d418583c11eee0e541e28743147e25ac1a9912116b61f9c1668919006219242ec8e7901cf169430c40859eba040c060802b017e02140738bf501560e9424c890b069e0bcc7c184c5144e09a422084f69f072244259836d163e2b7c69f823903f242ca7bfc285093a0d4a7aec0c1015602fc07380851e730e4c24c8f4c810b2fd40608085005621a471fc72b1a9102165fa872b0f562f7473b9101018200ac5fa872b010a42fa650c85d22792d5e88d903888a7217446a408581ce02fc1c980c117ea1cac3d58bdd15c22f4c69880ab1102328466d8bef01ea242c6ef8a69010a32a41e387eb08a625045ab910d1752134c2388d7e9bbf0e4c15b8d131ba6134a042c0ab0726242c4408cdb17de03d439587ab17ae29b45ee8ea317a6328c5e88b6514d20c2c6da8ca9078e1f341fb828905e23b4c0388e1b103e1afc2b0855f22b602143f78687007e2632229ccdb1f360ae453483c707ee250420f8189046a08ec22984b497df0e4c5f744018472100411a4d7f907244da6bdcc3f1c3a0f447f489c710722652650c0c1005602e4056888311121f1452f80fd17ea1cac6ee416f850e0bc41be834c81cf2fd4060802b017202fc05680e702de1cac78187ab17ba2f5c73b8b011a8a2f648808f1f099e297c5718ca1110622243e24ca180562f6466d8395029203d4525829d079b0b6416a83cd05052f6643488de8d9b28b466d839509ee11c46e989391be625ec4be88ef138d08566a084450d9e25ec4828909098a3c04705899713361a6467283c7153e107a0cfce231a821e3c8518e0b1336131466d8c6b199e242438a897b22021a8c7d6416f818202fc073802b17ea02e405680ab1af638fc0b7819f11221b348568499072a12341a98f5704d6085456b842f2409085621a82148d9b38fc44488831ffe03f46bf42158c8e185c3668c630a8a15e465085190c7e37420cfc16f1af6030405f80e7005602ac5ec82150c2e42b436685450f1e182c2cc819f18c632820b7c0ad017203040158bf51af638fc05f80ab020a223c449879d144e12640b78395091a10d427b4d7b818202fc0158d7b1442377c71186771eba18ec79c4f5d9af602fc0738f4314423c046e084c49e7304145fa80c1017202b40558d8f1bba2a5438a81f921f636246e485d7046a297c2bd803f0bcd377e6bd80c101ce02ac10a8617215a15143c78bfb980a182a10ac0c100562fd405c80bf015a08545fd80fd029237746b58a9515323afc39281f90e361a946c48def182608d474e88df007e2edc41c8f7f10fd2fee0158215099e113452f8bfb18023ce45ee8bd71cee351488088df1072377c43f4f398f5a1eac35290fa9af70304073802b17ea02e405680ab1eba223c44188891e7203f46bd8d7f800e297c5b687c51afe1a943d68bd71a8a29b48db88de9aff43ec2a187ab17ae35145368d7e9eff1f4c2ae4f798c1e474c90b4f5d9eba041479c4f5d9e720304073802b17ea02e405582151af7185c8c58ce481cf2fd4060802b017202b44408d7b1c7e039c08281031eb7379467240e7818202b405c802b17ea22040738f031c7e3ce605f8bf5015605246ee8a9503f236247c98239072a126451c84a523c13c7e07e8ddc81cf2204060802b17ea039c781c72b217d039e05680b9018200ac5fa88811c7e039a771c84f19c93b7e0828103118938fe46e8a73217e305435390fb1cee366c52f40e7818202e45fa8d7b103a230445f8103017e126405580c1015a02e45fa8d7b1102039c6c74e238932379c89089dd120e4352706c83f0609039e0158a951d7e372460985ed0bd6391470682a101cd383641e911d0c863832073ca9915f62a546a9836b05aa0bcc0734e0d899e001c5fd8b6d10fe1efc2a04d7b910200ac10ac8dd14e642fc60a86b10d4a1c6c73b821497eb030401580b9017e02b405587690eca1dac5fa8881106a22fc08187cf1af6383469481491c1e2a5454c8d5315f60dbc16a82d907f2129c1e682831c3f2b9c70e4e0d8c2e145c2ea91750b2a16642fd90771fe2334463185789af71da43b588bf104200ac41a88810eca35ec35e88dd182a304c73b8d3f10b647ca6bdc7690ed6356640f88be97eb1dac3b2875f0ed21d64060802b0172))) (q (q (ReplayFast.packedGroup 6 0x2146db861901562ee443488d7110222443068c630ce92ee606080ad017200ac52f87c513ef222446e450f818202b405f80b9081a0214055850e80df1464037857893eb163c45749e5974a301a4a9c28315d61f12453c1ff0379205e4f989e513e2271411d874b95c23142306c619025641622cdc77103aa22bc56c82348a1f03f401a802b0a9636dc30c8bd911ba0524440888911222a5c54c87c51982416433a8d3d15f62bac5c28b67025632341e6858f0a1e318c38a803d115e41b42178da71749152e0158bd911ba222444187c519822bac52f8b6701fa05246cb8a99008237bc2ae855f0ca2144a206c0c10056064c04280b9017e02b40558a45081a166c36982650c32152c52688171112220c3068bd90f8a297c2eb80350b32165482e800e8c1b00ac40b8883112229343698619181630546068d451cee3a8c6f7814901fa13cc306874b0efa46ba40bca4d00561b4c30c88dd181630546048c0d1a8a39dc7518b011a6a37bc0a4910101fa13cc267800715c62bbc30687590efa1934327874b0f861f044bf83cd13fe12c4159474b889a2e045828cb50606163c3a586ad11c11d2e70991331c3a3a7c6038983166918363de86a319de157c294860c8a971b2433b859b0056291413287810f7a1c5449e8dd3102e052407a80fd09e6113465a8b810a9623746058c15194634c47518ca10b1e1d2c74e8cfb0d72082410f81be8a9700ac4408889110618443098cc10b2e152c453481780562a5c75f8d31182632845ec88dd1112224466083951eae32d41a991e1006a3ddc3fbc28f001d166e52286290db609942cd907f0e2a293433b893d1ba61e7c2a2881712a603d4602860b19ca207441b8de510a61754259834f06a21464278826b059a0a644bd83c9123a1fdc15082d521860dba3fbc02b089a001c52f8b8116da163c29f89f511ae21a476787c505aa2c043fb49f598163054651874b14ea33ec71a8ef092a736bc83b8612902f15144408bfa8f3f1b4c015459b8056166c3c086d3911e3d1c6c746c583163ee22cdca4d19ca18a482a85d70b361e7a206c085017202fc05680c101561b1420687850efe1e0c3268a4d12a61b4c6778105148a00ac0a48a9515323afc6c48afb182627d46f5881704c927d61ca8cdb09ee374c242893912f61f7c734882f0f9626aa4a9c02b08421e842228c6b0892363c54c8ebf15f6304c16d826b0f76205e4a98e448da718a4829440d948a1b4c314840d20fe137c5268b0d1dc63432369c8170056052454c8ebf15f6304c36984210f42111463582d905b6112413587bb05420a7c4a98cb51afa387446c827522051eee1ca830906911b4e52286d3072a336c3dd848509ed1b4e015881702923afc6098a9915f62a546c48a451bd609944a988d91c8a220444688870c32272c3e786d3149a2f0441749cb96d63b3c57183cc92a721a442e8ecf05b20f3421184291c3d1b1604280c1032602e405f80ad01561b14132802b0eb210842068817084610a44a98b2516462cac70e8bc915c632d40c58d9b152e2a6475f8d3115f6304c7e188d91102272c14e82a114d21eea4e5cafb14de1a0429782d5079a1de43ec86f50e3e272a206ca450c521b6c3de840d149a1cfc1e18d411da1254e2108759102e11240e987bb094e052454b8a9519463624119818b031e06d452f82090dda1cbc32247bb948a0e5466d84f71ba624e469d8e0b1a56293445d89ab1a221c343dd85d68d8b030405f80850eb2205c52280b9015a02ac362844903a631ac13289530316366c54a8a991b1234f411981c3094a129c351839509ee374c49c897b1c161f7c46049538eb2205c13281d307760ef4224802b099e001c5718aef081a052454c8afb05b20b6c14187bf0566129c4a9440d98d6291431486db20fe293449e840d1a820f1c4bd8d3b07e213841a9495382922a5454c8ebf1b122bec6f78c1304660b6416d818f050621a47e68e451c1e1572362c08504ca03040428759102e064c05c80ad12a6133c2268a5f16be2ee45e586c4902f291407a810502063b7c30c8cdb161a205a362c75913ee18a483f8715149a19dc4fa900d0d8a19043298779037a363c1118899152d27de0a48a991a7a2bec6f7900d05b219e435c86450ede383c8c3855c92a7030404280b9017e02b405580fd0316366c54a8a991b1234f457d8def037a070c0b381f102ca08cc4a982d9008242f42ae8b5f230d254e25286790eb2291431486c520fe2eec5268b25081a12b45df4193810a030405c80bf015611c40fb81fd1c3203f4132818b1f26254c1ca819319b6251c27b8421037a27d66488abc832711c44a9852508ee11f4015818b01fa27d4522842f032606f45918e1d157a2adc5718d4515fa36247e18233046a27dc46b49f588e2254c2928395031603f45de8233046a129425584b10eea27d43b884f7084206f455f8c3523c22fd675a89588a4b2fd42924bbf872a47825dec0fd1c2d14962928f8292a700ac0c580fd0542254c5de84b3112247c41194bbd8542062c07e9101152a2a6475f8d8914d634f457d8c13046a06f40df842f079608cc35186810eb200ac25284a7095a2cac1df8b231c3a2ef45df8b5315c6120c80d852f1f86186446c87bd11022c3280dc02b0d8a3f0c3208e450ef13e4e70c80c1017e02140fb8265031603f401a81fd08e2) (ReplayFast.packedGroup 6 0x6ac20f462b97be1fec20f8e6d035513a61d284f712263dda073cddf074a10ac66d80e7118213a453483890efe32a46da8e0b02ee3f543e640e781ce336c132842b074a1f1c14483531ba620841fb86c30fc219f432586eb0efe1cd437287bd0bb218642bd870d0c5604146958881123a200444c852f0abe364c2f4489994be191467d872f11e62e8c4ab842d185a3a7c44c48018ee614ac741467d97861932073cddf074a10ac324873f09d21f24144851f069a39e42ec830b01cd13a666d83a5118229a41c48ca91b6a05dc3e689ab2062374a123c0c1017e02ac042842b081a0ab46ef83a5148a110c132824719b605dc6e98485127234ec20f81ab103e01348894247855a02fc04280ab018210ac2068246844308840c58e850e3e3af226eca45127a2932123c3a50056419c3698de51eda136c12342ad8156030405f80850856103401580b9015a19f426e88010da632f405580bf01820214215840d005602b405c819309ba200444884b30cfa18a4081826520de415438a8a4d0cee15148578821121621a442e894111e6059c35d84e909f219845a38b19189e47141b6836f060a2c145da82ad08992506015885d10d22244259894314ea25041b7803d1d0a15943b88c571cb9250e61b8c5f1cba1dc45d28e5b15d227ec13f89b1130641f42138958928312cc5708a75047608cc1b6877103a63942485c085018202ac05f842b081a02b405c819309ba09940158801112212cc0818bbd11ad200633e8cbd074a242c2628629074a242c5f988010efe1ec48878e78900310ac4a18a19128220046e983c71922390a50cc6291a56286452685d71cf21c348874a199a76286464849438c5200ac5fd8355109e214c4288d2b069e175c6e9894314992fee7058e4317f629344a18dd3078e3246235834e97f718a43de85d71cf2443c363862a97e718a4837905520312fc638f81f90e5e3a141194bcb9d0a070a274c7f90baa165c3e644dd89ba030401580851e5e251a26ec0c1005602144a388910966040c05f80ab085610341d28c1514ea0db4179834f09d202ac06080bf010a10ac20680ad0172064c26e4bbd982a2b847518c0b1a6209e47968e8504662ef40f8842703792ef660a8ae1181634c4119823b03f21dd475b44dd8cfa251c2598c1515c2040c015889114ea0dbc14e826506da0bcc6068a15181237246058a450c520e942158af5102a0d3c6e984dd177a1ddc4678e711a952ef61fb88371a62368c2cb8715149a175433b84f913ce06240c5841f0aca247483849e7846608ec0ea81d31d763ad44f3467d805619f44a38b339122422a33ec02b020610ac33e89f504ca052454c8ebf1bde304c59988dd074a00ac44088910f0a27a47058bf323952cce01586c31cc6237446f855f09f2220444888690a5217548818fe30b3232d401a813493eb00ac4a8cdf511d32a6c60a467d8c3219f46c74841850e0bc233ec02b0c323afc2efcc131be9149649c8d2b1c16143e4278d1088571d0c51f84991dde1492206c0c10056064c04280b9017e02b4206842b0a1e09942ef88410cf9229e0c5816503791cf63e28cc114be2dc429e873c908323748808bd9111a2a6457d89ca8cfb00ac132842f072a336c4208a991a7a2bec50a82d9053a19f446e8bd91102222c3e28b651496297c1858035026d19f621782d9053a336c1ca89470f0a19f2420ccdb072a251c6c786190f0a23147058bf11082106c40482c890830e5466d88c5149603d40a447c18a32174a2efc42f128e30546068e771d462c0450a8d8f05b21e1414e85df072a336c33ec8c51a162d947058a691b6a24744d589590dd623c447a88e88bbf10bc60a8ea31b4e39dc6c78b0105b2383c16d8c0b1a62304c5d181030e7a0a8c76785df20c223c438f89cc8a1f0214206850f085e0992287c0c10056217469980c1005621740c9850f0e3e26144e4450f83261034060802b10ba09e43e1842b0a1e0ee447a89c51082235c6068a15122a256433e8ba5184e24ca287c0c1005621743e080850856103405c80bf0a1e229c46b8c151d462c044748264914f251c0158881110a221c3c2826519b61abc7058da7123a2afc61a895e8a1f064c20680c10056217413c87c1010a02e405f80ad174a3a745748d7d05060b6c57f8afb157e303446b82651afe062c453442b818200ac2068193017202fc056850f181630546048d3115c22c0469a842b0f8221744bf888304f23cb44e288f513ca25444fa49e593f227ec3ba89e493eb0b6416d828315c642f42678d5f095603f401e8fbe91d310bc5de82db15ce0a0a215c50f181a285460a8ea31cee302c60480c1081a064c04280b9017e02b4055842a8acb113452f8b8113ea1912215cd8f0292440407a80fd09e6113465a8b0517020c0c2c788af177a1594474842508563a7c5958c0713062cca2b2c6191796318c2cc860d0aca22f25dec42f17462ef25e5c61917922eec84d86d0979318642a28a4d19d219d25ddc6290056421433a450f818200ac287854b90ba220c46b450f818200ac2068db7017202b4287844d14be32d46be8b810b1e152c2178ba317761f14444891f11ae2f2483289591d3a26c447a8771115e301c62b89fe979330b461b88af1d462ef66d38e9c977703045ec802a97732bec50a82d9208a25622a5c0c1015a02fc05c802b0a96)) (q (ReplayFast.packedGroup 6 0x175a206cc310b210c0e3148674855f1ddc56642ad96ce3302123cd45196a088646e88df10d2440a0d3c08501ce09920c9c71f0e5e2e92073c08501ce251c12380c1017e02ac215840d017202b4110867712421dd4357818f149a064c65a80fd055e2b6c11d8235096207c40d38ab7055a2d2a157c677149a2d34156c5390a6641ba0c9c221048e1abc04280e7128e1dd449080c1015602fc215819315b62b7c50a8c5d12be10b434e8c070c61064e110818f048e1abc04280e7128e1dd406080ab017e10ac0c981f903fe08dc2558c070d3a23d452e41938442063c12386af010a039c4a387750c86030401580ab017e10ac0c9830303e2074c34e81c115722afc6988c3519423a62110c08501ce251c060802b015602fc2158247055a10340c980b9015a13a411086410e5e23cc0b386bb055e2ba433e818d102e32844e389cd130621a434e8b2b04fe2a246168e98902f1aec0b38c5115aa3a8c0d382088cfb1aec0b3872f037e2ae4651820903a61a745d142af8d76059c479872f074a32d401a80fd031606fc55c8abf1a6230d42698dd307ee48344f3422189d202140738947017202b4157877103aa088465a80fd0acb062c11a42218156030405f80850856039c4a382af130207543b8867d09d2091c0c980b9015a0c0c0c5818d089a2e042b282390956301c11088f515a6313c4e34565930207543b8802b020a15941158c5713fe220c444858f19822d3c62291dc860702140738947048e064c11b84ab180e1a740b28a64855f19f4274808501ce251c12382ad0156030405f842b081a064c01580b9015a3a145d28e9d09e6205c1578c5115aa3a8c10481bd03a61a72157ce9d1afa2e945848ae91d0a32841818a190d3a06f455f82af0962301c75b8eb510d209fc543481783e2059460382328d3b109c2168b2a855f3a8c55f8ca10d3a3adc4e689c91246109c59888f1055e3a4234ec869198222244a1467d89d202140738947018200ac05580bf0856091c2068193017202b438f81f903fe3a145d28e9d15d213cc5f88235096227bc2558c071d6a10b40de8ab91a622a244e2886904fd13a604280e7128e030405580bf0856091c0c980b9015a2b642748e170acb34c4015810501fa13cc2b28e9d0e3e3282274cadb1a7a2b64651872f02ce1aec10481bf031a069e0df915b03163a7a073c0c1005602ac05f80850856091c20682ad1bbe0e940c980b9015a099407381a7106e1f2c6da8f6d069a374c27384db07ee0e1c1c480f51102379442887770cfa191c33b88170fd218a42eb871509d2231c56e8adf172e31745d38acd22362d5c63a8b050c82062c29d830314322262274c0ab0182021405f842b081a0ab40d38db5074a377c7b684db0712214440b84f9048e099405680b90326039c3e58dd309ce0e1c33e86771bca1ddc44080f507ee0d341358837005613a4434869d0c82075411c82350956062c1108cb5159e301c47a842d02ca2a0a34ec77700561a7439788f302ce1aec3308b93174e2d5c56648178baa1edc2ec469d9d0a396c11a81d320f919f648b841f0b3744340d544e98156030405680bf017202140c9842b081a0ab412380e7034e36d41d28ddf1eda136c1c48de50eee22041c380f51ba60fdc27387cb04ca13a413c8f2d1d0a08d40fc89cd1d6e23d433b8e9f122e00d433e44e98b3600aa0d3c0ab018202fc042842b081a0ab41d281a71952139c7ec41a7855a02fc04280c1015610ac20681a71ba613a2315cae1027108760c5823a834f02fc06080ab010a10ac20682ad1bbe09941d280ad0172064c12383f7097a2d6c10e87cd0c5619dc4a2841f03121a6434e8693102e069c1798f5e902f02ac06080ad017e02e4042819308561034156824701ce099401588170e2a1c7c39787bd1d3a186431484f31afa1ddc44786c30a5e3a0a40bc247018200ac05580bf010a10ac4788869015a02e40c9840d055a039c13283a51d6e312c50a88c71102223c8578dcb0d86205c4ab48c790d23ae22cdcc4d1a8a236a0d3cddf04ca12f45ad87cd0c56251420f81a703120fdc2cd8af491331f146608dd5174a10b40b281d514c9166e6ef83a51ebe00ac6ef82650c5619dc073842b06160d040078bdf004a1fe42cd421d87ee02fc06080ab010a10ac20682ad1bbe09941d280ad0172064c12380e70f9e1f1c14482f1069a1f8457a82f30616242c48e89170cee1a4434b889901fa062c10e48998d86133c44c8b5f0c82075438f85131cc62ddc5be8ca3202e3af210ec2ad097a0fdc05580c1015a02fc05c8085032610ac206824701ce099401588c7043a2fba485c0bf055a03040558085085610341d28289069a0c2c1798ddf15ea1f8417887c70f9e12f41fb8265015a02e40c9824701ce00ac20f8e6d031206ac33b86990d26231c2cdcbef01ea087610e86190bea175438a857b0b36220c4a048c7855a02fc0428265048e1b0c060802b015602b405c8193085610340738881118e18643de85d50e2a15ec4a0859b01fa297c46e87c51816247c45788988b3728642cd890b123e375c72d8ba3085a387250cc4ab03a63eb480b494190ba25fc8d48ca092171b0c01588991216398c2af8535127a255c6168c371a623a8c65089c722b61f144c18dd4927b23cc8d18414921729b45be8c33202e3aea315cdd3074a18ac1a08f5e8cfb) (ReplayFast.packedGroup 6 0x8ec0c7818b031a08e40b48a991bde34f469a8d53152e33546d0807f06de115c151808704e61bc437e8a030e1e076c2df8b091c191c3e05e81f1196a393c613842912621b0c0e242738472021c22b823b031e062c4f38cf916120c1441f85bd034e02f45e3408788ae1bec0434169915209ec599802b0206052454a8dc91aa6362454c84b30eee228476589eb159a17b411c8da100fe38d42be857f0a56115c67c8305160a2abc59e83bf089a06640b48273017a23b235bc8a1018605147298d83152e2a5454c8e770b0215f42bf852f0a5614b47888cd51aa6372467c8ed91c6a47f435b817110f23fb450d8bad0e2a23bc4df89e082e33c3472c87c511da05c46ea46b788e2126c43d8ea880ff040c03f80b10e1e0db213dcb33115212cc08187131286052454a8a991b12354c6f7828104f6074c6f582330eea0994015818b13ce1adc2b086c310491ade27e8cf919d616b644b8b2885571cb40b3820684f7040c2598713166600ac4548149152a36241408a991bde354c54b8cd51946250c0d389c704f61adc5208775055608cc0c689e716550aae3ba87590c4a34f401584b303a2088c52c8b2b14ba16b427e8e81055629bc1b78535112e33022d6c02b0b5a170a52ec02b0e2a1cc40fa8a3b225606fa520c239047607440c6818f14b22caa35bc713128609922d6c02b0b7620f4312802b0af6164c2d68b810d6e0aac1b78a6f1102473a35bcb3d1bde11342b091f70d6e08344768a41065e389252ccb85174a1cb427d85c30b7620f42c945e389fa21e42de427b820612cc3898b331152052454a8d890502354c3bb88a11d9608e41b7827b080a178a4e3c10309661c4c59988a902922a546c482810772271c3bb88a11d96178c13d8238938f2ccc3898943138d178e454810302922a546e48d531b1212cc3bb88a11d9617b41b7803f0a5a0ac429585e29433189476a471396661c4c41249ef8d7215820edc1db13cf2e9435c900a83b7076c37886fb196a13fc2dd47138e261dac12f471382062ccc45487131ffe271e3128a3307623b5231bc1db14ed078622b86fb109618dc0f04713966600ac454810302922a546e48d531b1212cc3bb88a11d962b342f682391b420dbc2c0857d0a5e14b422b840514b109ee01581a702862a546e485ed0a5614bc0e88cf9153237bc54b818d19f6158435c8b910e263a145d2827b1655271665a8b08928b1cc443d89c88ab30eb424c8cc710a6213c2ac494188f20cfa454c9411666250c4a28777138a18cc63788a914660eb466349c5928a1dd408184b31282069c0a38a951b120a0454c8afb1a7a354c54b8f111946250c599802b104e34646378837138a22744e38cc1174a1cb45fb8264938f21e4138833906ae1e1c13249c59c6a0db41b78e3305ee0a848fe89c510f20cfc23c8265019e10bc20549c585461f1477e8dd4928b040c4a081a7028e25144a08103152a3624259823903a237ac11d8a9915f6250c59988271a320994217818d10ed25165998941128628cc08181a7028e2a546c484b3047207446f5823b1a6a37246a9802b075a3c244508acd0bda34641b6836f118e15fc01f87f5060a15045b88b089287069c599802b02061dac63d494184be245e599801e921721bc2df48c792421dd450043df8e5e0f7a44cc86d11ad1f9646b8d4518651c460d3825e8e1f2c7c75f81468e1b26f44b046718a9236a45e4466f8e8628fc89045f382ce059459645719c72157c5d48b6d0a8511b636d87bd1f32145467284698b2e17420f6c1ed11b50fbe24d89dc850307543b8823884370fec20281bc810f212c18291230b2501fe043808f00fe051a0f6ca011a6a30220c2c35105320ba2052ca3706321342051c1a7094202ac3a78281014606144ee87110e9e12840c289df13ba029410d84690be506163a784a108d611b41a7835104361c34052c7e70ce5028e05181a70e9e02ac0c283ef03da02942b843ef8146069c3a780ab0e1e15c20c2c0a30502069c3a784a10156086c33785150a32145c33989e109ea09641a983ef030919be05581a70e9e128414085d90ce2029c1a783510cde1c3627a89e08ce3069c250874f050202ac10d85d90ce2028c73c86170b4a1c3446389de8ce31f248cb40a38502069c3a784a10156226405185d90ce219bc4f089df10aa1c344d68a268ce302ac0d3874f0146176444c84a106a20d4c0538859063a0e52337c3f10fce24643398649043602940f640a391320a040d3874f094202ac33887e50cde19cc3f4821b06a20d4c05184f513b919c60d3874f094202ac4f085f3034e1d3c25089df13c2226405580a3043619c43f4871189ea0d4a051c0a30e21226605581a70e9e128444c821b078a0a044638fc113be11ac2f948c78fbe19ca44cc1a70e9e1284055846d08d227742f9c4f5069d17c634c841e85030a040d3874f094202ac2158a39199e27744be890b0206226412c8ac9098a1afc0a48a991bde158427c8e790bb218ec2f885f31c1522663b588c711222262485c3951eee478244cc9ff181e316a140c1a70e9e12840558899192a04144478777147227744be8281118f12942598bbe850327fc1408c5e8ae3175c2b885d891331d3c2508a21102f3d0c4ee467d9cf21dfc88746319a1a449c69544e98c3213a229cc7c90f9620ba157c88f055d13a63a18a3717b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d41e340618f92099412c801f03321dac4df8bd71a8a2f7473b8bd31a62328c395807f07360bbc220820b041a073c0b0867914063ddc5048db5047e21bc2698ddf00c23d3c1c3423f80fe36d44e4897d0c6a0f1c689823e941326fc5e98f1120f221c46ed833b01ea22f47924a0391be245e4388ea08cf3099412c89bf17ba39dc27784db0cf22fb46e94679873611046898fc91b6a08fe8c1838683330bbc132801f04b211045168199073605dc238823f20ce22ec33c8bed1ae119e64df8bd31e2234c439587c911761b3483c887101ea0cec1799114847f336c11f4199945a0bbc1328259088232dc6b38ebf17ae304c0cc83a50cf21d644df8499122e3e3c27b49bf8e561eaa33cc01f137e1c4c39587af0f5619e48338cbd11be237441b86b110d222346fd419984ca007c65b8ebf18262a5c6988f11194609640cc89bf138f21c423f8db1111a236a4dfca2d05de110436c8909120e131432685251a820f1c833899f1a551b66516897b1272419c80f8f0e8333099408182ef04b21d640cc9079122d0bbe36786d88333099412c801f02061d6483c8cb71d7e304c54a8dc91b122a5c6518a2d1212241c262864d0cee1e3c4499067197a17b456688d91582265c297852d10da21cc7808cc110a62e1455982ef07ee066411a8fb9129b07442c842ef8882407c1e384f713ba11bc1778715039e37440b08206922f28b4220897b115b24e450488a9a03e2762381c9990d4632ac49a896513b61c543818de70f4e18f43b4904091430c64721489d974a237c4368897a2062372353c6a70eca1eb2389c71911591c3e3ff82ca8d6f0dec17845e791aa22041c445e39d422bd21bdc37b069516f600f8a328b5b379483345a78ed6359c75f8bd7182642cc3d688dd0e361c9435388891bf514ee3928e5a880b3bb48ce430184d60bc213bc10519bd09ce30f87810a8a42144a68c8484b715e43f0852682d328cc0b441e1911e236a0b8cd950c9905160b8814482d71cc412f4145818601fc00f8169020a051473b8a971e2233540ca8a951b9207846eb816b15322bec6c4825b04da3874258827305b2101476542738846099212dc0c3020a051473b8a971e2233540ca87c514c22a6457d91e483c31ddc44a857f1599065627e827110f22eb42e1833f11de1c544df920682e3007c3bb8105018601fc44d821702d105ae00f8777020a030c03f8145152a2a646e48def02d6226c29d85ec82d705ac0b4c6331cae05a20b5cdc9000a1ddc29785ed0bce22546eb8bb5160a157418384fb0b520ce4724826d032a38741528a6a82d30e8c663407f820612cc599802b115209ec0a48917152e2a5454c8ca31e2233546c48d5315f637bc5198169018601fc0b8816b1c6a0a7c44b889d05b20b54211827104e607646604171805612cc17a8e33112e22746e18cc103b2097a0b5cb33115209ec48b807f0056040c2598a3302d2030c0a48a991bde2bec54a8d89152e33547888ca302d60bdc6d08897113a370c6eb81e1205238720b5cb33115209ec48b807f0c4a00ac08184b3146605a40618149153237bc69e8a951aa6362454b8cd5194605ac3ac87750ee205c42f182770b761c5413287bd0d46097c89981d9165505c60b587710eea1d6459988a904f6245c03f86250056040c2598a3302d2030c0a48a991bde2bec54a8d53152e15ec0b8827704b50b3e618859284b7096c43b427789fe13ec7868ba50b59096e2ae85610a52182c440826506de3c340dd82cf14c505c601587cf09fa169c8e7855c82d72ccc454827b122e01fc0158103096628cc0b480c302922a646f78afb152a362454b8cd51e22328c11c8171112e227443b81e109fa09c443c85e30aba0b5419c804102d507860158cc11bae076470e842904b505c62598103115209ec599802b02922a546c4823b047201fc48b8a3302d2030c54c8def1aa62a5c66a8ca31b420dbc17c82a1054647f40b585e31e1a330438981d904e505ae66a8ca30df607842c981d917022cac660844d09fa05ac531407f966600ac08184b3115209ec48b8a3302d2030c0a48a951b92354c6c48a9719aa3c4454c8777114227ac56685ed1db21adc11c807f1c6a47f42bf852b0a5a3a040b888791fda07ec2e14273922e096a0b4c91702d209920ecc28103b209cc52c8ba503a21cb48058653040d09ce3ba82390476074433f868714b50766140800514b21dd4812416991522ccc015810302922a646f781d90eea1dc44f3816883b7059c0df416984e607643b887750eb22ccc454827b122e05a4312802b0206052454c8def15f62a546a98d89152e335425981db1b420dbc15082a319f209dc41f884b0b7216f438a80bd0f7a383c351855a84ef2c2466083050e1e09dc22b856105b606e4119427383b21dc43ba88a904f62ccc015810302922a646f78afb152a354c25989e703b636841b78ceb06020a8c66082751c6a2caa0edcb331152245c0b486250056040c0a48a991bde225c44e8cc109fa398c1d6915683b305a4454827b166600ac0818149153237bc57d8a951b122a5c66a84b3047208ec0c6818b031e09cc44b889d0e261c3c05881d903b62cac6608275885209d416d4713831e062c6f780bd09fe076c66082771a1e23b2387ccb514be33045b98a928de3150c2ae42738966040c454827b166600ac0a48a951b12) (q (ReplayFast.packedGroup 6 0x2cd2450c02b1a8a29b446c85612282440a40ac4291f5244ca1abc29f05420d8c1ab8361219a04e456f8b128fd33a8c58a8b011c260b5415080cf21991f0646f8d2f0f591e6e65589db0ef71a346f34755933612ec6f947038e1e00ac510870312f631ac29c899b091212ec4618df30ff21f32387ca211272350480f90368e072884221897b1a82419c6f386d88dbf220446e8c131a7e37344f046d9932e275a35bc64b0c921b8233cc9991cf918ee6de87ac8c6b266467746278f0a1ef22f3c7ff05e1169e2bd859501821cc448545a18e1e0bc2269c14b017635f2251cbdd17ae39dc6a2869f13ee1d346608463029602ec8cd44639cee366a03ad0af0c22152406c80748883007c0b444198dde1bec10343e19f72450c11a431b87363ff41c4800f1a26025c6e9834e85730a141448f77094501b666d806d1be501d630b812b0bfa1f04007406d99b62d94525809f10ae0c6a029c26504b2007c02980750e5605e45f6806c84f7338419f41c990e22fa20bcccb71ace3afc5eb8c130e261a9c3d786b301332e94110406d80da136c0e483a50882026470d86b6813301b425e81c9074a1e6a036c1c908820e94036827b1a26374c15b82b9061636d404c800f0f9a05e43ef8e4a857311041d2827b1a26374c1a5427b85e2386c18583871c9a0d32036c3a505722f7c03687f91d59072612c826500ea1cac02982851eee072440a900117ba39dc3fc9183056907261428f7705120e9412c826500ea1cac3e68db505be0e1c1c480f5118231e4859409986160c2470d9163078d01d604c8499074a0964132844100ea1c5439481c904f6289c27b89dd098a0a14489834b01b63dba0e4c09904ca096403a872909320e9400f844107c2377c7ab84d31c3643c47a682f11ed60a147be8f77026233740e4407581321264132801f00a6110403a83e10ed642cc2028bd317ba2f5c66a8e771db6051c07a80f701fa351420c8463050a0a24251c8bd0569118e1d282f11a26377c15b8cc511be237443588890f3644e220cc3a51eee0a1435b43e1944e05da03ac09909320e9413280530882040c13d8cb7144e2a546b384f71aa62f5c25284c520020a1403a82f1053a168204cc265003e014c12c8099073632dc6b38ebf17ae304c35383010f561ebc3af86b311390c06392871b11390a363e289231ba9072e1838b0b0f890266132801f00a6096404c81cb152e359c75f8f1117ae304c35388df11ba21844368881051a22346eb83010ebe2274392877a86031eb43d586b30e363a72173c7151bce40042a290ae851b289c2208cdb21fe05dc5b28a4b08e20bcc04f83351c360c020e5c441196e3b6c0a38cdb21fe2392030cebf18261a7c03088de83933b6c0a388bd1fa502660a58beb10c2018643685a680a7099400f825900c21bac04c805320ce32f441b814b17d63d246b3886d11122f5c6eb90b319661c948aa4053813201843258265003e110451682e71332014c0bb8cb71ace3afc5eb8c13039224244ed87150e021b6435181cb0dbe1e9c14687030ed222fa0e4ca2d098a07240e3c999038e390a0e4c9990c96220473e8be11bcd071e38089dc80a70184173899900a628b4132801f0132192422084eb09b6125480f81c912723afc40f841f1be634ac8698c13038e23043808709197a0bc414d8e450fd218ec01488730ba50b9e132801f01322fb412c42e1996e2a5c75f8ca31e2234c460989c6833313ac1f0405384ca007c04c82590882014c1cd8bed21fd014e02983c1145a02640308265003e096465b8a971d7e328c7888d31182606644e38909115106664be89990e5621c40c3c47f1391014e5168265003e02640308259088213140e48a951ace3afc6a98bd7182606640bb84f702060b840298999063221c46f6405380a61d6438089bf13b9014e14e86491a56390c49a893911020b2c1e3836b0012014c179818708de073438386a3193239f20e4ccb71db623143c488a0833313145168265003e026403082590882066480f83c7137e376c23187591ab2390a0ccc649078a344c49c8419094632dc4cc90d31d7e37cc6958c130e02275c4b88cbd05ce391431d81cd10e633a4013818681330184324826504b211041d28099145a06640818cb7152a359c6a98bd70392179c26284f71ba6126449c872b1e3a3b422f3c29d145a0e942208491050a13dc25285a1a11e0d9a11fc009001a03ba0e4c3a50c9211040e48491050a0bc470d8eb320cd072651684c509ee374c0e48498833328b42208cdb033205dc6e984911a26072649c841f03923b4204cd06700fe0664132876b003e19e403f8061047e3ddc6da826504b206641d28649088213dc7b6834b0052061c04c8e1b001e0adc61d89751e9d02666da80db0b42025c04c87551bf2213c3138de4847f01fc2488ea083330e942208a390bcd0186220819900fe0e6c0308a39047e179e24c84f71eee10767509066847f099400f819904b2419c65e883702962fac7a48d6710da22245eb8dd7216632cc392871b22a901868338259033201fc030847108fe10740cc807f04b2018423f84711d420964132801f033201fc030847108fe08fc3b589bf17ae35141cd85e71bda0ad22f3cdb517ae35142f382b706960a1c00780971ed908fe1cd844109ee36d4437891709a63d5c6ef8ffd03ce0e1c4b4884f221a) (ReplayFast.packedGroup 6 0x359c6a28a6d0abe158427c82310a5a2b04722886d0f8a3cac129423182220a3a021c02b09821a8c5688bd700861e9c3ac8e0b0ff20d5441787cf0fc2044479e820b0dee094c0a58a991bde157c8d38560822302ac05f823080872af426083f70d4600ac08887cd153e1fac3fc841f10fa382c0c486e10f2a06fc332889303fe010c43690dc82231f3c3f080438e361c941568b67174a144c2b08b7f1cee010c65a80b3051d010e73b82a10a66064442d811100850ab638d87250056440c15688d9181630347888def17ca157c9008560855b00ac881871b0e4a218466082a3055a144c2b08def181a2372156c02b10c22d7c84b855f16fe39dc58082d506620a3e0a58252822300d408890e50463187473c404f8d462884833802b19ca01544eb897d07ee013c392871b03d60a3c3e782ad04622cac17a81d30643129c59a42ad805629b4450855f0ac22184289909716bd0a3e01586a307ee07ac39280550d6e1f3454f87eb0ff2107c70581890d2606ac3ac87970dc200d43328e9f019e0a3c6b38b1114da44042b0861d1cf202ac0eb833b0a262184156428f95ba08c411b84a7165508c656e8abd0e361c945d2818f0eca06fc0fa8235021a042465a41eb80aa09bc0628163010a2b4455e8205037e074c0c791ac810b2c4457e81d7067e0cd416a886105ea3fd2027c6a320ce339402a83f7009e09bc0628163227e2b3c5688ca311da2c445e985050a060cd43d38d0105ea1d7c47e405584da2052027ca2120ce33940158055009e25f44eb405587ee1a8c3e68a9f0ff2107c70581890d2606ac3ac80350f4e3a7c118404f99ca1adc83383f70d4628843e787e1009e382c3ac868d0f2e1e9c3708bd317ba2f5c3278ca31cee29b488085610c3a144c73c8b5f015622ac591404f8f8e1f3c01583f70d4622041aa80850dc2193c027841f031206ac01a8e6d221a015474f80cf051e07ac1908ad117ae082c10487a701661d7c67d4321805629b445088610ae10a3e680876504632f7457082370b3a08d2027c7c70f9e00ac1fb829d058e013c02b80351cda3a7c06781eb1a022f4c5ee8bd719462c0445091c1041507ae01a83b3094e08c447e836b0ebe3cc458f408587ee1a8c33b868f0d26107c14e82c7009e00d473680cf0766129c1188b2b0b8a0dac65a82d9163202cc6518fe4807f379c4e9868d1a55009e0cf86a30e1e00ac510813d010a31ac3e787c7103e269c4f089d919ca1f843f18cef05de1c54331874f1bce25f433b868f0d261a340f584a5098e336c2628a0f07920fd43cd83210302009c191800b002203d41b988e5007e22341518f0d051e2c6c0c5853514dd07ae4f08de70cee27644be874f0e2a269c01584f71c1607ac1e383c907ea05840c08027001600441bb83a10e0709a40104377910225f401583551ede0d441db82530c3a17542bd87030f361dec1bb8f0d16562c6417a847303a62ce23cdc29f0846358c709477b821a042465a8e9f019e2cac2398b3715a60822381c4ad094e2cac1bb810d0b3b0d7c118437792ea32d4150818b12d206fc55e8d45163a2364192836a83d7220401583f7083e0a741bb82c7009e0d5400680351cda07ac2ce8269075618740ab85d50af60ecc25382310b8a0b548fe861581662a022e2caf915ee2bfc57d8ca31aa62afc606836b22662364194913f019d08c62538109046247f43d391eb05a90ece01a828f02120ecc46c8c151d462c0453a913305aa0da413780ce876700d41d98acf16362f541b487a706520cac3af8fca876700d469e8afb22663d0416a826f065e47f419283311d3e3f945698b36851f0dbc8628b191636354c6518afb18120b5446c826f065e0cc47f2419f8e063392042c7cd010a204a09ec99b0976276c3bd8d2a810b1a8c3e687eb0e1e00ac5108ce512f21fe43fe879b12fa266467782ef1216191c33b868d10fa382c25284c119b613141e4813d13c23f0438a8321064603d414780850292067c54b8a991d7e34a43af8ca31a7a2bec6f78c13076615840b0865d07ea191474e85c504d629845b7870a8b8b368446c883f0fa6375a147c3ab02364304071828f1f150c863b4889302261e9c6738e8317ba2f5c2978ae114da08e46f5856103aa44b209ec02b06420c8c3b48fc10226224c1e4813d002204e45708add182a2c74722886d1e190c8e30986150b8a2782190c3c90f9a1fac48b8fc1007e04f60c08a54807f059c07a802b0012002c008813d026a1874305857b007e09c44b882a1031606fc55c8abd1e222bf458e82d906ce108c1908323064a3aa24b8c72502ce25d44b88a5f196a1f1488182f918fa23624bac2f70166074453f8ad1040d25c6430832f064a0cc43e28f3d14be2b2c0e88a76807f059c01f886110da2ea46608b6d12d2150c65a855f05ee02cc0e88a7b16ed25a6150818b12d20b5201fc1670fd22dfc60a855f0ac22364280888722061f145b88a610a861c2c01f896995fe2afc0df4917879225a47e088e581ea0604004800b002204f409a88e50c3a29b4305855f0af625c414f891692e32c7457e82d506ce09c419288a092d303d41e483f504d60a5c004800b002204f409a861d0c1615ec4f0874f11ca2bf453682db05aa157c21189178542383c0678e9f016629fa485ca21206d239655e8add1c2604e4813875f174a2cac17a847303a6))) (q (ReplayFast.packedGroup 6 0x6dc3d4497992f207540e881d313a61ad459f8fce93a747f45d28e9d165635f42148479150e031453349798966274c11b8239021224643d481b912f20b624b8c4b30e2a020405481cf042207a422483ab075e24643d4897113a608dc0c681b910ee25e657c8afb194630344bc49d395b22b7465189c79a8a25e644c88d692e306ec0db8163046e478c57e8adc92332f4c5ee8bd717a2328c5708d451a6a08dc46b89ff031a062c44c881b82c6206a44cc2090666081a2b4c61d0ada15242b1856921ca171a194c6eb0c921fe43e6884f0b2e20dc45f88bd1102098430e802b0bae174405590e501c6038427c85750ac600d484d8daf0eb21e2c25989170b1a32f43609051075e13bc4ef88ef12323a3c1e4829d0a7628044b48b0f181a2c6c5ea88d711320da4194825692d31b0450a89690e4a059c59f49699cb63da444c886d18163c447da453b98b2316c62e8a151a8a34fc4ab88990a761ea22c6c02b110218743fc87cd0b2e175c05580e301c2439401a88bd117e36bc3ac89170ba213e44278837105a163248bc72b10e2235c6058c13194634fc8ae86a90f5116360158035147227744eb8471203e23bc1fb907b122e1ad43548ba51d3a33045c182a30b1a2a0467d8d7d04de0b545338afe922f12cc015897115962b3c5688ca31aa62bec6a28bd311ae1ea448b8725053a33d44b44971896600ac79e897912d225c478349799e7a00ac01a8189031e016474e829d170616345408e8503d63f2a4b8cf3d096625a455b8bd10f5225c462f8ae1046e07d40df4971896625a457b89ff140224a461e899308b6081411b816315ba2c7448b8ceb1d9d25a66c48d35046e27fc50081d3132630f4494cb3d12522ed248bc369064a0b52485d1511c39171e2ea85fb0af105c628a85c702e123b66608dd7174a30947f348e588fe302c6098d311a7e09e48fd87a922fe3302454c59521223642450cc390c26183c3108cd10c9a1a640158c050b32003c2a480590af21ffc28b882c90b71d643b488bf195520564e88df28fb71ca43ed48139a8e42ca402c3a702bd1f6e3b590be8f8f0a8c14f89308ef715242a290e52159112e22583688e1f36f453c46e18ed6224453946d98ed21e9c5e98bd719462e5c10585ed0bd607445ab419f898a24244bd8a0b033d1a3e484897a8ccb212c17b85908ca7191c768891d1a821dac2598891140117163958d6085330a643e488048b3b1c8c74e43b390e221bc071834e870b236c69789be86ef21c44378e3a86e71dac5394355822617aa1a3c29f054644ea191c903174a3072156c01b07b21f6c8ca417382261da40658729055a129c0b9887311260bbc6e485eb0afa0c8c1a3820d15a2328c5c58bd30b8619443d343478ca6197466c42ad803e1ca406587690226404c0e881d503a621cc4498347053e0dbc58c8b1f1946335456f820d0b8608ec32e82ac868f224c43982ef1aa627ac8fe8f048647044c3b480cb0e5212b40b9887311260bbc6e485ed064619ec29b87a71e263aa2191c6451baa09b478242ef98123912156c0cb0e522c6458f8ca31e2234fc10687a70cfe06dc3228aa91dba05cc439833e851f13ec51a423185420daa0d5c335068e0daa0cfc939144222a20a9c1d3165904466a18faa81cf1d6485f4085932e22e46f9404f8616036c1a64043a0560e2201fca211a82379c36c89a713c2275c4cd8d08804f28843878027132e1b644ec8489203e31ac260803f12f5009e3878a21033e009c80f84c1007e275c4cc82ef14421c3c013848919ca067c80f84c120ce00fc4eb899919de126401583f7093611c4351804300aa00840278d671622351457e8a6d0abe158427c80e7118220d446280850f9e14b479f8e0117a62f44651898c81cf00ac705868d0f2e04440a5824907420a3a042c835070a1c943d3404f80560084351849b0932419c6728cef00aa288480f84c1007e0fdc2448c6b08e22b445eb804f0312063c0c5841f153e1f3c3f080e71e7a02140b1913f040a1c6c0e988fc810b3cf40c5818f00aa0fdc0428e9f15fe082c5be871b234a1582073c0c5016608c474f8a5f21f60822027ca210912407c24d849918d613046729067007e33bc0158021009e2f5c56e8abd15a21a8c0df816702c6054c073823107421f8455d415380560084351849b0932419c6728cef00aa288480f84c1007e0fdc244847102a60e8455d87cf0fc206ac5af85130ac22ddc6f78f11181a092414788c5158245dc51a428f9c1637e43468797024906ae59188ab0e36477c6af80810a56118446281251bf1054e015805502962a5c54c8ebf1e222bec6f78c1303ae15841c285131c162d7c3ac8b230f4e074c38d823501ee477a027cbd7157a2b44351805508e2157c5bf8e771602013c04281bf02a6107c34981ab0dc20034886866508c20e1c118814b0741054e2af8b751b922dfc73b8b771e2200ac54f82bf0fc208c40a582490742439473c85d90c3a054c2bd87691bf222042f2423183fe330c088408587ee06240c7818b083e3a7c14e82d9036a08146588208809f09bc0b182d5037e0a74811404394421c3c013848918d63394833901f0982067c01f849900560fdc24d84710d46015402780430002000c13780c502c602145688abd227e3cf410281bf0e36353c73582f50d0e0cd42af8b7d1625010e01586a30086) (q (ReplayFast.packedGroup 6 0x375c08e8e9d02ce0d1a19bc2610a3218742bc80a10cee198c360802b15ea10bc38a8011008e245c12e85690ea604741e48495144e32ac705897d139e137c19b826b04e200cc36f8161110e0d1e4ba873d15fe478a19bc6c1085e246446b8c0b182a30347888b01142a0cdc169895f05ea0d1a48cc6c1085e2464619896112be1e6c194491996222bf481f83369193011c130861d0056038c1d588a901ea048c860811b024a053c28c8a570baa16542cb86010bfa30143e685790cc6232433a456984ba13143a98568922f3aac4488dbd0f51232638a86c104ba1d4c24c834f08cb0bcc18e8f6f08ca319c75584b3112235543d448a98c3a21340af48778c1e158c2ea47e984e20cda3f2cba5031e1f921abc87706ae235c3f48c1490ef031480a435786ae0b4c57c8aff1e222afc5f2833f1d0a07fc0e0427b84de031413d913e909b011c30e83f30ada410a3f2c0cf1d3e32d408480b309e91c0611b81f303810bae0ea82ea8d2715143054603974a440a2ffc4a5096615a65138e0a86532244443893318422cec47b8ba8858b10bc0e08abd156e2afc6a28d89186a235c11989611122129425384ad1c163ad4513411d8ebe1c6c0ea87a9023a2f742598ae10501079e0e88e9f1d0a04f60b281c0823b1c6c3d48bd317ba1bfc570897d143e08e2023c61d008e430430180df0a321752023c7f91102098430e802b03ce1f3c3e487e10fc620743ef88210ad2011c16285d5115215ec2cc85ff07e6057c2bc83a11192094c12e802b0f6a028434986910cee198c3518715085e1d4c51383ab09c213c42758d2b027a25f436f83c707ee107c14e82c7006a2134194816502ce1c043d48bd317aa1bfc50a811c8e03059c3af87e5016633ea194c42f06521c04104820708f2031419643298f520ca44e38bd6909b07540e881d319f647f42c682d323d61ea236fc3c907ea05840c08011065a1ea45e98bdd17ae328c7518d450382235c0c6818b1d3e2262196c2290a76226410488d708e6302c60a8b01040e0c9c1968bb30c573fcc169453b95962b3c6a98d3d0c560702114c2270452088c29d8f0c858b098430e90e50b96017c882857901422932023c8810c3a00ac67480ab058a011a1b4c47108fe289c4f04321944e407c4f042c58056079c40e861d0fc217442ca856919d202741f985790da2098407086a31042038c8728035015615ec21787df0f921f3c3fc888106420b1401585d10b2a15ec2178881106a231448b883b09c613bc4ef897d135a43e4224846b070e0a7419490f709620da40b2816702c6301c6ea8e9f174a43ec79a8b4f17a10da61b481d1040a081c23c91ac86d347f41698aff157e4032190c1e7103a18743f085d10b2a15a4674809d07e615e441080e321ca0384055857b0fbe1f243e7826100561b443518035085e1fe444083a1058b2324162864d0c9e1f9448b8a2713ae27844be8471203e0b8c1fb86df031e0da419081c115722af46518afd040a07440e98876864305940b18e9f019e0c8408484f5846a29fc56e4321819e3b3c65a886116562ec41904369950213d4426816502c6387474f80cf094e2cd458e8368909b070455c8abd19462bf410282d303a647f227acb171afa14340b184f48dbf00ac2178ba51d3a213458b82a30a1a1b7a3f2c02b085e1d943af8ba51d3a309c58b850d0dbe0a7c1518cc1126621843f2895e8dbf2a0467d8d7d09eb09bc5318af905b10b163fc88c90d4600d421788810cee1a4c02c829d058a2a041fb84f50ebe33ec2c68701040a45742388a270dbd1c065678d3d15f63d02315c22d045e3c322c6c2270452088c1b7853b83822afc58f44f5885e245c51389d713c225f423882e319f60ca479e8205174a074c02a8b2a86532b3c6518afb142a2f4c87a42e383aa1c6c840857484af1c042e786d50af1079e01582e301c6439402f803501c202ac3fc87cd0b2e18742b48daf0eb22204130826704a6245c0f385cf220a379a0f3c8bf117a094c259802b04c2220417180ab01c6439401a826701c21fe43e685970c3a15a46d78759122e213c41b83290f3219dc0f3847108f211cc4ee89df147223bc36082571e6a13d45ee8003021218aa12bc53b13fe28044c989231baa310a0f3c2530ff21f342cb861d0ad236bc45f826706521e6433b88bd096600ac130888105c602ac07190e5006a03843ac8917106e079c46b8c0b1812328c7888d351e7a3ed44ff85751371079e45f88bd04a612cc015826705c6038407180ab0ff21f342cb861d0ad236bc3ac888104c221b40f38ad118b63cf450082570aeb075438d820a84af094c13382e321ca017c3fc87cd0ad220dc45f82610b1a396c65e41e785c6038c015886d21ca017c3fc87cd0ad2165c30e8daf04a622fc13383290f321a6402c829d0cee035407081e70ba213e445e84b304c2220405580350eb2245c429884f106e2c4457e8b1d06de0da4084832505aa32f415d86c120a2407c271846f13be0f1c47783c909ea14ec500825712d22f5227ac1d50e36246479a42e38ff21f342cb861d0ad236bc3ac8853109e20dc45f88bd1102098401585d70baa22a482a84f90a3215d428a815f0c9a1e2c33b869912e2003c01a8059053a0b8c16283f704ba12cc32686770e2a1d4c1d584eb09ea2764477897902ca058c74f80cf06d22c7c56f8d3f046e) (ReplayFast.packedGroup 6 0xa8c16a42bf804a016c01580471102098e35f8a72804b439430e8025191908a612e80e78e564232012c267004a16640338715008e1afc01588811b750096114802504c6011c015861d21ca175c38a8881057e039c6d742bf8056220446e8c0d1bde14a48df855c8487088c45f40258452187487285d71102009402386bf00561c5430e88dd181a304c6f78d3f0abe1e9429487591b5d009630e804721ca175c39f90e5004a45842ea42298c3a439484a4025804a1752022c045009636ba111c905004d07de3958871211907ae4388dbc82e305c438381e78a32145c00787cd10a602a20d6c42f1a72235a0c4c8491329048e1d7815e823b3a8c62f40cd88f22caa050ca2d098a390a036cad51d460d6c10440478c3a011c036867500d64304426406d80b21f8c3f087c9008e187403680e3190e17540d685950b32003c1f980330cda19342a285790d1a184c09283ab1f1501b602c87e30fc21f24023861d00da079c2ea85950b320fcc0d6800f006619b432685451902187402c87e1008e01b40f385d50b2a1f8c2cc83f3035a003c019866d0c9a15142bc868d0c26049407a86910cee05840088715104200ac130881d0d8210bc3e78123066e32d42269103151e04743a78a53019a235c6058c0d18263c4450a8d3f1f6e258405087a8823b187402c87e1008e01b40f385d50b2a1f8c2cc83f3035a003c019866d0c9a15142bc868d0c2604943e7802b024600441308821103a10bc3608337196a440c62080f50d2215ec38a87df0312060c3a9811d07920fac1f290cb0dbe12cc2538990835b01643f0861d0baa16641f98595008e047c2a481ad0af2348430941e78c3a037c87285cb21823cca0c4c75900b21f84023861d0baa16640c490c11c82003a0c4c0590fc218742ea85950af6048c130875f0eca2084015818919f61dac3ac806d0e2a2074360842f0fc61f3c0238011006632d43368c410c9a1d4c0c185450792184c0929103065a08a429d899108e608220c4c26100b220743608821085e187401a833721ca049442683a102bd048e03680590fc61f84023861d01020fcc12e81230eb206242a4877b21ca003c2ea80330b2a327a0c4c7150c3a182c309857b0b9603d48608125006605844ba412384ba02cc0e8808107e60984036871500b220743608821085e1f843e780470c3a1ea45e98bdd17aa328c5708a15158e081c455896108fe11e432f877b1bce240c2bc8c170d1a2c8c30980f50801028647986c1085e1d7c1718eb480db01644108261103a1b0421787df0fc21f3c023861d14ae174464390c10af6165405590e501c2213401a85490c2615e43ac868d0c9a193c050879506d2048c3958189031e079c4af891d03d60744036810905ee13d20f5c059103a00ac13080470f9e1f7c4108a572182321c05590e501c221342a4861d0c261f842e885950af21a34326864f01421e540c4842f0d8200d43ac83690246063c0f3895f124a249c48e872b0af607ac036ca2700da0c820f5c36903d640547548cb51e22440c60588d680db0f140364189885e00d43ac836902461c6c5d28c1d0e561b042178189192e25840f3cc371d462c047a0406d87420afc03641898d820152091c6c10f522f4c5ea8ca3142a15d4106820b12be079c0e8892719f5028630e805914ae43040238c8721ca152430987e10ba2165442685790d1a1e641294059808e098430e802b014211c41a3812301be439407180e12182017c2a4847f08f211cc33a860f0c42184c36085c90b2e172c3ac857915ea1f34346842f0ffe193402c866703120da44ef879912fa008444890f903ee080487d81c11baa2adc257829f12462a2a0fbc7a9122e2f74430886d065e2c043154123868e0284238804704c21874015824301ea048c860811b024a0044035851914ae19d42ea87150d8215ec2cb86010bfa2bd43e681ad0af210bc3f587fb0dc60cdc33b815108ca0d3c12e847908e604741118eab03ed088e23f85ff219507de111833303ee07f405990c705890b8e0c6829f174a0b14881858c84471d7c360842f066e11fc23c8473144e382c252835702ce0b8c4ba8207196a088c74f81c1053e0ca21abce9d174a35f459582f703a2063453f8add0465090e023861d109a057c43b859704861f321a3c0470c3a0d1a050c0470c3a02841a3cc05183243942ea85190ac6430430740a181420ebc0158047014220b4121c5470ffe090a19bc18b1ac90ca655e858d15fa1ba488142e38d8210bc5678ca31a7a28545e981c112c2257c3d4818d065223dc29d42438c3a05440ab815b0c42183c3098599035a193434686990af2016482341ad8a2a40d473c40a19192011c130861d0056028405580df21ca035407090c1006a017c2a48c190cea188430786130d8215ec2e485970b961d642bc8af50f9a1a343718667085e1fac3ff864f1ee201640c48243035a1e641fb81eb1d5240545878b131e2234f45698d3f181607042ba87a911ae05941ab87e504e2440a0f5c87110c221b451387c51982275c4be82e303ce07ac3f28a5f02ca042417b81d1038234f453e41e78f522f4c5ee8ca31d46082c89f81e68143232402382610c3a00ac45480f502464304092814f0022146452b86750baa1c542bd85950b2e18042fe8c0515ea1f342bc842f0d821fac3fd80a10cee0cdc430886d14a6)))) (q (q (ReplayFast.packedGroup 6 0x274485b415b8c3a45d203dc7890c9616544cc860b1956201c2a840678c9a14848ba405b84ce454c133802b001a0044023805704ba098435f87af17a62f745eb8bd51a623a8c6a28a6d142a44cc70985610abe016c0338533031606fc0b38bd900f5019e02b804700560034008826704ba098435f87af17ba3a8c5ea8a1517ae29b42b0855f00b614a4709913315c22f4c6988ca3004a187474f815b0cee1d940c78067038608d411b842101ea129431086130f3228b427b84711fca020c0038d7d15223874253811482b713e4015815b00f61efc43487d70a8627345b88f5c82b7193c73c85d50b2a1d4a03dc51316be2c5c5b38b231abe306c7ae89871a2d016e2178ce31746070c6d3895f0316144c3f98b60801b094c12e8267001a1cac01590c1008e009430e82610d7e1ebc5eb8a6d0abe14a430786130b321d64007803500ce057c024805a80cf0eac43887c080b7187401280470056099c02b86bf0e561ebc5eb8a6d0abe14a430987590c1e15ec310856117ba3a8c709913315c22f4c6518d3f00b61b843cc88af14960e2c33b84a505e641a48968b2504723abc54880830229016e3ac802b0d7e1cac3d78bd714da15845ee8ea3226635145e98ca30f1e19343278f7314e6047c5ec9103111a375c5b38e1d0a2611dc0fb400da182011c015826700ae009430e800d08ca016c02e8a3904a60b9c13086bf00f608a4370804b0092292c25b8f770c1e136c484859718e5016e015878f0f1219344198396801b4304012861d0596016c51389e3001a13840af405ba182099c023861d005600341738252801b016c27c861d2182099c012804703321d64033800d0b32323430786951bcd019e00780670d7e44246f887ac80b7187416587c92182011c015826700ae00942ea8e790b2a16646f3800f0a9a184c640878f05ce012402d86bf04521b847b8815b0932447c2718da506a50b9e0af822904c10b2e28f87491cf10af63c7878900fa009a14dc6bf051744c43d6415b82b601ec0248a4a84531afc37083a083334304012861d082a003c0258612827b1ae40b381c4823f221c22940d58b2a1cd42eb405d8056011c419805784ba099c1d78025008e1874015805d0b1a015c08f812519a6066406a85691ee1047e0158057008e163413086bf04a61b8409e8a27023d04f6015804704a60984438813d0451047e08f802b008e017413082530d7e015c2c686e1004a187414590e711ba1d646098d3f05ce0a6a145c11f0056011c02e826104a61afc02b858d0dc21874443888d027a21b46eb8c2505162b5c5e98bd717aa328c6a28a6d142a0a6c38a8de70cee31fc15d83eb03aa058c44c429b875e42c4178829b0062037c73c42bb984a158463f865b1d390a2e61286bf0eca1d7c74e866917ae2f545368a150ac2196c63f413d911a1afc37087c111be1d943af8c0d182637bc50a8d3f0cd22cec5d28c21220636342b0411f8056011c02e826104a61afc02b858d0dc20ebc09e8887111a0a2c513811e851721c439587c111be1d7c472411f8056011c02e826104a61afc37083af023e1e3c6f390b10516439415e82ba8517017430e81230c02175a08fc3af004a0d5c860811f06b60b2c404875519520f1c14585e686b7104c20d8e0a86af009430e8356827b0a7401580470d7e009430e90e711ba1d643b2875f182a304c7518d3f0f5e19a487d8ba5027a36ac07a835782be0d6c309413d895a129c1178dd50d3a04f202bc05720cd066630e8cd3056e439202bc4430b1a01741298261075e0094023861d0f921f2c2cb85c501be43940a684650c1e015c2a682f11ef635d41e183c10332135c525911309c60d5c72f44d78d7e00ac2ff84f709ae009c4388c1e8bff1b8451645c58b2e1634023805d04c2094c01583af0c3a048c66990c1023e46343e584430d7e0bc416583c50782104c20d86e1145a3e8c042458d808e017413083af0c3a038c194832d2182046c08f82870b1a110c17885e720ce0b2c20d8f531b46126427790991a4916360158f8b0ad31f243e5831e80bb0094023861d1aa2017489a453b8d7e44c456b45238316070a27ac6c31d3111ee2ca877d0c211196012861d082a18443098f15001d1056012861d023645ea1f5c02b11be23743e8910316ce10542b043e590e217121cbc907004d0da65b88cc086b7015c87240258ff200921abc6b71fd50d1e30d8cc0865b038c40242f78056294c73c41f7802e4042012c253008e00ac19682670d7a098412e8025085e220446e8a73182a303460987650ed61d7c7518a151a7e22fc8998961193219a43e78322804b0094196804704ce1af41d782f6804b0974130832d008e099c35e802b004a220406f90e501c6055c0a683470d7a220401588dd14e607dc609876b144e34fc3d7871521620a6c15dd0b50576407a1a3c42f11ba30546068ea3160237bc70a42d385460b4a196c32d04cd0bde0158025110218740af837305ed0cb613080470d7e00ac44088dd14e6304c3b58d3f117e1ebc8a98222865304941cb815e85ef1874860814d0a450b8e1598a610f890b1616c82db05460f6400c8952804b009413342bf88f61de2012c0470056009402e805b006a003444086bf04a60afc3b2876b0ebe20d445f88dd0f9e30546068c13160237bc69f910910ea1ebc32a8e9d162e2dbc2898543003a) (q (ReplayFast.packedGroup 6 0x1d743b18c15182602e473b8d3f01e5045e0038a5f196a2a443e291031116045a4c3c72b193235848048bdd17ae21a442e80ad017239dc6a28a6d1bc223744c3855e938f224c4e2c107211126e63408e9c932300742b049878fde2f9a4bcc0ad1e1525d600e80bb067d0b3e66a8d310b7e3a244e18847059d1b763518ee90db925c6423899292d33be476349538a3217424a2c0b91dd525067e3814a8f1b24e43c68d2a927b36a485649278e5221cc6df45ff861217fa25cc4b91122224c513899b0f2a21c248cc26d0669245e6ea87a5a1f61e92479c10711263b12473c767111e0e12472c403126121ee43987291a911c3e2be8581195d0d46437870e805b00b41a848719102224472142cd90f621c401540e981d20b32187c34f069603a418748cf8e2a1cac4ee48cd9d2e3052317c9c5060d17ce31781e28bbb1b043d78bd71a8a2f74580842f1fe223741b1c36305b1139e455820b041a07542f9441b820a39940a1816720e5092612f825504ce069c51b84e712f627844eb912108e213ac80f848909b624e420d807f04923d9468e424982962a5c75f8f11182609241c48881109e23642ee8c6910e618643de424990ae0922273ca3709ce2782464cf772395230e7cc88ad8c3e1ef2169cba50646309c13682d3126522a62978a6a90ef126485b40f38f5e05243588eeb1d3900a66da8f6d069600a418740f181e2002c07947cb919e1f2c466428f82160a3a36bc7c30dad05c60b88610832b2e3c0ca4875834e3fda03ac61700e9029648480a48bff0f142ff485b821225d210aca2d04290d660b38358909b12dc6d248338e3e420a401c47921c117de2fb88028b9b185c7b042578b9a095a2acca3d0ab1071e51081c6905b1f5c49e460d81b618322b3c5671aad20265158b0c900f28a48eb4805944247623ffca271c8d1ff630c90328ff318a488747e589322f3a20ac72d08291f263b5885a8f7711fc4a247a9820a2e9a3bdca391c4518c651586308ef31d9c8ea4755944245e218bc7cb062d1d4e0838b688e7b0e6c87f470b946e2f6a374c1a71db51b7e3258bc28d6f289c3aa447b8c3211ea342c4850f75137626e87428147028c015467587623b5a331c8c51971197e4628ee68c7f0e5488f408f8c32426a043c08f010d00b6016863e8c07180c1a7462b861637e230ec8df11ba21bc449800c8c070fa41a645ff9c623d2c6fc45e787123ff449a82c88b8b266c4b989d8851f02d42c085eb0bd216ec3b7828e86af266c67f403f9cfa34ac4b38357007d168642f90a08b1b21746bf88da8ae7222c46e41a1932e26644cd8ce50f9a19341e38a9f0ffa06846768a11083d1596013893906ae275a2a8c86f001915363ef897a8a670d5c51089da89af3c5c3d2448f90de3582245c2850b4101f64ee89e1133a01f2232c7f30d0a37ea22fc86b1d0d105627d86b902ce2d02209c41305be0d2c22f849d078d0d5e4ec8dc109160f1a042ceb10109009601283571212241426283c3917e28847058a1d24050d5e1ab8a21078625ec0238c6b117e266c24488c2878724e480f89351a8225b41e189971332266c3e6864d078e1f8c19083eb8cda0fd21e1ca2113b10f0627e84fb0c050e367da8ce111550d5e006825d0d463ca217bc99b1a55021624789da804b1e543ac800d04c20974042802505ee207445f40858f121e3c32689071442110c1d7835712f6348c8338997010a136c4ed43579442284c49c90fc85ef00343c787890c9a241c12e879504c21d6451080250daa22b402342e7821a062c1508a6a859709ec0eb8510845311e40b2820c81c312b4211818d0719019e136894080bb375470e86450832161490c4057895a108c0c6829f165d011e510875518d625ea012cbff10e61ca406580550f4e39fc5e98bdd17ae13f46518cd51d46351453688ab0b7e384c46c855f1baa210c3f787c4801b00ac30e8047004a015c133800d01be439407180e1218200d41298bff00ce1d6402e82610f821d643d68bdd17ae29b47518e1316022b54015886d10c221c402a87590abe15842948621045219dc3c7857106e60b543d687ef065e09bc4738bd0845319343cc839680f710bc6d3806d8ae20b62033c04704ce094c00680570056038c06f90c1004a187423286130a5220cc5ff82610abe37bc606802b0536237c3b588710445016e4388e3e801b094c006800b0012011c015826700ae18745ff805b00ce01b43d38bdd17ae3a8c536807b0dc204941d0815f04c2323443a825d1c2615846f391330cee1e9c5ee8ae10f8242fc3e98839111233046eb8b711c3a150c0e9803b0ac901ee023861d004a00340048a2700f608a43c78de720b508a630e8047004a0024513807b00ae099c3d38bd5142a08a448e82cb1c86266c1738573004d0b9e4af842f04c10b2e48e8a2709821314505901f035227644778c928453289c0158e0b098a20cc0d4c909004d06663c78a8480db099c023805b00ce2ffc01587af17ae29b46a28bdd16021d7c3b280570c3a358446e883904c215842af84f90fa61fbc66087c5176a2dc45d28a6117fa1c2c43f832f0cba01b417b415b9bae309463f406784c21c54023826717fe0034004802b0c3a019c3708229024a32340af40678e2a016c0238267001a002c00480250c3a289c03d80670f1e056c6d1854f0c2606a40a880272146) (ReplayFast.packedGroup 6 0x237444088df001601843ac87690ebe1d943b58cdb144e390c4cd8435013221cc24c816d872a13da04cc8dd1102390c4cc900919a2026450d864f1061026646e88811c862664705891d143a237c41c8e9d174a2edc601814b183a309c4528a991ace1efc3f58a1517ae21fc0fd87cd20021a8c50d85451bce19344a490f3121e0d6c2cc85fd13c211841c8400b80c20944132801f04b2069c65b8d671d7e2f5c609800b02f2400435387ab0f5e295c46f8df511ba1d643af86a30d6620e4440888d113a375c4358617127a05ec30586130b9200b6726857880170944132801f04b2069c65b8ebf1826359c5eb8a5300fe0184222816d02fa002c0d489bf0e26326436e87590ed21d9404c86b1005a185c6a085450a9a339445f87c910aa182a016c1a7196e359c5eb89bf0ed21d6464c8ebf18262a5c66a864f0d62193430b85a711ba22044ef86110c1601446d4400b888a0944132801f04b2069c65b8ebf1826359c5eb8a951a6a294c03f8061098a002c4df871317b21b743ac87650ca62374440910310e20c648d78ba48017094403f84c502fa05b4222826504b2294c0d38053003e12643bd839704461b3c10a8d41034227746888d2b0a72214c34a800b18c6374412b802c8017002c06d818482fb05b4222825104ca007c12c81a7196e3afc6098d6717ae2a5c66a8a5300fe018402981cd093206ac0be81f5078a266c299890712c6266c24c8d2b058227720fac3c712723c74292854d12f6241c16081a113b905f678e890912f6159449a8d41132e26643e6864d052205f41fa41ab82da1114128826504b2069c65b8d6717ae294c03f8061035613120e6c9bf0e2632645ec886f11b61d948818ba50ca2170a0d5cf1d121225ec505856482db11141288265003e09640d38cb71d7e304c6b38bd7152a354c6c48a9719aa3c446518a5300fe040c030805305c20edc0b688730b7e170c03381ab09ee12942628909039a07d4103841903a20be412187a70476194433f8e9d170639142c942f985f2221c1b642438ed2164c3798b850a0e14248818f0c83eb07cc11c875f0eca2dea0e6cf111946083419f816104d60fd20d5cf1104a209640d3805300ce018465188ab08e2407c106897507ee1974907416d84a2099400f8259034e014c1db8061196e2a5c65188ab05c211146b38bd7152a37246a98f1114a601fc0818a0f09ee11c480f904d0aea2b1c0eb83f70f5e1da444981ab0bd617b417c86650cf62e0c0b64061839a099412c872b00c228e438a8251003e069c0298243066a10944ee89e1120e19340fa8998884b0cd40e6826504b21cac0308a390e52094400f81a700a6407c26d840d03eb23340fa440d8446009c49c88c110290cd60e6826504b21cac0308a39088a1c6c394871504a2007c0d38053020601fc65b83b7152e2a5485b8f111b123724238901f209a075c1fb876911262b342f68deb04da1a1c29b82351d520744430840c84db1c9438d872921f63a746ea8b8304da199419a4243839a099412c872b00c21c9438d87290e2a094400f81a700a619dc74e8ba51706052c54b8a951d7e3c446a98dc918261094081807f076e085485b824308e21da436b8ac103ae3302212c25104ca09640d38053003e052c75f8c13039a1cac0308a39088a07d466d82151a82340c7fc41cd84ca0964395806114721114394871504a2069c029801f093233f489088cf199e241c0e686cf12c6068403f83951eee13da0e6c4990ef6193403f89a1072a3ddc4b5406184ca096412881a700c23b84353406184ca096439584250932094400f81a700a61c540a581cd072a018466d8a270ffe13da0e6c26504a209640d38053003e1c6c3928e9d02962a646f788cd11be1cac21288dd10721ca45db887f0fa6256c50a87d10f9e1efc5d28c270932220438a807f14a637d43ff8c7f2242233c30b893d0d4619cc4cc81cd00c636a464641cd8c2e01bc61c88a10af20734326804d0f1e323a212c25104ca007c12c81a7119a237c1288265003e09640d3814b1d7e304c46e825104ca09640d38053003e1c6c3928a590d4e3a740a58a9915f62a5c651886d10c2375c87d8aa90fe23bf416a82d9065e3b74212891894b3069c7704a578d4e1eac3d7875f2411018675f8c131ace2f5c0d380611b6e42cc65987290d461af450d893d8a8a152449e49199baa1a960e9820483f737dc4af83d1120507d63b581a70e9a1a7c4fb8bb516d633046eb8b0516be07ec07b8a5504de052c8ce8a97152a359c7888d8917ae42cc394871b0e4a3a74352867f0a1a298c0fa8201046e0cd4255830683f727dc3a6869f176a2c146eb876b034e051c54b8a951ace3c446c48bd7216632cc38d87251d3a19fc11d8235095612c40e881fb060e246470e4a5581fa03dc65a4a5380fe069c00f8a27145a1cac0bc4813859a204c391871914833a7446f8ec1213d28f630b8b2094570c247c64a29923a1ada50fc6bd1ac1286e30b806f18aa284e30b91d318c6003c09888a09423018c2a490ed0c2e4212399cb3d0e65283e0d484c4813f292c04f83888ba714542e94a09911e1d5c3744a0381862faa4f5c87317d51aae39789bb0326396c355895693c711dc23e89bd1c3a1094491895887a70f4c10649df9102224c45949db8ece3c0a4ebc11711b9274e3958dba81e7224485f88dd1e92))) (q (q (ReplayFast.packedGroup 6 0x34d40a5814901060c144fd8d170f8e112c2404305930625fc883830522e50d461f688910d7e1ad435486c106a203ac1fa8c151812304c73b8ea31a6a34fc0a5814913fe28043d5808301fe441c8da8a5f08461024212c01303790fd61a88bd913ee3a4464a89ff0e2a47fa1f6c89113890dd63b5872714f23c7c1a88ddd17ba2f5c444888306e90f163b3888f078a3c0c12643c5820a0e340a482511d7e304c4fb43bd94b226fa1dac3950f9a22f46da833e84a3223c3b3886910ba375c7488c251d3a09445e88d3513f223944ff4391917a41221c6c88f020a0df684388da86eb03dc73b8d450ade2f645f3433f9dee3e72164c289050e0a147bb88bd05720df418d425b945a05da128c75b0e321eaa121c719238d07360a580bb1dd6052208ac76714f103865af85108193096416d825105b102de01980d301c2002c12e800d01961cc4166847f016e04540648c0b19463c4466a8d311d2a22ac563833b04f21eec2bb88490b820c1c1658b671611045605b8125074200cc06980e104ba0034311826710f61d643b588350c263dcc51685470a920d6c16440c99c4200ca05bc03304ba003407080cb016e2c4c7888b8d1a7e302c1338731039902de01980d301c20974006800b0192099c08a80b710f6249c3af83288193038412e80d300660034064800a81c3188c1da8390819311fc06582cd067e09c44328cc10e620e3471b8b2b1882440c06582cd0e620e3423f88d7181630546518d3101c23a543dd892b132902de12d8727016e2c4c5888d3f189a1c4c3d78329048502de44688870e4e02dc1ba8c4d189e351469f874d0f5e0ca466040b7911a221c12d88730c861c4c5ee8bd717a235143a68dd7198230945b8892f0a7a038417380b71c6e0fb205bc0c9016e32d21bac25b0e4e21cc1218d6106531ad43548ba48487221c39388731882440c121874d11f61f5c6058c1319aa34fc2e185b90f5602dc379425b91221dac1a841838e2a05564b989e081a7034c12e414d8b26046e0b18418822b1b040be40d3904e099c0058cbd0d8200343948f270067188c006800b0756094c12e826707221ca41ba86c10f5e2f4c5ee8bd71a622b846a2811501a605340af80f52182046c0aa828715ea244c12d85630c12181c01981830c9e002c36087af17a234d45e98d31069a0d4c7b7847109de126426d8e431c5e21c4259876b1cb9096e41b834d06a6214c42c84710932374c305886f07ee1d6446a888d03f505561d580d30c46002c006825d04ce094c1c88375022a05340af811b0e521b043d78bd5142a2f5c6a283c5085e18744b08a27093223bc1a78f6f13b1053639486c10f5e2f5c6a28bdd16023a8c03983f3085e02046b085a11f7a071443581631395034e1d58267001a0974394862304a60e441ba800b0d821ebc5eb8d4517a63354055814d02aa034c06e8e9b0a920ca40d9825b0f1e19341de85791a46199c6e785490c1e15ec2df886f144e44821dec4f90a3616ec45f8ef28653192c32486210dc642142bc88210a4d04561d58267001a0974394862304a60e441ba800b0d821ebc5ee8ae11d462f4409281150652034c06e8e9b0a920ef412d864b0c92188437188bd210a208212dc1b30f32191c346825a877b231466d8ffd1b6a202a08ac1250d820034394815500e60fcc21780810616369c0e181c5201a062c0b1844903a633ec00386eb0ebe2a440f48115015208e42bd8455169d0dd61d5862304a60e44133800d04ba1ca440e8375078a28b45e288bf10de18746b08c130d4634fc1de87ab09be25b473a437599ca204440e8cbd0756188c09288bd1b6a0e2c6fc84df097a0b242a486210daa339440e83ab0c460ef409288bd1b6a0e2c6fc911509c6136c7bb8f6d069603741f8859f06ea25ea1decce5106e32f41d5862304a60e44133800d04ba1ca400583c5145a2f14437861d1ac2302c60a8c130d6a1aa46518d31160234fc3898645167a357c5d28c3d182e0ef47ae83f513920eec4ca43bd877a03844ca891d138623bc4bd43f59baa3d740e989cd041224040dd8b26878b0034448825304ba1f6c13343918b7a33221c2c4230852033a1b8c36f08a20daa169c2d307720c8a0c3cc15181229d46e485ed0bd61bbc59d8e9d16da2e0c0c3433597ae2e5c7c442e185f2096417084231ba90be62538cbe85c30b6c16c827104de0a7c7868265894e375212cc4292051095e2be876f0bd509461388ff28017002c1304243859a270c4e68475132908c63b98e2a842b1da41c241fb939a272447a88f11bae38740e984550471024e5308b0b01260dc402082b08127024c18241f590d223520d5c76b217e21ec447800c834300343b481131126237485f8c1518121c6c53a8dc9167a2cec2f585ed17022db40c3c6d70cca08c42a0417d9e5205e600680618ed2224c53940538ed229ca005c05302fa1114005806104a2099412c81a70dba3b8400f90b30f56336c3ac8769106a0f0c0bc90a704463054641839482fb014c222800b00c209441328259034e1b7452c90b30f56336c5168759106a390c4be817918a21b34166818682f3069c74b40998c2e36a421d4053801601841288265003e09640d380532012233446f88dd01322204166886f1dc21eac3d7876902f61a8c5088da88133094412c81a704ca0184714825104ca007c12c81a700a6) (ReplayFast.packedGroup 6 0x359c75f8bd718260fd203ecd8b00120b3446f8c131a7e305473b80590d6a1aa4126871322fa097202cc0151b16002435f86c119ca20dc78c86b50e560164166847f11be302c6098f111a6234fc4e689c9137e1bd41948c41183a26541dd84590fd2240202cc0151b16002435f86c119ca207402c88bf006601f40648d671d7e2f5c60989bf07ea237c3ac886f0c2e165c79088b3025e36a2064c14b220202ac06087950b2e22ca02cc0151b16002435f86c119ca20743518059138e01f65168cdb11820e546da84f71bf20e241348dd3048a0d6a02cc72b04a61da44df8bd317ae34c46a288dd0c3a220436640159b16002435f80150e56016403e889106a242fc3b3803280fb00546c5800900fa223c4ed407d8d7e1b0467280591b6a0e5400480150e563794019833f0ed60ef202cc0151b16002436086bf103a3c6431c82cd11ce0b2c02c40159b16002435f86c119ca01f412e80151bca03342cb8151059a2fac05580c882a3185c075843a819b005435f807d04ba362c00486c110222074393845106ea0ed2064cde50c2e165c21d40159e3209746c580090d6a1aa44488b331e92237460a8e77002a0c140e68e9d0e321d7485f4015982a39dc0a480ff01f22c0425784a906be090c16a8429002a32b203ecd8b00121ad435486c1078a0972004c07d04ba1a8c3608d8b1e321afc40e881119ca01f400480cd111e032446e88e9004103360668d8b0d461b0478c86bf103a2044672807d0012126c51c825d019200843b5815102ae05744d14157947237041ca802882a3097424d8a3919ca267442a81511212241c4e78f770c9a13dc2a2839502ae057606189ea82af185c64a860f026203620a8cce510aa27844bd87151d62377434b80f51b89033635186c11b163c6435f881d1022339403e8009093628e442789dd0e2a02cc12e88bd01932ccc12640b38ece1f2c010834304b9002624d8a39132e02cc4bd80a112121d5442984c513ba13dc6958eb10432084412e869908de0edc1e38185083e002416340b3927235044b18084814328e47c8804680fb3c646c580a100fa1b0451c86bf19ca20dc35180c908e2407c24a83f702a2265c26289390a4a234c4bd8d03110223bc48389d5016605cc3c9878d0c9902ce36086a90d6a1afc0ab8759100a044c0ae8e45016617ac5c98b9b194629d489f8ac70656139a059c86d0d7e1ad435480cd15962bdc54a84e70166440405584f90c5a39e2066c1130d7e1ad46c480cd1bd614345af8803164505760898c1518122b845808dc908ea17aa0abc7590e5223744028113030d054635f86c119ca20dc35a86a9111e1d9c46e887b217e302438d8dc91a6a0ca459e8c41170205440ab89f90822378a0abc7f3219d05462f285ed011a1642064cd8b00fa1b0451c86bf19ca032448489e113b21c540a8899681933c646c580a100fa1b0451c86bf0d6a1aa406484f71eee131425f86390ece21ec0d040c99e32362c050807d0d8228e435f8ce50d6a1aa406489dd132e18e43b383a110f6068412940c99b1601f438a80c902a3223c3b390be81931c5478c8d8b014201f43608a390d7e339441b88110d6a1aa44cb84c513b223bc6ec8963120e224c1db8df31a56094c0ae815702a221443ac82c10226175427c80cd1596302457b8e45016617ac5cd8b9515c237ac16b83271132216c11d81cf03aa12b40f38329006a2cac8fe842918c102ce089889308ea2b745cb8b1d0bda0be406480b308c103260dd80c888c3226420c846088eb37ac1938234819b044c44986b50d5236246a98dc91bd60b5c2f685eb016608d40c68327019a2b4c57f4235846a3ee4230c1d11b310c9e0dc80c8819b1aa420c84e706520332062c86d04e22eac72240b38226224c05980c5065639146058ca30fba0314059811316ae3b3c0ea836b064e0822195c86d06563b3c1b540a18d8228e435f8ce5093202845e28997075637044ee89d9098a19ac4b18d2b04d20b0440240a189321afc360807d1472339441b8d8b0d6a1aa44478767217e1c5439488cf0e36333c4be899f167a0f1c5c083f711ba30546048e771b9234d44fc89ff219e12943f9896b0bca0eac0a580898112164203ec6c114721afc672881d1b16118424c8033014201f423a80c1153a3d243b584819122008223ac617127a165c65d860b01ea2204844407d99ca1d6454e8617127a165c23a8715119e325403e884f1b521e443078b33026111d66ee90bf01ea3cea050c499147222fc4cb90a31b8227744ec877b014219ac16044618d8228e435f8ce51b1611840128269098e1e5450e44619b161b0435f881d0c72016439481ab04a50b2e6c582cd0d7e1ad4354872708a2097423f887b1b5a032c6518f1119aa082c2e186f723460b2a228c2cd1405112e3b482cd020a05246ee8ebf0e32304c194874d088b236c21ac88b110a3302212c8dd018223321facbd90e260ca444b435191221ad435483510eba186c74e8435182a39dc0a5894502910d464488f02860b362c44886bf0d6a1aa43608305077210a412188db13ee10d443782510c3603ac1fa42438d6a1aa460a8c131cee3a8c69f814b0292090c07f86451d3a2ad4775819b08490c166c588910d6a1aa436083510f46186c5848b55183a309c182843591b62f644fb83ed90ba3302182cc0b182a30246988e7714ea)) (q (ReplayFast.packedGroup 6 0x241298c9903560ba48814327801622444498947144e28b4004872b0bba15446b0431586c60522187cbd911ba440c187825e8623440c187c24d020644046b48059801601643898d6b230235b2182c47703a6082a174c00b00121cac64c8d6d17ba03e407f8e7722310b5e881888714aa03e407f81168597221c46e42c78e8222b2057c2cd17d6237c6b087c1015e305460687231cee37bc6f0855f09a626e2160d01f1272130469542438d0204420f5c77706a905ae448839d19e103761e883cb001610b421480dd04aa209400580090e4e21bc6c040dd801610a421683cb079e03740b5825f04ce03041068ad3189e20944378fe882d7002c06e8009003e21bc3d78ca71fd10376393816a813327fc3f689fc810700243ae87ad17ae29b46a28bdd1cee190c375808303d61f045398db71102224404c82430ad2086443985610b6a0b0418583090b460b1c06e80f5028e049206ec39305960adc6898c6d001e0f1c7bf863d01b90b2e1c98ca905720bc2163c4051aa10b064488393110239dc160812519e2104c1c54243912222045eb8d451b6e2f7457a824310e636d473b80d30583052c05580c109420ba2121cbd71a8a36dc5ee8e77001a185c2cb85670c1e03d409981470946028a04cc1eb0eba0024539889111021f043d68bd71a8a36dc04186430dd621bc166821907262bd42cb8db501323e147fe8467135107ae3ae801f049a007c0158a9d04a5020e04180090eba1eb45ea8a15085e257c0f58960842320dc637888314e5077e3208903182e2dac2678b231312162c0ef86fe83d7248c48f842f17ba2c045708ea317a6190432181c503860b6416d83dd007a1f6400c8211120607ac5d487c5155a2bbc5758dd50336411414181dd2291084601e89230c82190c60b8c1d15562bb42678aa7033641140ba84b3021204e20f5c98917ae35145e98cd50a9600ac2c188630dfe07c42df408380121d743d68bdd16023a8c73b86430e2a1c5c38d802b0f8229cc440888f1122220c444800d03d60864108842f0f3a052c0e281c305b6020c00980370662034210cc02b001229cc447800d0f5a2f5450a8bd714da2f7473b855f1ffe3784731814b0106005c8c94211801a00ac30b8af50b2e11a46d180750a2a03ac251878a83d700345eb8a6d17ba39dc0a580ab192a157c6f085610a861f4c1b4410f817a043a0f3c88508a50726449836c838f132c15a41ab90d2351a0d1c5730f89068614488c082ff0a1c0bf4187911622146eb41858726361c7aa41838726322445e4173917e288485140a7814e3dba0b6c9f71981055e79784ec82ab21ac46f40e99212241426683c2819b20741e140b3801a00ac45f8b331179002635f86c1001231ac066815501d21b0400480b30d7e02dc6358ce5117226947c240b382ae016c08381490d8200242218d8b01663afc6098bd900b21cac6b38bd70f5610840ab8a9915f63ef4449875b11b60ca41f641578d8200240748059019a1e8405b805b18d61afc1ca830904d2055c0968da9069d055e1848395103a4452074c0b3019a02dc360800900b601646c5835118d60c243d08443087a0e5418740e1869e03a41a540b38d82033451c800918d61e8405940cd816e1b04004805b00b2362c31c8bed12e6009a05bc6c10012110c02d8d8b00b231ac22484210d7e1ad435486a30e5203040a58a971532328c7888cd515f602dc066887300ce170c2df8fcd02362cac0708f371981038642585830672357c13780e082372d9c5d2811b0a210336060814b1ace2f5c394842511020284859848081431e8451c8c6b086e266c05089670a6502de6c5805b00b203040a58ebf1826345202dc0590d8200246c586bf0d6a1aa412980b70ed2033439589bf17a62f5c66a8d4500b6054443788db17b2222c4428e4916d616fc2dc8b5f018e144202dc05904a602dc3b48d8b00b603320a8cc6b0f420eac0ab40cd8d82002463584370d7e407c06683ab02a2055e071834f02ab0c44672415180b21ca406683ab0d82094c05b87691b161afc7648bc481cb207446040cd8d82002451c8437203e03342e28c6a81af390c0e38f010f2d03363608009086e407c51c81831b16094c0d58058816f094c02c86c11b161afc019800d016e1ca40d58024819307ac4df40b38d7e283467240858e52357202cc00900b21b044bb405980b2093203ec89109d9016612e80590ed61b04004807d010a02cc38a8faf0e9d02ce21b848702a9021602c807d0d82002421e8d8b16663ddc2218437090e31ac21086bf06120e5400a8f5b01661c541a7834b19fa03941f1407d8d8200246c58b3318d60dd403e8309072a38ea03ecd8b0d52204a02cc6c1001210f42628437090e31ac22186bf0d6a1aa4351825d00b2266c03e88811dbe052440e8a951532230445f8d531b922bec3b485eb0bda0214064846f042239ba064c44905e6285c1b584ad05460a842a08b6d16762c942c38275175102164b38d41010901f6635899b087a131421b80a11e02259c04240598d820024221825d1b1613c421e84c5086e121c63584210d7e032402c844b118a01f40a480f51bf20c54672407d8392362a02cc30906ee00544408edf06f900561848a691bf23ff414e80f501ae05241a481a3153100266c586c100120054516805900fa125c126825d0192336c0b640c9a202) (ReplayFast.packedGroup 6 0xa5c7b64023804600c42bc42959ba60fa414a419d8736374c0ce834a85130624195802b0e8a069c0c4832704ee251c1958745034e1d0c526802b064e09dc5f58f4919b60b344408289050a0a1c5e082b51eb20c6a193c74504d61d0c193813101ea04ac0078141050e2a5c166847f23750cae3a281a7001609ac21782db15fe3afc6c780a101ea0c9a194cf77071d0c9e005826b0e8600ac5f5814b059a2a6415c8afb085e0b6a183c3f10fce246a090c881111e0484308418983120952120c393048106260c4826685d30fcc28c894b02bd06263a2818915a2359c0d3814a83131d143a18a4d0cee1c5417481a70416074474a820d060a002c18a816702ca03f474e8ba5160e310459583f7060e050454b8f111a620622183c3951ba60d4a0c4c2cd067627241838efb03110a9621182a505b10c56105820d1d2a4562174c47f072a3b4a01cc1a700fe10bc5d18c0b182a303465188af1cee3a8c50a83051d3a028457884f3007241140b1821b1d750b5e30b85d50b32220401588dd182634fc3d786a30012318c2e342d18c2e175a117c8831112375a0d5cc050c2e0034323860f0c1603d43ac8f99001235aa05cc6171821022e51c91ca806f1cac01b8d6c80fb28b48e5403780fa00dc005407d9a7a2f5464c40378e5606fc01b822d1a4e087a01bc1bf006e07141fe872b00fa02e406080ad196a00ac7ae8c9917a62f5c6988d450b1a06ac4eb407d837e07141fe872b128200dc103820d011611dc23e8f5d1a9e2acc321819a807b002c004803d0f5e0b5c5e98bdd17ae328c73b8ea314da07140df83fd00fa008410fc1a7043e081a03ec0370206041c775814b156202ac060819b0cee1a1c18a403d8016002438d872505a235ac0a48a951532354c69e81c5037e0ff434190fb14c23754174822f1cd600f41b8889300f908be005818b1d0a08bc17e8ceb06ce223401282b085d31c0c00542d18e4a1c6c005800905d200840d380f71d0a052c16881be85d31ca4392871b001600240838eeb1d3a19dc17481bf157a34f46b38a6d17aa052c3d680ab0d020c562af90ac85d319dc394800b00121a0c34387ad17ba2f5c73b8a6d0296157c05590ac85af002c0048d6c857f283c148c2bd04eb088c1e1427390d621cc141401987b20064702417d9f7619746bc414d85420b62050c1a70281009644888931102002c1938199000a1e1413381a70206050454b8a951532328c66a8d3d15f637bc01280a100da21bc39885bf0b860c142bd817d0c3e184430585290a920b9c09a8081029a09d47e6850b084632b20a6c8810016224c44883270332001413381a70206050454b8cd5004a2a6469e8afb1bde0284036873110de16fc2bd878502fa187c308860b0a9204d40408ca3152a223444387c5220601445c2814c82fb0664193800504ce069c012800b0206050454b8ca3153234f457d8def014201b4398830519aa21bc2e185bf152a22344438e8909fe1f14881817d0aae07e68998e131ba905f6173855f14be1ab42c289e680a31844305852900a20b9c80e813480db224444987850016220430c817d00da1ef439a8a4d1a8214e47d3417d8c3241fc5268c050d250286012800b112622440cc800504ce069c08181411532285457d8d3d152a362454b8ca3111a221c2178ba31b4e0b6416d83610542028438f81d51d2a0c14119820708fa3fcc0db8ce281430afc8b69060804b002c440889311220c9c0cc800504ce069c0818141153237bc57d8d3d0f0a00943a186190f7a01b483f86d10d8e26642ca8cab082e182c2a3894880db1a8c449861911221e1444388810ac2157c294860b1fc616642ca813519de00d42178fcd00f500960cc889311220c9c0028267034e002c4438025014201b449c8d41203e1d0433c90050c9902861938199000a224c4488267034e00943c280a10db6350416340a1864e06640028267034e009448e800b0206050454c8a1515f634f42178da705b6028435186d1226607144ae86eb02ce1f6419140a19126187c448878511020b1c325854504e640bc7f140258016040c0a08a991bde2bec69e889111261e1444388811956382c4cb8999098a0094050806d0c3e0b1c2a28c8481432424023406d8206050454c8def1a7a1b0c2178da70f0e452c19b8570804b221c44986a319de1b442178da722960cdc03640058016224c00481f9001a1ca424781f9001600240cc8025094a05f444981f9001a1ca40058009033200cc3d7888d110e224c5ee8bd715c22c0453688e32296157c4e59103000a04245b890270a85009644981f9001a1ca4193889111020a44174802505ae12641d586b709ee25bc05042e997ae29b46a28bdd16023a8c44981f9001a002c0048199110e10bc0aa8f29066e01ec01942d7804a31ac24c83ab09ed0a4600580090f5d07e6005826903330c9c005889111262204263879510e2382c4be891d04a6095400482e9133207e2074c89111261e542638871133212e44408e0b01d20f0c0cc8c6b1272193480f83c709ee0edc67e829107d507e6448889305ae1ca438d872503f21eb427686770d0619341cb842f1b3e257a0fccbd317ba39dc7518b01029605248998315015a02e410181f906ca0d7407f8423196a2ce459542d79122224c3ca85dd0f5e35b407483c317ba009c3e78e770ade0b5a174c00b04aa))))) (q (q (q (ReplayFast.packedGroup 6 0xac03d833722021e6c54a8a991aa634f457d8def038a0b6c731899107b23f3432e851316be2d9c2678b23220633aa03dc199001603a421786c300f604140a48a991a7a2bec6f78e13038a0b6c16c8e631d1638044c88fcd0cba470a03dc0bb042e336c0368a3f0e86066400580e9085e1b0c30c88c50f0a097c70587bd034e052c48e86910dca1e1c54b8a990c9e199c69e8afb1bde28543378da70386456c1bc8d3705b6157c4ae818b03a609c4707832300f603dc17d858b14f5085e0cc802b001603a421786c300da085c10c8277111e0e341988f1a843300ac005806d01d21b0c2178199042e097c21786c3034e052c5f58a9910c221b469e8afb1bde148c03d42178cde028c477814b12c2285454c40bb833200ac00580e9085e1b0c0368fd10432231466d8a27042e098c4af891d1c161d6429d90e70f821fbc430886d0175098e61b8c35063634fc56b421780da002c0cc80e9085e086451386c3014640240a5871515322034890419980da00ac0108199001a224c00580e9085e1b0c78d8df5182a30345808def142a15844b08fcd003a085a0ccc19904a9085e1ed865b22bd0666036802b0042002c07486c304c6066412640e980da002c015821701d200341a4835104ba0d6c01388ef1006099c0058113112600243b4879b10023a0c296835d158223644368dd71c3a0d7e6f591ef05f10d7660a8c13160229d469f82e10f490d6e006802b1126099c1aac00b00120dca1a8c0e904a50bde51c8c6b12ce0bda1a4c0e9001a00ac10b806d1472002c24c80e3075610ac1a9800904d6094c3708769141e21dc27b871508424852074c02b042e01b40748255166644045078ebf0bbe0a42074c02b042e01b4005800901d22ccc8808a0f152a2a646b38ebf1b9237bc5eb8c130ac2157c14888930ed2391456687a70fa620f432a86ef146903a60058009042e01b451c802b01d2098e13188dd21123d246068c1301fe03e46f78d3f0ac2157c3d780170d02297c373421780da085c00683a104ce0bfe01580211472002c004823519b6088c46082bd12d6266c06b42bd99b628e4206901e846b223c1b94179874228e424c80e31eda0d4c2468178842f01b4015802100160af40d3814b152a2a6475f8d891a7a2bec6f78c1305fe1d0c195825906720414560833f111e1ddc11a88d9042e35bc2b087d31bae38741a1c1d3095608e219fc22311820cfa11ac6b90056069c0a58ebf18262b0454c8def1e7e041457d8a951b92362454b8ca3055e2e9c11a8a07036e106219cc7430c320ce43518cef0ac2165477f43398c321d0c51c87bd1f32241c124851f117a0ce219fccdb004e127c682899b09a10ce63a1861909d21c2c3de90e90ba23e642908cf723a6003a195ca39224212641ca8ccf01c23ddc184896a85ff00ac0368021001609a415ec25f00da0a5424d874f0056008451c800b00123f4417f8c131a7e32cc13ac2bd19b609d217fc74d11be237443089e1120a02ec3f5882e81773f446608bb5180222943b58d6b233a02ec52a4295893628e41ca80eb213a12347b68179909a25aa036c00b00560a5403686c3085e05e4006861d1126302c60a8c0d1e362c046f78a15052e3ef42b08f3f122a258400e882d235646444c2858716be21745d982ff164505e6015806d052a002c0bc91010656045e75f8c13061d01b608b8267022e2914015829502f2440454c8ebf1a7a2bec6f78c1300da237214ac117052a099a0c4c1891cf10a56005829502f2045c12f832b805610bc36181a702962fac7a487871532217443487f11a7a37bc50a8cc11a6e398c4b08b6723550a5608b829504cd0c9e3888bea852b05e408b800b04be069c0a58a9715323afc6518d3d1bde304c14a8e13226615842af81a700562fac7a48bd910ba1fbc6eb8cc11c3a2d9c23b830503a61cbc10281630a250a560058179022e097c0d3814b1d7e304c54a8d89152e328c6b386a30d5a1ae414a43078c321e144628306852b097c0d3802b17d63d245ec885d052a04142b9888f0346375c6608b591d3a064c3b781d5060a08e420084b4852b220412f8a450c320a5466d8785060f20243de429580562f640d389f7045e33047488e9d170a064c74a81d50ee22e84182847d0b1e387407b840082f3095408bc00b0056002408b8327060e05e488082951d7e304c5ec4327805610bc193800d201e1da45eb8bd50536288c5368a150a5614b42b0896100364644416885d110a1c648464327885e00ac4c380af06221ebc56b831b182a30dc46f89bb12c10c6e73b8ea30bdd0c465ee8bd71cee29b40a4814b1bc2158407b900684331dac10c892118a50c1e005811700120c1c00687690f5a2f4c5ee8bd717a2328c7518d4514da384c2b0825d226600ac3b4829b0a5e14b42958bd903ce375c4c684771c390c1e0058117005600247e880af072a0c1c51688c519b609a424b801589ee108400a8c6a860f00ac0578cb30ed62f745eb8a59053635ac73b8a6d007603dc5464297853e3e7a08bc2970056094c0058009049a1cac01b8c9902c635b46b08bdd17ae21744348e7714da052c6f080ad022d02be16680af0e32358214bc02b0016002446e8c131a7e32641264295820642240128310806302ac7a44023805629343a1873f09ba0624364830712f61f8c49d869b0f9a20bc31482950046) (q (ReplayFast.packedGroup 6 0x1c1407a80f7057218fc65482f1071a04741be82f31ef90df64c181d30956405c22e8ad318be3a5410288c719f5047607b86c3034e04748068ab9157a2afc6518d45186a3a5446a885d09e9047636181a7085a109c34e8dd514aa058c08e82250456253c102411d94aa058c07a86c3034e04740c983bb17f222f45658acf0f9e34d469e8def037e398c11685031cb90de61a0802b04a2067401b8247034e098400d8ddf00162a5c54c8ebf194628546098e9503ea235442e8fdb09ea00d409884271efa0bcc80b869d0d562fe47f24341805609440ce8619006e091c0d382610036377c1d2800b1102220c5348ca904fa03d415c8a4b07160bc42528f7705e60f241c6837d0c26074c4c1901708ba1d645698adf186e3a541028237036a13d213ec8830d86069c0a18a97152a2a646518d891a7a285474a915b09ea0de4120c4ab03a608cc0da8204833b006c6ef83a5006e207c0ce80b309b6438c1c48da906820902128c037048e069c005800904a1091e12f8497048d098600d8ddf001600dc1d2802b08e209840d3847d08ee0ddc13e810502862a5454c8ebf1b12372469a8a1518260e4436183b5128e05dc2108ca912c229a44de8dec876b223c1da4391820a002c221825b148a223c3bb8ba7239614b42528ecb0926280213ec01b006e09841bb84711bbe09f41c0c947118a05dc5348ca884fb002c238802b006e09841bb819d0d8611dc23e81a707220ed40a180f707021a7452a816304fa089411581bf15722af46518d45040e270446a438188ee403455e8abf1a8a30d438688d484fb006c1d2802b006e09840d3800b08fa11dc2388377033a1b0c1c883b5028603d415c8ddf0c7e32a41788fdb00963df430c84270d3a38746ea8a5515ce058c08e8193077622f41c087cf0fc213dc13e87b90ba215ec4198ba51d6a140c5278b408777184c3078f990af6193c4198644823b063c463811d037d0ed654c8ebf142a304c46a81f510ba26f44b08957084e242a1c8c4710056006c01b83a5001609841bb819d0c3211dc23e8ddf110229a4654837901ea0df415c82f1071b012c7ed43798d86069c0a18379153212c44f98a151c3a255c478822e86fb220c44086c301ea03dc309860f1f3215ec327837d201a2ae455f88af186a13d21bec6c3034e109c34e8e1d14aa08bc0b188f10a0a20cc7318e551ed10de644186c3034e050c54a8a991b1237bc50a82811cc613d42138e1d045e23c42808f68833b006c6ef8037103e29140598b5b14d20f1c142819c86ef09a4005426184c2097c1b8c037001600247e8426184c2097a0c2d0e303090d960058427085a2c947e2426188e2091e00d80eb06ca002c0048246842f17ac2f6883d08c9076e10b826082df076c2ed406981c60e9c4a5806902dd0db6004805286d31da400487ac86cb23141c98fdb06a604c414281c686c73a7470e81670d490cce41f80f30ac10c4600491a084a33b8464c4247806e0c446594245861635420d8c1b1005500de01b825283ef085c00541b19bbe0e3a0c0c00d1c0e371a07cc72b00122354145856110d214b429781f717cd00de01b825481e71f4c07440ad8fbe269a01ec22f1c3900de126802b001600240568037007a02fc0a589371532359c75f871b0e4a37bc5eb8c130abe2b5c340889c807b00ac12680ad006e00f40058009130e12641b1403d801600244c3889101e63d2446e833303fe305401e80bb9d46456a03dc8d90abe2b044368a34806f00ac056800b0012093400d8181006e01ec05d40378e56326401b8d6d17ae058c07f80f9048d0606056802b1122093400d80f31e921cac05f80bb89320602056c00b001209340158021130e006c126802b001600845f68ddf0736130c00480bb103e0e440568c9d145a01f446082450362374a056c88f19322f4c698872b1942328c5fc8bd714da351446a855f1e7e21a4296852f04a2330479e80ad19690d8624e841c86bb0e4c178817f071d080e10187c4866723747a48c0d002e2de2100c393135d02ee05d8252814f277405385d881770954005824d08e200ac004835d06c2008405d836308f211cc05f833317d63d2449b8abd10da080410c81c5084e37521b1ca27098e002c00d83a509ee42c421c87150e922e7449b80ab19110d86015835d001600244c3824c82b707d4846885d137a056a1aec01b0886002c004824d08e200ac1b0825b098e01f41ae83a500f701ec05f8107029635b46b58ebf0ec2304c1804361801600241268471003600ac1b0835d030202fc0a58d671d7e2f5c60987af0f5a1d8c18041819472002c1d291cb1ea612fc21f8ccf0e9206021aecc991ad20d721b0c01b00160024126802b00420e6c64c847f17ae2f446ef881f14da34d41c88767111e11dc23e80e70abe21a442e89b70a5a1f144ff89f9080637521aec03703fa052a1a8c2cd1c050d262ce87ae8667359c6a2814b0666237a17dc3d712c10a4664b8df68433221c44687c4842f00240cc420390ba46cc4418dbc8353033c1b541998ece223c53940e997c621fa052c9091336132c05240bb912203cc1018f4880f706a4266829080db1f5416d401d95f637bc1e682d5003a157200dc07b04ce01ec0068199001603a421786c300da1da456b8a2317ae2f545368a150ac2258400d865d0fae0f748af407b8332002c074842f0d86) (ReplayFast.packedGroup 6 0x474c47790e9001e255c00889f113e6295409c40f38126012c12f8017006e069c0a58a991bde0ce2049c00b006e00247e8800b006e09a4015800b0012005c02580370036126c04980af144e23140bb84211952098c073ca2912bd02be2518cb28127012c3a7849b0056002c0048017006e006c1cd8a3904ea022c5ad876b096e0d443e0404b802e00dc01582cd00960034049825d1126085413340938096099c00580930d8600ac025800d002e0b3401b836917a62f5c6518d311a8a29b446a8e0104ba11fc395913f158e47ec65a8434814f15a402140938096099c00d84430096003400b82cd001600dc015800906d22f4c5eb8ca31a6235140498cdb145a096c12e84710e5644fc56389cd139223544be872b06d22f5c5368bdd15c22f4c6518881110a390c78087970dd6380465a8c41086a265447d81d308aa22ac7428a46812700ac01b804b001a002c1b48bd71a8a005c16681e080b3040c7eb404b8056005c166804b00560c9c01b404b801600240574017801600dc00d802b074a012c00680e300b2044c12e8893002e12642158c8903123dfc3b48bdd17ae2f445708a75172e34d42f685eb0a5a01a451384c5173a13dc3a490b080d337ac259828113fe08ec4b88847031a024c6214017809600340158059112600dc12e8113001601a4073801b014e11c400580370096003402c825d0056224c089826700121da44df872b17a62f5c6518b9714da08c42f6852f062a060400b8828814f012c006802b00b2224c01b801b04ba044c071800b00d2029c073c2670d861da44df872b01ce2f4c5eb8bd510d221746518b971a8a29b450a82310bda17ac296815b11da162407c40a7874a27a403e4069809600340158059006e006c034826700161b0c015804b001a00dc3bb8059096609744498113137e039c5e98bdd17ae2f44434885d15c22e5c5368d351cba08e40f58e0102ce0f7c28181d118e901a63bb84b300160974449811304ce26fc5ee8bd717a22b8453a8b971a6a08ec6f5902703d62e9c4ff8a01031a14b44bf8931012630a202cc04b01c6006c79c801b1bbe012c1d280591ba612f42198069016632741c3824521dd01a600d80591ba610cc25e8ddf009600341d2802b00d20e3a02cc01b1bbe012c07183a500b2029c65480b319123272059c94b029e2102053ca6903421a1202cc0b30096038c0068037003600ac05380588167012c13340a7911e0e94005836917ae351452488d516b60ecc48983e680b3006c6ef804b01c600341d2802b0886080403483288097006c1d2800b006e00ac0258b330206440454a8a991ace3afc6a98def17ae304c02c8499144e029c0c48743216e42c43618e8b09ee391425283330391029e015803700962ccc02c8a2700360e9424c9101152a354c08180a70e8618643378785216227743de84f71336199c25287e501e5029e015800b006e012c8808a991bde2ccc02c82bf1cc613e43618a2700360e9424c8d6717ae1ebc134871501d6029c71d4059805600dc02591011d7e304c6fa802b006e012c599801b00b2251c12f8785033a04746e984db1272382c40f80b2833b00dc0d3802b166601643c289470c32002c8808ebf18262a6450a8def152a362454b8d3102061b0c7a48beb0442047c2af8881111a21a45b885291bae182c7f18599026a2f3401a891d0a86255c4af86430d0226ec4de84271bd635ea08ec02b006e012c59987850c32440454a8d530206006c1d2844300fa129425d84c5050a03ce1a9834b1b52036c179831d06ce165c14e804505e1016601580370016440475f8c131ace2f5c081800919320164110404b806e006c08e80a30932012c08281431ace2f5c0c48743147e03cc858817681e700ac0058037023a028c025810502862a646f78d6717ae062451f819d1cc63afc6098a951b92223c1578ba70a5a235441e80f2833b126400d83a506c223220c4c3690015012e00d811d09323f6c1d28ddf02620ae431f8f7d06a632a46da80eb05e2012c0c48743147e023c4ee89ad02ed06260058269006d0476005803700360e940158261023a04140c4819d034e050c54b8a99194634f46f78a151d2a091c6e983f704821b7c12886c31d16398c79f8e0122b623ac18a8363040a064c58b8163184e46ac63f4251803610cc25e8ddf074a002c01b881f1272444c2cd8d5a8483069c0828143152e328c74a8ebf18262a5469a8dc9111e1ddc5d38231048214b429783150e5e433c4fc89b511a9091e01b81a7005604140058143152e328c74a8a99142a37bc69e801b048e336c4a3807d02ee1b0c73184211e7e34dc4168960848f041400581a702862a6469e8a951a6a37246c4888f0eee2e9c29682470d8635bc12042478eee04140058a45239612947bb8ecb047228041e481d30925067612f818986e2047600d8ddf074a094430c811d1ba6121425e8189128e23146858b6510ae0d1406a89aa8313006c08e8dd3097a0fdc248802b04a2067430c8037048e09846ef83a5001609f412080f505720ad41c388bd068a1f840c442418d86069c0a18a97152a2a6475f8ca31b1234f46f78a1518263a548ad855f03ea235442e84f504823a5470e8b2b1bae1aac29a8531062909f64408fd304f90476128801b1bbe0e040158251033a186401b8247034e098400d8ddf00160e941a083790286))) (q (ReplayFast.packedGroup 6 0x17c025806b1f3204144478d8f1ca6360c54b8a9515323afc2948d8915f6304c02790e900ee15e427c851900de03b446c8ac104b204e4040886d180e2d5c3628cb4809f008c00d80370026005c12f802b0c521d0c83f806b1f32069c3ac804e80df09bc0b18a6280d7005c00987430db61454483824880bf004c3a18a45072a12641958ccf1eee022a011c01304cd006e0158013002e097c005803700360b345048023149a15147ad81aa8047004c00b8629148a11b200dc02b006e012c02f801b002613746e98395148a008c7ec8c6a80bf00ac01b805f003736a4369801a80bf005c009862920fe1d6412f8037192a069c015804f820a223c7c38e528037005c2a481311eb602e2009c0130742006c51c804f19b60af4111802709ee25ac46089670d6d013e009801b02f200ac01b800b001a0da45e88d3517ae35145ee8ae11d460974004888f00961d342b9869f0f8a2ea461087692266384c6ea84ab03a6378c11b86891261006e01580370016004c006836917ae35145ee8ea317a634c4651825d0ed20024395801b059a11fc563913f139a1d3403d80c9030e297c60d818b1f4a06fa00dc013002e18b4071801b009e230428b873a809f006c5168cdb002609743958037001600341b48bd31a620e8400b805f09ee1b346e984910daa24e4027405f802e0542027c3191be5006e00b8013197a00ac01b800b001a0da45eb8d45111e006c07a88d5002e038c31683a102be0fcc185806b001a00ac1d9804f0c06136c14c401b80260034015888f002e32f40718bd7172e2f74570825d006e1da41d0862d0bd615ec00d806b07e6017c4a5830b0152073c11c84a50bfe07a438385d68037004c07183a1002e18b40af811905d21752009c037001609a401b800b0012005c7e8801304ea1d3c3b5801b2339004e01b800b001200ac00982cd00de1c4c3d687af0eca1c8c520406f9a8e00aa009c0370016002400b80eb1fa2004c65987ad118a05ea009c00b009600ac24b8295072a00dc0048bdd17ae2f4473b8ea31a8a34d40a581491c2603dc07e80d1002607140df84210852063c116822b00de336c51684f680df2f644fb82031baa260c4ff8d1b045e3092030c0170c2e01bc509403784aa094c005800900560084030803681f3223c3b3863a81e700240cc802a81270b345f482cd001240ec6f4914514be35848da87610f81022666587ae80f71d340f381a280c3093464c8bdd17ae39dc6a281e70ae62f646f4814b12f23302025c017197900de0158021006e00345f6824c806f00dc00b8f5a806f0e542618133002e3d146fc401b8156325200bc02b006e002c00b809300c2006c03d804b04ce224c08986c32202200454a8a991d7e354c69e8def142a304c17c8e8b1c8a2b0443687c5175230847ee8dd5126610b40e283dd12b9012e005801b0d8600ac02580610e86005c0498037001a1864081825f22022a5454c8ebf1aa634f46f78c1322b6398c2af84f901120be446c886d10c2174473c859901da00447ee80a79baa1f1429a87f503510226005800d00361b0c01b809322022a646f7855f0a52398c27c8061009601ec12f87850c321d0c00b88810c26182c2cc813521d217d200dc07b009601843a1801b072e283c86886311272407c73e407b812600dc03f835a80c300ac049800b006e0024030802b00f6029c00580370012005c049800d02063f5c8448f81220221b4430888d0ebe1d9454c8dd71bde285415d407b8096029c0138a0f144e006c22182bf06e20ebc27b89d5006e1da4049802b1126044c005800900f630246068dc91bde17ac2b0857b09f217440ac85d880f7029c02582bf006e1da400580090126044c01588931d0614bc2968a0f144e006c2218371075e13dc80f83f708e2097400b8e45158221b46608ba915de0ac404485eb0c2a2e4c5ca8dc9196a328c6f78bd1227e45dc03d4089814e012c15f852d19822e142978a0f144e006c2218371075e13dc23880370126097401588930226002c004801701e628d42c880890e4a000c36c40f3a2ee1c6c2c48bd3196a328c89f407b8ac2195403d40a7801600dc004802b0dc2024e04982670126003400d804b002e002c01b802b00121da4079836917aa285407c81e5014e039e21080e71951029e66d8a27073613dc39e8489014d03e601580370016024c006836917ae35146db40f381260034025801b07360bfa049c01b0096005c00580370056024c3a18a3f04be069c0a58a97152a2a6475f8ca31b12372469e8def142a304c079810501f21b0c8ad8e8b1e7e09dc2af8ac1023a236443690b11bae05dc238901f07ee139c1b186ed0dde2b3208ecac100161b0c2f08d6f0e9a1f145d48b6b1baa308460b8291115503e601b80f3020a006c049804b04be00ac0d3814b1d7e304c54a8dc91b122a5c651839b067e223c15787a9046214b429780370eee00ac447804b002e002c00d8ac111b221b46608b8501f2129425584b101160d642388419129a081207cc28123d103ce00d8093009628fc12f800b002e00dc0d3814b153237bc3a1839b0c3203cc73184f908d203e466d88c51a16266c654873d008503e602580930e861864015800b147e097c00b8037034e052c54c8def01e6398c27c84690d86157c2948d3d22b63afc6098a15152a36243a68f490d3e22040b6883b1cf2) (q (ReplayFast.packedGroup 6 0x17c2ca807b009a334405480270026005c02f8595009a3344217800d0d460184015817b04c61e7487387c118a6258408188390fda1f4485d404d80be01ec2cc85950b2e018403580170c2e145428c85170c9a003c3e6878f127e184c02686a080d7017c03d859900c2004c0158027001a005c30b8e790af21c5463189370bba0024217865f1ac2098c0bd80a312be338c85f885d0fda42ea02fc061002e185c02f4061804e01ac2ca859900f6004c015800d002e01843518cd1085e02a43b58b3301a102a600680170c2e004c01580a91cf21c5469185dd0266184a030c0130056003405c876b16660184004842f01a30dcc56b879d0f82098c629888311122f7407e896112462c043e880c585c60b6205cc0130056003400b8617015239e42bc871518c6002421785dd01061ebc099877917aa184c1088a150f163a6485440a9802e185c28a85190f1604a4309407b8b3216542cb80170c2e15142a385490a9e19343e6800f1cf219b42b6829280d700ac00680170c2e22cc2ea85150a321e2c5998f790f16005c2a291892155009e00b802700d602ac6d4801b1fbe01be00b854900ca003430b8013215e183c3ac87950f121e3c0988cb70c9a359c5028c3880d7009c00b8fdf004e005c30b801b00bf22cc3c4878f0c9a14542ea4027802e185c0068013004e36a42a4804b0036183c6d7805f1a461a3403586e3001501ae00b906a80bf005c2a480650c2e00342bc8af50a2a379403f878a809704c403f812e804f009c00d8037802e185c00682d10baa145428c8517117a01fc3c581291b5e151c2a48170804f005c0138c49002e185c00688b30baa175c28a851918461e2c49e89431ef1009e00b80271fbe009c00d80eb002e185c45980318f121e3c82585d30c99009e006802b049a2ccc00d80eb004e005c30b85d708761d3a013c01718e1006e00b8c48802700ac00d826704be004c12a804b004a040c7a380a08037006c516800b0026005c015800900620034316889300be009c477803704a61da4089806b009602a4238901f13a227541fb82c106be02e436a870900f6174405590e509f200d40628b93173637245cc8f111d4629d417781d710c201bc8998ff301a1031602f801b004e02a400b80310c5a275451689d1058202e436a87090ba213e403d80ab0dd6004c015800d112600dc00582530ed2044c035835f203e0fdc238804b11de00240628055165637545c280d70ed217ac2f687c50b2214dc00190fb0db1035e3e1886121b902e6009802b0062003444980370016005c00d805f004e283c1298769022601ac1af8a2d0152407c49c89d11be610dc1fb89d5009623bc3168009221633a441b8851015643942e8803509f2031405c8b93173629d402a806f1fe63c8a068c11311260dac7918325070a03260b28a86817300dc00580090062003400b801b00be009c50782530ed200ac05c87a70e4a45dc4778013009601ac054901f086e18b44ea8a2d127227446f9910b10a2174427c80c5106e224c089835f07ee11c42f688fd00aa484a05cc02b0036017c01388ef0026012c03580a9203e10dc00b8031001a18b44ea8a0f145a24e44e88df3221621442e884f9018a33a48728035015620dc1fb847104a6044c3b4800b006e224c0048bd317ba2f5c6518f1115c22e5c6f585eb017209b40c7806f07c102e62ba913f0db102a600d805f004e25cc025802b002601ac018800d002e006c02f8027141e094c0898769001600dc4498009145a02a438a87391bce273c3d386d50cee350406b8bd317ba2f5c6888ca315c22c0453a8b971a8a20dc6f585eb1c8a21b405c82e1170e1b5c3e240b983aa3ee444c840103160d62054c01700be339400d8a2d1cc101ae00d805f141e00c45168017075612640a884f680bf00c400680130056224c01b800b0012274a01bc25d0063002c01b805f00d609a4018407b802e06942ec40318036283c0138397145a004c00b802b047a0bdc0188525203e32f41db84f680d7017c009801b006e0afc0838a0f004e0e5c0058009002e1dec33b86cb197a052454a8a991ace362469e8bd7226601ac3b48d6f1bd6245a035cd41145a08f443e82f70a1e34aa02fc0370e9e126c00d8a2d002e205a027c2cd11b618ec60a8c130ebe1d9473b8d3f213e0d2201bc00b006e09a401b802b0026045c88040378056002c0048013049a32645eb8d450096001446e403194421b544b284e480470b346de8c988037006c01182668037002c01b8023001a004c3bb81130966006c38a802b1122005c01890b2806f008c006800b00361c54009802b11220954004876709ad008e005801b0e2a004c015889100fe09540048dba8037006c011826680632f745eb8bd115c22e5c69a823b204e2e9c905818d03161fcc26c40238056006c0ed800c8037004c01588910062004c03f801b04aa002c0048023002e3252011c767020e00ac4488969229e02ac19a401b8056005c31481f70c2d004e00b80130036336c01180e51011008e00980170036291436d8cdb060e008c12f800b0c5241fc3c1877f0ff200dc65e804f21d201dc2bc88110aa5013e009801700362914314867d20fd00de0098a450036005c314907f0efe1fe466d83951cf236a467288bb1b6a3ff200dc013002e097c01b8023034e002c36d86290056006c3a1907f0eb2) (ReplayFast.packedGroup 6 0x1360068019002e18a412a87bd009a251a049c1d303a218ba044ce95199a3cb2032c019002e43cc45e830280870194021407b9f3214543c08a4d0061012e2ca80190e6a003400b86291b521524047860b0096028a03ace4d060501868a6806080db03dc8b6404d8032005c03f804d0605019600d800d002e00643148da900ca1524181806d1b5e2bd402588b880c3006400b86d10e6a008c2ca862900c101ce00c825e8047005c00c802280df006400980170ce22eea036c017003218a43be8f990a921b4428a857880ab0064006807f0f09013e00b80190c52145c73c40438032005c83740318c5239e2011cd910da1006601580190046004c018804f0ed2002c004842f06d2439c0368c53046a1f045ee8881112624741668b010742336c35b8a271a062b14021404f806200ac00c8023002600340058009085e098c4b0806f17ba305402786a70f5e1d3402a8c9a80df002473b8b010636052c16d83310f81013e009802b0046002c004842f00620064006826312c22f7460a8ad70d4e1ebc46f875f0cae0b34399403180560064011801300160024217824d07ca00c400681990042224c87388dd0ec21d6c60a8c0d18262c0450a8d3f12c2257c3348ba505a6309c3df8271105624ca018c02b0032008c0058009049a0f9405f8f49000a0082011c023005600c4006804f11260db4005404f8062005c1ce804f00de037c872894b056e2084889406f809e008c018800d0ed2002c00b8073073a0974009836917aa28545eb8b97001218b409180f50232252c174801100de01d42bd85eb1102039c39e8af510b22d9203ac0170c5a1752037c76900260da45eb8b9717ba2b845e98d311946002400c82cd08fe1cac0448ac7139a47ec47a813908aa0d9403785eb0bda1be44238b5680df1cac00c847f059a00ac009836917ba2b845e98d310ed2221444581fb0806314a027c031001a03cc0054031804600c43b4806d001500c603a8023003200ac009800b001200c40d38cb71ace3afc5eb8c130d4e0c043d74031804601fc018801b0e9e005c03740318012008c00c802b009e220400d802300fe01ec00b861700fe00c485785452096175a037c0930156036403780a3a1e622fa049c74f00c501d6011800b00ea1da403640758056008c00c800b001202bc134801b118a005c03a803100f702ac03780d880eb01d48578545209500c600b86170061008e129800b0032093405f80930146002c126809300f6002400d80170c2e006405f802301ea04a40a385191ace2f5c8c287ae80471e5400b8617003200ac7908daf1102008c45f407b803202fc770800900262b5c3348f350ec601ea054c0170c2e018630880611b5d024e015800b0126005c30b801b0cc6006412680bf001600240098dff0266005c30b8019005618446d78121117a008e01191f4814701b476387610eb6359c03d8bd70cd1024e0108019012600aa03dc02b00323a7444e8ec1039901b601580190012004c56b8bdd17ae39dc6a29145207637a43a68cb5086a29ca035ca2707dd018e00b82d080c318142fb404d802e0c3445e40198032013405580e300c20c4400540618056004c00c804d0156038c479800b126e0c4c0104053949637e41618f58809b006400580530ed2018c0264053809a0184129404d801600240268881003200ac03580530016004c217802b00120134440801904a6439c46e90890ec21d6c60a8c0d01f604047518a15038607144af8409032d01ae026806d00d6002c0048fd1003101ae026806b1182377c00c807b195218fc342812d02fd01ee2618ddf072a005c01581b1025a049c038835c80db005c3168073065a0e9c1c19147129501ae00b8820809b006403587690056004c005800906d22f745eb8bd51d46351450a804d085e439c2b98c5303321f044b087d1030e3094013ce13004d01360158013003201ac005804d0ed201b444990e680db005c3168073065a0eac6ef8a69195202ca035c253009b00640098017009a05ec082879d0015013600c802b138e00ac02680130032002c004842f033213540358bdd182a30dc56b87af11ba15cc46f89610ec21d6c44286570fa237ea035c013085e39dc580814905b203d414e839514950136030804c80c700ac44990e700250136026800a80c300644e3802a80bf0c2c42c85a4809b00241c980190056005c57a81991b6a13541c482df0699009e6d38932803300ac0098017001a185c0138019015603ac6d480db0a920184031806b009a220484288dd0d4630545398e770eb2051c07a8dae809b005c2a4804d00bd01ae00b86171c59018600c80ab002600ac013800d085e3d243c3893702962fac41c87f106262a640748afb00d9017e00680170c2e004c305860f0eb21e243c780f51c9a19343ce8c38809b005c2a480350156004c00686170096184c30786211d4a172402685790b9a1a34041842f0f0e384449b879918a6101c34487251cd5013600980172332318a00cc027002e185c0268019117e145c8ba82d6803300ac009800d110223746098d3f182a2c0475180170c2e00dc2ca85990bf6017c84286a319a229cc3d7842f1e921d743b181c505b607fc32c801880bf00ac00988dd182634fc6068a15182a2c04751801718c63d24004842f21ce1ebc0e282db12c241943ae865703fe0062026c027002e)))) (q (q (ReplayFast.packedGroup 6 0x2c0d38787053a006400d8743128e005c314803121d2012c45d88c10a2e17440568e728097336c02540318032006c3a18037009e230401840458032006c3a18037002e18a41cd80451182145c02790b10ba21cf4877809d00e1011601b802d073600ac66d800d00e600c487480450097400c7b94045806e006c172873c8063006401b8947002e006c3a18cdb093e1fe4018402b8032006c3a18037128e003400b86290cde12641ca804513ba03844cc87f900be174200dc02d00e60034015801b059a2fa4374401b805600b403981a71e9200dc01683950056004c66d800b00e6069c006810511022214445801b085e02843c38ba317d62a5454c829d10d2362469e8f73013e061c3e28da7026e298474e8035056607543b78400806f006401b826680931aec8064037801a1e7c01b4045803228fc3a180170932006c4ee884f15e900de01b8021005500de01b80438032099a01bc00d00e600b408281a71d8600ac006888f002607d4005877700e6069c08288d510ba00dc0a18a97152a2a646518d311b9234d450a8e950086247c49082171982064c766404393f228044c189b5136212c490686af1d7500de015885d001a223c009807308fa11dc4db802323da27e2011c91f0519006e00b83931bbe2bd46da8389097a3ddc6e98ea0801b005c00c86290056003401b801b147e1d0c12a80551666008c3de88bf1b661b4200dc02b003601cc006800b006e0094009842f00322e8c0218255034e040c0508a9715323afc6518d3d15f6304c6d382db1f7a235c08f87d519820b145d2819303aa081a021c02b0026006c039800d001600dc01280bf059a11fc0d688d7053e0a8c86d403980fe095201bc019006e00e43c288c5004500e600c80370e8628fc00b86290072379445e851722c900e601c80190036002c0068073002e011401b80190e86005c51f90b8804700643a18a3f002e18a43de86d1004601d423d4039803200dc3a18a3f0036005c31483950cde10ac24c80e11b5224f44ee8db5061204c404786d1135a189a01bc00b003600340398017003200e43c288c5008600dc022d0e900ee0c0a021c019002e251c12a8785001a18a4009828900461ef201cc00b001a006c009842f00e600ac5d18039017e0b3423f90151f4209c4016806501123a74279822f0eae050201cc019002e00e43c08a4d0ffa006c00b801900721df4368806f0eb200b41ca802b00260034039862900860114026804b1b52393401a85490092183c1c58a4b0af60bcc2528a7100c2014c444891f03d90186441854b12fe31f2029c0730016004c006801b085e019467d8ba3174a2bcc0d38cc120c223c416d8bb915fe2b3c54c8abf040a417c050404d8026002c00680730056006c217802d00ca2e8c0228ba5002e006401c877d0da201bc1ca862908fa11dc7ae8c07124606340258da91c9a00d42a480490c1e0e2c2bd82f314e233ec0268abd156e351457e8a8b0a960b6c15390608097005c00c807b00710116021801b002e006401c877d0da201bc3ac8073001a00b40d383950026002c217862903aa1c7c4c0808908ee01146d48e4d0a920124307838b149615ec17984a5169e2e7c4198a71156e2b8480681b7046d011600b801900f5010e00d8017003200e43be86d100de3e6428a8781149a1d64009800b001a01cc015842f005a01940d38395174618a4434885d0ba239e42bd86011b5200d4024838b05e60184444822f19823a440a58e9d03262a540ea8b4e8073004c005800d00e600ac00d842f005a01940d383951746005c00c86290086220445e87cf0a2e012c368806f00a636a47268035008a01242bd85cb0f7a138c1c382f314e201840d688d7181630546048039194622bc73b8ea31a6a064c67d80a1015e086c7ae820480c300ac006801b001601cc5388013085e01940d38ba3002e2174030837d00c6396c5d28b3b1d3a33ec5798cc116da35f429f80a301522b3c62c80b28153002c009801b085e28545d782a717e9028e009800b001a006c2178073014241d454c89bb177101966d38d9d20c9018e0ea87711d2a1c7c4c0908080c300ac42e800b0036004c2178073174611f44de89b700c2396c4f28c2f12b101864db89c100e600340d380130036002c0ea8771169e20cc61581631afa278a029c00d002e00643148013051239e2025c017003218a402580d48087010c01bc037002e00643148da91c9a3902021c037002e0064306802d072a00343148013051242e473c8c8d09c6145c8498052806f006c00b80190c5219c403791110c1500b600c8254803700b40068073006e006400b801b0da21df439a8023009643a403040378036006400b86d10e6a1654032801b0032005c368877d0e6a008c038856b1c9a28f2016c017003218a400d86d10e6a1df401185950152254c094401b802e0064314801b008629343c085451b2a42bc01680371ff500b600b80190c52173c01640438036005c00c8629008641ac7cc404d837a06fc34e86af1749010e00680430056006c00b80190c521ef412a8947147e01fc1668063009a01c472680810c2228f444088bd0a521f3c46b8073001a002c05f82cd08fe02240098c0b182a30246a28ca31a6239dc69a82790282028c0b180b3840a02be11282271cb9028e00680fd00e6002c00988751d0a1abc3ba89210d15) (q (ReplayFast.packedGroup 6 0xb140e240ef8072000424d807700920934062cb33144e031405580c3013503165998103028e068c6b38ebf0e2a031c06c8bd718261a9c165889d174a0e9446f807d216233043f590b4807300e40008077009202b60058009085e00840ae82631fa225844af88ef123a02b45138cdb118a382c3c78eb1224102b6005842f0012098c4af8cb30ed60d5448f892317ba1f044418463160201f406240778002097a01cc00104be00e4024c01f049900e6005800104be002401080190156030c01c804900e3289c038404999662f5c5cb82af01aa03e201cc49b03060e6c24d80ad03090066010825f0016002424d91a10032289c66d8177118a32a44cd8f011d6242c200cc00b04be0024010800f9dc232ca000c0c1034a0954000800f002218cc0d7800b0072289489780490031012e0b386bb03890126060810302822a6457d842f18de0b6477e814d207a0b6c205883704e23b3c06780bf14e100665128cf309c20062008c00b085e0304012814b0f0e2a5c54c8ebf05420a7c1518ca31a7a2bec60988d900fa01cc03a82c51bae33040e281bd15621aec357819b174a07540658206801f00e400080c1001605a4217802102961e1c54c829d1a7a2bec6d382db001e1c5406580df02d203040a58ebf1826336c0778ba500221264512804b02d203040a58ebf1826336c0778ba5002212641ca826b0235004603982710889003e000800b085e03040a58a9915f60b6c54b8ca3001e05941e9400f80720304000800b02d200840a58a971946335454c8d3d1d7e304c2178afb05b6336c0778049144a12641358787053a003c3db801100973d44460401189320e54025400f800200e40b4800b01821e1c217814b15322bec16d8021152e328c66a8d3d1d7e304c66d80ef0092289424c8395020a09ac54a8dc9053a066444088c111b21f3c3ef807506a60d2c4f0815f00ee0c2c3da90850022003a0ccc499072a336c077816902370084025c04b02be0d4a008c0110a5206642f48ae315d202fc5b582a9196901262178da700e622ac138805f00ca236421a80bf0092046a077c8c5034100e606081a5007203ba0d7c55918dd03be07781ad813e030400581ab80123ba2077c169000203040058a3f004210bc7a4878702ba052c5f588811112220c14e839509322a6403e8ba916d629a469e8afb15de2b8c16d826b06960d4c1858db501de31cc00888ef0332229c5dc40018002209a0d3c4f7195242c44cd8f010e8101be005915b0906069c5a9800303a202fc5b1814f0a2201ba0d3c00b090640345a98427077d00060d38000835303045f541a78182069604f81a3926e002a0d0ca25003106761c9837a81e3344c1c983c7091a0e4c1e382b50612025c1a5828701dd00663c2861f143a127c078400184aa057400c839b147e126405684f719520c242648001023222f434282c90711000600c839b093228fc05684f71952000424640ad8932178c7bb400180e2002c0608105023212947bb83c902861ddc082888f152e2a546c48dc91a6a04e414082390f520abc500800102c6074c05c8e670046037c05686bb11ee198208cc499073613dc6548309013b0d2c14382dd1ece03ba038c49916b60e6c66d817719520c244cd84c911823e6c1bf401981822ccc65b8ebf182601c400c809c81e31b440308545058d027651f809b89320e947bf8353069e13140d7846b1ee901c60608b3302be03c48a688f309320e9451f861f0f0a0464038809b013a132445f86108233037450e8af481bb0e9426284c109be122a03cc0790231003606e800c82ab0554006419984e60032087c10f0019065e28e800c810b02140064115822a00320cac2570019064e471800c82bb0574006418986ea00320c3cf29001906068a5800c82ff117c006417b878200320bcc415001905c6387800c80bb0174006415f847e00320adc2cf001903c6078800c82b30a3c0064151883600320a7c2ab001905160ec800c827f065400641358f760032088c111001904ce0a2800c826317e4006412f9fde0032096ce89001904a66fe800c824f38dc00641239f2e0032090cf95001903be077800c823f3314006411d9712003208cc13f0019045e31e800c82033a0400640fb83660032079ce49001903b671e800c81d7399400640e98b560032073c5b500190306060800c8187030c00640e58b620032071c5b7001903862d9800c81bf1cb400640db89f6003206cc7210019035e2d4800c81ab16bc00640d18afa0032065c71d0019031e38b800c816b02d400640bf8b020032058c0b1001902f627e800c817315fc00640b7818e0032059c0bd001902be27f800c815b142400640a981960032051c7270019027e394800c811f21e4006407d90d6003203dc867001901d642f800c80e721cc006406f8b760032032c5c30019018e398800c80c33214006405f8b7e003202accf90019014e437800c809f1d44006404d801a15f43b68e52808b236400682430781010e1d2849900f900de006800b04aa093406080b70e523ba2018c009038900b61d482ec805700340838f3f0a5a19142be85e88037003427e84fb1bf50066641800c802f0b345f480139f5600360168043002627d400640138032099c01b800d002e0064314894700361d0c00984eb13ba265c4cc87f91cf5004e0068073005a00ac0098045006e) (ReplayFast.packedGroup 6 0x2a546c4877706860004003807714760e7c50c810502862a6469e86c3152a36243bb8d6f22b637bc6e48e771ace2cac0408079094a3b2c140806d0316063c5d2805512aa05e203cc00700ee28ec1cf8a19000204140a18e77152a36246e48a991a7a020421086c30eee35bc8ad8b2b00b201e46f78a97194613dc2388f3f0ac2139c06d80cb1749020600086c3020a1ddc6b7915b165604f469b8da7201a2e9409c81d1017e032c0ca89ed173d01e651d839f09321edc06689dd09ee3d8c04e834e80ef097c00380410c4a01662de88b08083018c00086c3020a050c54b8a991946335469e8def060a04b48ad8e8b1fba004670e8dd51bae04a405c805e800f001c060824d00160104217801100021b0c00380c1016602c48808337153235f469e8afb1bde2a940e282db0ac20f647dd40418022001c06080770186128402080368023001c0608077002201dc010800100161b0c00380c10186097c0388cb317ae3514536856101ce237a00cc00102962a6475f8d3d15f637bc60981c50302236444382c4800f001c12680070016095404f8936800f000400586c30032046c03b8019000e126c020c0c504bd006603b800700320046056825e800f0004005814b153237bc73180bd0d86157c0c98ebf182634f402c80110f0e384c71c804105c60acc03a8aef11b2001c422884314e10166000800b0d86052c54c8def0abe14a473180bd1a7a2a546e48a9719aa01dc050807f144e0164039807501ca026c24c83a500f2057c062914d01ba13dc0d38421195242c444084490e6e1ec43db900d0102056407d40a18002002c0a58a991bde398c05e86c303263afc6098a951b92362454b8cd5194601dc1cd8beb02ba01d407280d700e205b449b82af14aa28fc05084a50289033624c800b00023ddc26f82851efe067403c82f08143126408c84f7030632a421c80f114d101de04b807704bd025e02981a8810703d476f81c708721244134894702ed01de02980010d7a0282030c0611cfa1d046a08d0d09761314635868e80c3407c16084371272361489440498bce382a014c48d02be17fc04b81368003000468c800b005203040248061049a00248808d671d7e2f5c6098155025d01860248077019a00a4060800100c225441274049819a000403b8083005203040248021002b00247e8801480931d1c024407780520304095813100ee01fc1254077912202cc00480e31cee052407f8eeb021e01dc6098d3f0f5e1eb406c80c711a104c601480c1026104ae095800a826b02cc05881348257033401480b3016204ac00481350041038e5ee8c1501c61ebc3d689f702aa220c06c8346826b1dac6598d6b17ae03f452a8d4514be27dc0aa807711061f12095c0290182030c06684a1000228dc36d8747200a230c095824e81c72f7460a87af01c6236a098c07f049d04ae4478a9b1736305415780d511b5033606680011a31033601480c1019a04ac051800b061e00246dc412b805203b6060825e819b00a406080cd01da002c0048fd1049903b60668029018203b412740cd810603340148001002b231406080c3092e28b41ca8cdb002904561c98497145a336c8e540cd8002346401480c104be06241264029800200a468c4049944224346724029822a002c004812b00524684126402980520124000800b022a00240a58d671d7e2f5c60987ad02aa1d640668cdb098e04be3d687650262225a095c00b022a027c0d5411580020124014806111e6000436d80490052057466d8499072a04544b587b10e82266c6a08d06822b336c24c839506ae25aa030c6db14421e1430f87bd058e1cdc2a2881d117e05cc4cb80608053000468c80290092002c0108115001207dc0d580d9018e052c6b38ebf17ae304c3d6876302ad045612a80298052003e0058009001d00a612f86d300922ccc0ae8001197a12641ca8ce51bca36d4014834f0696057c18b87f6809300040248d188107000465e4003825618aa000c00b0002000c02980830182097c05180091ac1041e0298d6081db04140a4805317d1034602980a181463582041c003000201260298bea8007209c02480a10002020c00140a180fe1102041c25501860136005800901463ba2001c00b085e012400083ad00063c245198009025e2f5450a80831045000e1d6800b085e01240008c6f103220dc0508a330c66331c4408d7700fe041c12780c100c62e8c0a58787009a2a5c54c82a1053e0a8c66a8d3d15f6285416d906520c239ac3228003017e06f4575805f02ca03b2050cc6f075a002c00480a3022a1d9c77a8bd317ba2f546528db51cee3a8c50a87530062208c0a1898101a207c437f40498002012400581690c66061412a8827088210bc166847f00c6030408180a1152e2a646518f111a6234f41058865026a09e46d382ea830b28c41d6912e82d30124005800100c60304004801f025e2f4c5ee8ca319aa34c473b816908fe0b3489f8197026a47ec1058f3d01de144422d86fd012217ca0b4ca3101820eb47848169116a31bc6da8753028505a678480c11d8d051e4cb8e42828300240e141318f5a1ebc3af80d9174903be3d78cd700bd01de4fb88db007301f403a8cc08003000401c80498092097a01cc03901de002c03b80090bba046c07180590261046e0ae842f1e92052c5f58887153201f469e8afb01f3))) (q (q (ReplayFast.packedGroup 6 0xa0411c83c9031a063c0a94029872a001c26f802918d50126522839519b60e6445a87b31c86382c68e885712720122017c0010182002c0828143152e3354031812d153237bc07588951136375c79f80f311c100b6003825f018229141ca800d0002052c54c8afb05b609ac04b8499005a13dc25b8f77121214e46398cda805b12641ca800718d60c241a5400d800e2094003825f0016030401682550206050c54a8d53152e328c03f8059001a126402184a5098a0f24484843f02c200bc03687151cfa18d4124406d841a081c0e881d30162120c1fd8b5116063ec2006c00b0182040c0a18a951aa6362454b8cd51946001c031800d00a60c1402f80b1031a12b41fd823306ce0dbc449808680b300b4003825f0182002c03f810302862a6469e806d00b22092036c443148a002c02184c5121210fc0b081c50d460184505897a80b30004060810302863afc6098a951b122a5c66a8ca300c6014c036805f00ca1ab446c817b083206dc7dc4041800e2092016c007148a097c04e825500820164016882480b3027400680630182001c221800b010605dc0a18dd3152e0fdc6518305016100b60038a4504be0274029804100c609540608001001600b435c86ad037206ec04083ff07f60fe404480fd00f20162044c0c10002050c54b8a9919aa01e4032855714dd0206006843101622d1423b8089167501e606080810001016607b80c100022b6402c8207046e2b443b88b8b00aa019202ccc5716ee041400081d5044e040459d8a0116da2224378402d800e29141d2844304be02740298041001a018c12a80c10002002c0168a97152a2a646518cd51a62362469e830500be019405880af07ee06341fc8dd3037e472c0b08f771c9623bc4e689c303e625fc4c08fb3046500b60038a450886097c04e80530082018c12a80c10002002c382814301ea041407b8079011200b42528f7709b6028406080530112016462b8ad91572003403180010eea063c0df823702c2058c7258e9f14aa23bc1ff89cd169227f4626853112fe2e2c0bf8cc0805b0e9401691ca80f3001c12a8001074a2914221825f001603040a180f70e0a0274020800d00c611c423b91cb094a3ddc058818d07fe02b403c808f037d02c65918b43086102b60c78775020a03d403180c1015a06fc55c8ab719aa34d45a5805f140214a42bd888118c902b6321847101ee041403180c1000205840f98e4b046e23bc56c8adb02b614c45a6409d800e0e9424c80cd239501060038255148a097c41283a5000e110c02081771ba6419c68988bb1b6a2d92020c00b0002010435686b900a6018c0608007013a2a5c75f8ca319aa34c4609817f00be019408f88d5111208bc748801b1836270c7d28418813b002c00080410d5a014c03180c10e0a050c07b809d0112028618a805515a22e2c032409d80020e9400580c10286010435686b900a6018c003844308e211dc23e91cb094a3ddc04e818d036e08b46ea9107043e30a48528aca813b0004060814301ee1c140318079037a023e55c808199463354103810100c901e6238806302c233ec0f98e4b0ee2260447782370e96270a020c0530182002c03681430082020a036c0630182000454b8a991946335469e830500be071409e81c302ca06340c5818f00b9010602980c1000203dc020808900b22ae469b813d1795016602980630182328c66a8d3117f2017c6508fb2808303dc029806301820004003847708fa403455c8cd51a6205fc02f8065015e036c2798c1b1202270c4bf89811f6500b624885ad0569001e01b8007003e01040058001005a01648808a9915f63bf4061903d1bde34f454b8f1119462a5408186c3085e064c0a681111b4e07142b08fbd019e036c03c8e9f00da082c0728ea880f305d40be8aa116ba133c2a180bf0c6d01b6061847300ba29c4806404180b200b4000910115322bec81e8def1a7a2a54081800b0d8610bc0c9814d01da15840c0855f1f7a369c0e282db01b60f641418ae316ba133c6af8b230a8602fc17e81dd14ed00b6003801f00b2000403680c3196e2a646f78d3d00fe001c517802d00160ec412f86c3143219d4020915b101e1edc85890b5203e0fdc0408079015e398a040ce01000101e600080c3196e2a646f78a971e22328c74f80cf029e082c19d80cb00f6023c0728a350ab501b6003805900fe28bc71283a90016097c33a80c100821edc85884991d4d00b602c8103000e000403680c300f21af40168d6c80f303b4036c007003e002c02c807f000e01b412f8a2f08e211fc1d8904f18ee1edc4ee406d84be001c02c807f145e38941d484710082413c09d84c509ee1edc85840598016001c00f80ed000e007c02c842f00021b0c036814b0f0e2a6469e8afb1bde384c0e281c305b6158471c818b07b20acc7dd8aa315dd01b602c842f00021b0c00383a30b7a01dc082804102862a5c54a8a991cee328c6c48dc91a7a37bc709915b027a34dc6d381811c023a2c0798e9f00f222d40368cc7010222ac3c380cb1d1a0aca040ccdb093213dc3db87b32242382c3fd855480f300043618d3722b604143bb8081095604e203bc8b70c4a331a02cc007003e016412f406d9b920efc595900d18022e9453b8195108a228a02cc00700ee28ec02c806d19b622d40f787b3028d01b6003807714760e7c50c81050286) (ReplayFast.packedGroup 6 0xe6c24c844301163ddc14280168057074c4c582371fc2082200dc09f0016002401b801b2119000e007804909320e6c447800300263ddc15c8439002f005c0ce802b05e1000e24c839b1102223c018800321c6004c6da802b005e0ae46448bdf0f990126006800f00421dac873800a808f10b417d4041817e0102022ccb50071008e0c08022803701d42b080e701ca3a4c00d4041821617aa019c01f003900060008032806f00040694031800205aa017c0011d3500b600090d6805700046a8402980020eaa00ec00104a50066000825c802f0004704401580020e82009c001024900462138c46801f000412e800104a600040058063001a007c02d8106801b0004133400781b627ba000c037002a002c0088009000e003c51c800d0186000400f8073022e004c54b8a991ace3afc66a8d3d15f637bc5eb8c13002e126c00e8e130302236412c8111110200642948cdb00521c54035899b133231ac5648e6f13c2382c4828907153e17c432640298f4e1da4091401d80521c5400e4029800e003c00b801521a201aa00ec00f002e126c0038443002a096c00680010022002c00f80131d7e304c6b38bd7152e3354039800901861e9c032875f0089005e1bb8010802b00dc0058011001200343b58d2d0025004612a825f000e003c0088017002a040c00680c30002002c412814b1cee28e454b8f11027e2a646f78afb152a354c651802900f60074151829705b20b54137832f064a0dac3f782e70aba03947f2401d801a030c000800b02962a6469e8ebf001e33043e28dd7187e007406580df174a263c35681f9094e0bd40e98473166d007600680c30016052c54c8d3d152e328c6b388ab04520072014c007001e004400b8015001a030c0008825029639dc51c8a971e2204fc713800d01860004005814b152e3c447da806702062a6457d8d3d152a354c6b3800f000e3fcc00e829705aa2c8c1378c1711fe05e401582e7005247f40678a7080571fbc053402980160034061800102962a6457d8297152e3c447da806719462a5417381110d5a017200ec001000e1f146eb8dd503f2309402b86ad125d005645a8014802f001c008800f14720034061807f0746097c03b81050eee050c54a8d89104a0d0c09940159472336c24f8cef00c2029402389391a821d04190401182ba0032007c00d0186013412f800d059a030c005847f00c6025c020814b04f62a5c54c8ca31e22335469e820d04160cec093805f02ce024422b86fb001e007c6a781e308462b0c0a08b3d03221132007c255001a030c166800b08fe003c04b80410002052c54b8f110676018c66a805f1096328c10586fb08ae02441068167024e001c5168e77027e2a646f78a951b9209ec7428fb3002200540178423005500562bd86250f0a33cc2c98051170d004642586fb08ae02442bb81cb012628d41548a6e801f001c0078a43001e018c006847f00160b340618011029609ec54b8a9919463c4466a8afb0416049c19d805f0122115c37d80151a9e078c56182a508990056099807f0aed0046020800f802e0036007824d035a0032007c00b001a0024000801f0022003c8808a991ace3afc6f78bd71826158407380e111b21e9c680875f02f5003e00880ab000e007400a800f092e0e5466d848d12d50046000800d003e001c00e8015001e00a4005800902962a646b38d3d15f637bc5eb8e13030215840c980db005a0044214801900ea03943d38d010ebe3a7400d8ae705460f3200cc103000200240a58a991bde157c29485611d7e304c6b38bd7152a362454b8cd511b2006410c8265204d006600081171c8a2364440817b018e048a008c00102962a646f7800903022bec69e8011003100b624b839519b625ac184899b08de083c5154029892e0e9402184c5087e0a14014400f801a007c0058009026a003c006402984260d4a00ac00d002a062400f40158016003405180090f5e2f7473b9101003a001c08a8015035500761bb800c802300c403a82c4801b095412f800b0002003401491011d7e304c54c8a9719aa328c03f8007018200b41d68d1f0c4a0124031812d005e0c1421184291c3a004457382a30a5a0072024c3ad1a3e12643db8806805f00048808a991a7a04f40608def152a372454b8cd51946040c0318305005e00ac0b2847d041900ae000812d1baa004444f802a805f018c6c4818d095a0a7c70988a9037a08cc35681f3062900b601288dc805300340038a450002002c1ca825f018200a4210802d00ee0124082877702862a5454c8d891bde00bc24c84f7094a3b2c11c818b031e06e40808560805f000400580c1020a050c54b8cd51946359c031802f01b6059c0bc8065137a0832016c00b001a00a421484230842001c12f80c1148a0e540a58a97152a2a6475f8ca319aa362457d8def182600b424c84f7094a336c7bb890900aa1c54890405581820004005805901fa03dc03681d3040e06ec0da855f0ac208dc340877100a901b60058e1d164613cc5a8848317f1016600080c102fe002c02981d31c3a2cac591822f028a2d44241815080a7081c0da8232805b00040608063025a014c182805f00ca236470e8dd5015e210c57387c50fe20f32014c00704be03045228395001a0004005802d00ee04140a18a951532362469e813d00921ddc0178499005213dc2528f771d96)) (q (ReplayFast.packedGroup 6 0x23542f2807d00ea1fcc5284007801a005c007842f0036002404f80070f5e2f745eb8bd51d4629b450a91330abe06044af89610fe60044013400f801a007c006801b002e002400c809f002600043b487a717a62f745eb8ca31d462b845cb800f022600946f585ed032a0104006809f0036005c00491331c264034011816f036a0052014c36d0019003e0068003093200a466d896b1336003a009c003001a00a400c801b0932005c004802d002600940188bdd17ae3a8c5808d4514da23640c0807501f221dc2108121005d00c60068003003600a400c809f00121e9c3ac8031024221da018c003001a00a45108499005e10dc63584df133600fa017c0031442067c27b4013800612640148cdb00262314772896a805b003400180170032027c00487690f4e2f4c5ee8bd719463a8c5708a6d2266384c0c98e011d3e00b42528cdb022604e2016c003001a005c0048e1300520064899809f00361264510896b09ee11242108023201a02d41054027801a000c2178009004d00ae00680090a45005e00680030012006c00f8a270032027c00b802b0f5e2f4c5eb8bd5194629b450a802d006e064c018809b015600bc01a8033007232d408481d10076082c25384ad004500e6006807d0056002460e80390fd6010c4af8961124a240c320803c8087000c513802b002e12641d284211ae613dc04a831f1222131201dc00d00fa027c00487af17ae29b40c98bd5142a2f745708bd31946409c09c875f007600f42138e9f00a500f6006895f12c21fcc19180db191500ee001807500fa375c15d4033801a00240194031801a006c015801f005a00dc00c809f143d00b600680030036006404f800900561ebc5ea8a150932289c1d2802d094a13dc2108ca91336232a016c00d003e006c00c809f0056005c449876900121ebc5eb8b97022617b4020802d032a17ac5ee8ae11bd635147518bd319aa328c813804719f6235403e80d500de0832016c00d00121ebc5eb8a6d0a5a14bc8468193008900ae00180170932289c1d28043098a24241428094802f000c038801680370034004801f01a20032003c13d0036001a00ac1bf041a08240c580b71d3d0046223890280070074006801f0016002411a8002801f126451c8019002a37044ee89d91eee241c4b5804f06121c1c23740038022002c0168031007a0044016800b001a0024001800b001e12640088a39005200743b5829b196600645e98bdd17ae027c6518ea315c229b470991330326158406d802b084213dc252813900763a7c11b81b50412081c01180b501d2113c37f8e848057000c005800f003a32cc5eb8a6d0ac2036c0c0819300322f7475191331c262f4469a8d4515c22f4c66a8ca3013e1dac0a081c5031e062c0808049009a082c05a80e9201a3a1401586fe809b0044007802303fa113c08f80992372346a024c00b0282063c2558c07201a008c5d280b50ae900f6008802d00160064000800d0012061a019c0bb17b90046006803300160044018c00d004300240c38018802300f400c800b001e0034004809f0f5e2f5c6a280111e5e0082008c003001610bc0068009013e1ebc5ea8a1512be247c008896120ca2f5c5368bdd1d462f4c007876b006234dc0c091330282012c191818b03bd00c6006876b0006002c2178009013e1ebc5ea8a1512be247c008896120ca2f5c6a28b9717a6328c0078001111e235403e803916e2103c06a80f31e7a23e40a781d3004735342414003803a000c01e401b94da2af2001c01900062244006876b010a00343b580031122002c00487ad17a234d49058bd7172e2f7453a8ae1001e006c000811303d62e9c3f980688037003c00d8a390932000c259800b001a1dac00487ad17ba2b84023889117a234d44ff920b17ae35145e98ca3013e008c018804903a626ca024c3ff013e02c41e78209041a07540e880b7196a310446a80751325011e086821c8063000c259876b11221eb45e88d3513fe482c5eb8d4517ba2b847518bd3194634fc04f800f1a6e00c402381d31bd608dc1048109021a063c40d40479a6e25f446a807d00ea27744ec88ef120e013c3758993187a2b941df827f019100c63b584b307720634496813900620704084810d0aea33ea011c00f003628e424c8003096600343b58891001600243d68bd11a6a27fc905844f00460f2c1ff80b08047000c259876b11221eb45e88d3513fe113c4be920b17ae35145ee8ae11d462f5404f800f0e02063446a807d00ea27744ec88ef120e013c3758993187a0efc49483d501b62cfa00dc00d0ed6000c448800b00121eb45e88d3524162f5c5cb8bdd14ea2b84007891f0036044c0f58069174d006e006876b0006224400580090f5a2f4469a920b123e12cc46389ff17aa28545eb8a6d17a6328c04f8037003642342278075008e008a01ec0330019000e00e800d003e0064001800d007a223c3b38084807b003c010800d013e000c05480730736003c859800b001200dc5e98bd717aa03bc6518f1119aa351450a88ab00ca05fc024803d088628e402684f708e2407c2ba820d07ee15dc156833c809b01cc0058009013e42cc5eb8d4501522f4c6518cd502fe012403280af17ba2b84077876b094a04e404688d5023a22246608cb500760a2a01ec8d5002200f2024c0a9045100c60e081f1046d000e001800f002f) (ReplayFast.packedGroup 2 0x2c00e800d003e0034010800d003e000c00680170032001c000800919b600140144009801a000c00b800f085e006c00c800700021da4629891d0012027c3d78bdd1d4600ac5eb8d45172e2f4c51391331c2607146d3804b02c605c474f80111102222c6f9893312fa308437f8b3a8023)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  intro h4 h16 h24 h32 h40 h64 h80 h116 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2612 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z690,(R Z3236 u64 64),Z690,Z690⟩,⟨(R u25 Z1353 25),Z3821,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2018⟩,⟨⟨Z194,Z2787,Z194,Z194⟩,⟨(R Z907 u17 17),Z3361,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1521 u32 32),(R u41 Z2181 41)⟩,⟨⟨Z307,(R Z2970 u57 57),Z307,Z307⟩,⟨Z1058,Z3515,Z1058,Z1058⟩,Z1726,(R u105 Z2303 105)⟩,⟨⟨(R Z507 u73 73),Z3108,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1189,Z3665,Z1189,Z1189⟩,Z1875,Z2413⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u116 Z2670 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z736,Z3291,Z736,Z736⟩,⟨Z1394,Z3852,Z1394,Z1394⟩,Z2062⟩,⟨⟨(R u65 Z233 65),Z2807,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z942,Z3412,Z942,Z942⟩,Z1546,Z2221⟩,⟨⟨Z334,Z3005,Z334,Z334⟩,⟨Z1100,Z3543,Z1100,Z1100⟩,Z1756,Z2340⟩,⟨⟨Z548,Z3141,Z548,Z548⟩,⟨(R u96 Z1235 96),Z3701,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z1917,Z2435⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2692 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 Z755 80),Z3307,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u96 Z1437 96),Z3871,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u41 Z2086 41)⟩,⟨⟨Z262,Z2831,Z262,Z262⟩,⟨Z980,Z3439,Z980,Z980⟩,(R u96 Z1586 96),Z2242⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),Z3043,(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨Z1126,Z3579,Z1126,Z1126⟩,(R Z1789 u33 33),Z2367⟩,⟨⟨(R Z588 u16 16),Z3178,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u89 Z1272 89),Z3735,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1949,(R u49 Z2491 49)⟩⟩,⟨⟨⟨Z175,Z2738,Z175,Z175⟩,⟨(R u96 (R u80 Z820 80) 96),Z3328,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u89 Z1478 89),Z3893,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2143⟩,⟨⟨Z288,(R u116 Z2871 116),Z288,Z288⟩,⟨Z1021,Z3467,Z1021,Z1021⟩,(R u96 (R u80 Z1640 80) 96),Z2271⟩,⟨⟨Z459,(R (R Z3078 u52 52) u64 64),Z459,Z459⟩,⟨Z1166,Z3633,Z1166,Z1166⟩,(R (R (R Z1844 u4 4) u40 40) u52 52),Z2387⟩,⟨⟨(R Z643 u9 9),(R Z3210 u118 118),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1315 89),Z3767,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1994,(R u116 (R u113 Z2551 113) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2616 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z3249,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u25 Z1357 25),Z3826,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2022⟩,⟨⟨(R u1 Z201 1),Z2792,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z922,Z3368,Z922,Z922⟩,(R u96 Z1530 96),(R u41 Z2186 41)⟩,⟨⟨Z314,Z2985,Z314,Z314⟩,⟨Z1070,Z3524,Z1070,Z1070⟩,Z1730,(R u105 Z2313 105)⟩,⟨⟨Z512,Z3119,Z512,Z512⟩,⟨Z1196,Z3672,Z1196,Z1196⟩,Z1886,Z2422⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u116 Z2674 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z740,Z3295,Z740,Z740⟩,⟨Z1408,Z3857,Z1408,Z1408⟩,Z2067⟩,⟨⟨Z244,Z2816,Z244,Z244⟩,⟨Z946,Z3420,Z946,Z946⟩,Z1568,Z2230⟩,⟨⟨Z341,Z3016,Z341,Z341⟩,⟨Z1104,Z3559,Z1104,Z1104⟩,Z1765,Z2344⟩,⟨⟨(R Z559 u73 73),(R Z3154 u121 121),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1240,Z3708,Z1240,Z1240⟩,Z1930,(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2699 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z776,Z3311,Z776,Z776⟩,⟨Z1447,Z3875,Z1447,Z1447⟩,(R u105 Z2102 105)⟩,⟨⟨Z266,Z2835,Z266,Z266⟩,⟨(R Z986 u81 81),Z3449,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1593,Z2255⟩,⟨⟨(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R Z3049 u121 121),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1142,Z3591,Z1142,Z1142⟩,Z1798,Z2372⟩,⟨⟨(R u80 Z598 80),(R Z3182 u64 64),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1288,Z3752,Z1288,Z1288⟩,Z1957,(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z179,Z2745,Z179,Z179⟩,⟨(R u80 Z825 80),Z3333,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u89 Z1490 89),Z3901,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u105 Z2148 105)⟩,⟨⟨Z292,(R u116 Z2884 116),Z292,Z292⟩,⟨(R u116 Z1028 116),Z3495,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u96 Z1645 96),Z2275⟩,⟨⟨Z474,(R u116 Z3083 116),Z474,Z474⟩,⟨(R Z1170 u24 24),Z3641,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u116 Z1852 116),Z2391⟩,⟨⟨(R Z667 u73 73),Z3224,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1319 89),Z3774,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z2000 u40 40),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u116 Z2662 116),Z35,Z35⟩,⟨(R u80 Z701 80),Z3253,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u89 Z1371 89),Z3830,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2027⟩,⟨⟨(R u1 Z212 1),Z2796,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z927,Z3384,Z927,Z927⟩,(R u96 Z1537 96),(R u105 Z2199 105)⟩,⟨⟨Z319,Z2990,Z319,Z319⟩,⟨Z1077,Z3531,Z1077,Z1077⟩,(R Z1736 u33 33),(R u105 Z2321 105)⟩,⟨⟨Z521,(R Z3128 u57 57),Z521,Z521⟩,⟨Z1200,Z3680,Z1200,Z1200⟩,(R Z1896 u33 33),Z2426⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 Z2678 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z744,(R u96 Z3299 96),Z744,Z744⟩,⟨(R Z1416 u32 32),Z3861,(R Z1416 u32 32),(R Z1416 u32 32)⟩,Z2072⟩,⟨⟨Z251,Z2820,Z251,Z251⟩,⟨(R Z960 u17 17),Z3427,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1572,Z2234⟩,⟨⟨Z345,(R Z3023 u57 57),Z345,Z345⟩,⟨Z1114,Z3566,Z1114,Z1114⟩,Z1773,Z2349⟩,⟨⟨(R Z564 u73 73),Z3163,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1245 96),Z3716,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z1941,(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u113 Z2719 113),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u80 Z809 80) 96),Z3320,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨(R u25 Z1458 25),Z3879,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u41 Z2119 41)⟩,⟨⟨Z272,Z2839,Z272,Z272⟩,⟨(R (R Z1010 u4 4) u24 24),Z3455,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,Z1597,Z2260⟩,⟨⟨(R u80 Z387 80),Z3056,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1146 u118 118),Z3598,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1815 u97 97),Z2377⟩,⟨⟨Z620,Z3191,Z620,Z620⟩,⟨(R u25 Z1292 25),Z3758,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R Z1971 u118 118),(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z183,Z2749,Z183,Z183⟩,⟨Z896,Z3337,Z896,Z896⟩,⟨Z1500,Z3908,Z1500,Z1500⟩,(R u105 Z2152 105)⟩,⟨⟨Z297,Z2957,Z297,Z297⟩,⟨Z1036,Z3503,Z1036,Z1036⟩,(R u96 (R u80 Z1649 80) 96),(R u41 Z2283 41)⟩,⟨⟨Z479,(R u116 Z3092 116),Z479,Z479⟩,⟨Z1174,Z3649,Z1174,Z1174⟩,(R u116 Z1856 116),Z2398⟩,⟨⟨Z676,Z3228,Z676,Z676⟩,⟨(R u89 Z1323 89),Z3787,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z2005,(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u116 Z2666 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z712 80),Z3260,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u89 Z1381 89),Z3843,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2058⟩,⟨⟨(R u65 Z225 65),Z2803,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z933 u81 81),Z3394,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u96 Z1541 96),(R u105 Z2209 105)⟩,⟨⟨Z329,(R Z2996 u121 121),Z329,Z329⟩,⟨(R Z1089 u81 81),Z3538,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1751,Z2332⟩,⟨⟨(R Z536 u9 9),Z3134,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1231,Z3686,Z1231,Z1231⟩,Z1901,Z2431⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2682 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z748 u16 16),(R u96 Z3303 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 Z1431 96),Z3866,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2080⟩,⟨⟨Z258,Z2827,Z258,Z258⟩,⟨Z969,Z3433,Z969,Z969⟩,(R u96 Z1582 96),Z2238⟩,⟨⟨Z350,Z3032,Z350,Z350⟩,⟨(R Z1118 u24 24),Z3572,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1783,Z2363⟩,⟨⟨Z575,Z3168,Z575,Z575⟩,⟨(R u25 Z1256 25),Z3725,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1945 u40 40),(R u80 Z2477 80)⟩⟩,⟨⟨⟨Z139,(R u113 Z2726 113),Z139,Z139⟩,⟨(R u96 (R u80 Z815 80) 96),Z3324,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,⟨(R u25 Z1465 25),Z3883,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u41 Z2124 41)⟩,⟨⟨Z282,(R (R (R Z2863 u24 24) u40 40) u52 52),Z282,Z282⟩,⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z3462,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,(R u96 Z1634 96),Z2265⟩,⟨⟨(R u80 Z394 80),(R (R Z3074 u52 52) u64 64),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1162,Z3612,Z1162,Z1162⟩,(R (R Z1839 u40 40) u52 52),Z2382⟩,⟨⟨Z632,(R Z3206 u118 118),Z632,Z632⟩,⟨(R u25 Z1296 25),Z3762,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R Z1975 u118 118),(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z189,Z2753,Z189,Z189⟩,⟨Z902,Z3341,Z902,Z902⟩,⟨Z1517,Z3914,Z1517,Z1517⟩,(R u41 Z2171 41)⟩,⟨⟨Z303,Z2962,Z303,Z303⟩,⟨Z1046,Z3509,Z1046,Z1046⟩,Z1712,(R u41 Z2293 41)⟩,⟨⟨Z499,(R u116 Z3098 116),Z499,Z499⟩,⟨Z1184,Z3654,Z1184,Z1184⟩,Z1866,Z2403⟩,⟨⟨Z680,(R Z3232 u64 64),Z680,Z680⟩,⟨(R u25 Z1342 25),Z3806,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z2012,(R u116 (R u113 Z2602 113) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2613 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z691,Z3237,Z691,Z691⟩,⟨(R u25 Z1354 25),Z3822,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z2019⟩,⟨⟨(R u1 Z195 1),Z2789,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z908 u17 17),Z3363,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1522 u32 32),(R u41 Z2183 41)⟩,⟨⟨Z308,(R Z2971 u57 57),Z308,Z308⟩,⟨(R Z1065 u17 17),Z3517,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1727,(R u105 Z2307 105)⟩,⟨⟨(R Z508 u73 73),Z3109,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1190,Z3666,Z1190,Z1190⟩,Z1879,Z2414⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u116 Z2671 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z737,Z3292,Z737,Z737⟩,⟨Z1402,Z3854,Z1402,Z1402⟩,Z2063⟩,⟨⟨(R u65 Z237 65),Z2809,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z943,Z3413,Z943,Z943⟩,Z1551,Z2223⟩,⟨⟨Z335,Z3006,Z335,Z335⟩,⟨Z1101,Z3553,Z1101,Z1101⟩,Z1757,Z2341⟩,⟨⟨Z555,Z3145,Z555,Z555⟩,⟨(R u96 Z1236 96),Z3703,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z1922 u97 97),Z2436⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u49 Z2693 49),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u80 Z757 80),(R u96 Z3308 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u96 Z1438 96),Z3872,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u41 Z2090 41)⟩,⟨⟨Z263,Z2832,Z263,Z263⟩,⟨Z981,Z3445,Z981,Z981⟩,(R u96 Z1587 96),Z2243⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),Z3044,(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1127,Z3581,Z1127,Z1127⟩,(R Z1791 u33 33),Z2369⟩,⟨⟨(R (R Z590 u4 4) u16 16),(R Z3179 u64 64),(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u89 Z1273 89),Z3738,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1950 u40 40),(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z176,Z2742,Z176,Z176⟩,⟨(R u80 Z821 80),Z3330,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u89 Z1480 89),Z3896,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u105 Z2144 105)⟩,⟨⟨Z289,(R u116 Z2872 116),Z289,Z289⟩,⟨(R u116 Z1022 116),Z3488,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u96 (R u80 Z1642 80) 96),Z2272⟩,⟨⟨Z470,(R u116 Z3080 116),Z470,Z470⟩,⟨Z1167,Z3635,Z1167,Z1167⟩,(R u116 Z1847 116),Z2388⟩,⟨⟨(R Z644 u9 9),Z3211,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1316 89),Z3769,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1995,(R u116 (R u113 Z2552 113) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u116 Z2659 116),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z3250,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1366,Z3827,Z1366,Z1366⟩,Z2024⟩,⟨⟨(R u1 Z205 1),Z2793,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z923,Z3370,Z923,Z923⟩,Z1534,Z2195⟩,⟨⟨Z315,Z2987,Z315,Z315⟩,⟨Z1071,Z3525,Z1071,Z1071⟩,Z1731,(R u105 Z2314 105)⟩,⟨⟨Z517,Z3121,Z517,Z517⟩,⟨Z1197,Z3675,Z1197,Z1197⟩,Z1891,Z2423⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 Z2675 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z741,Z3296,Z741,Z741⟩,⟨Z1409,Z3858,Z1409,Z1409⟩,Z2068⟩,⟨⟨Z247,Z2817,Z247,Z247⟩,⟨Z953,Z3422,Z953,Z953⟩,Z1569,Z2231⟩,⟨⟨Z342,Z3017,Z342,Z342⟩,⟨Z1105,Z3560,Z1105,Z1105⟩,Z1770,Z2345⟩,⟨⟨(R Z560 u73 73),(R Z3156 u121 121),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1241 96),Z3710,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z1931,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2700 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u80 Z804 80),Z3317,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u25 Z1452 25),Z3876,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u105 Z2106 105)⟩,⟨⟨Z267,Z2836,Z267,Z267⟩,⟨(R Z988 u81 81),Z3451,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1594,Z2257⟩,⟨⟨(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R Z3051 u121 121),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40)⟩,⟨(R Z1143 u118 118),Z3594,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1808,Z2373⟩,⟨⟨(R u80 Z604 80),Z3183,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u25 Z1289 25),Z3753,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1959,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z180,Z2746,Z180,Z180⟩,⟨Z883,Z3334,Z883,Z883⟩,⟨(R u89 Z1491 89),Z3902,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u105 Z2149 105)⟩,⟨⟨Z293,(R u116 Z2885 116),Z293,Z293⟩,⟨(R u116 Z1030 116),Z3496,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u96 (R u80 Z1646 80) 96),Z2276⟩,⟨⟨Z476,(R u116 Z3086 116),Z476,Z476⟩,⟨(R Z1171 u24 24),Z3642,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1853,Z2392⟩,⟨⟨(R Z669 u73 73),Z3225,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u89 Z1320 89),Z3776,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R Z2001 u40 40),Z2575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u116 Z2663 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u80 Z708 80),Z3256,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u89 Z1378 89),Z3831,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2028⟩,⟨⟨(R u1 Z213 1),Z2797,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z928,Z3390,Z928,Z928⟩,(R u96 Z1538 96),(R u105 Z2200 105)⟩,⟨⟨Z320,Z2991,Z320,Z320⟩,⟨Z1078,Z3533,Z1078,Z1078⟩,(R Z1737 u33 33),Z2326⟩,⟨⟨Z529,(R Z3130 u57 57),Z529,Z529⟩,⟨Z1228,Z3682,Z1228,Z1228⟩,(R Z1897 u33 33),Z2427⟩⟩,⟨⟨⟨Z87,(R u116 Z2679 116),Z87,Z87⟩,⟨(R Z745 u16 16),(R u96 Z3300 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 Z1425 96),Z3862,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2073⟩,⟨⟨Z255,Z2821,Z255,Z255⟩,⟨(R Z962 u17 17),Z3428,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1573,Z2235⟩,⟨⟨Z346,(R Z3025 u57 57),Z346,Z346⟩,⟨Z1115,Z3568,Z1115,Z1115⟩,Z1774,Z2354⟩,⟨⟨Z565,Z3165,Z565,Z565⟩,⟨Z1246,Z3718,Z1246,Z1246⟩,Z1942,(R u80 Z2470 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2720 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u80 Z811 80) 96),Z3321,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u25 Z1459 25),Z3880,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2121 41)⟩,⟨⟨Z276,Z2840,Z276,Z276⟩,⟨(R (R Z1011 u24 24) u52 52),Z3456,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1598,Z2261⟩,⟨⟨(R u80 Z388 80),Z3062,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1147 u118 118),Z3601,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1817 u97 97),Z2378⟩,⟨⟨Z621,Z3194,Z621,Z621⟩,⟨(R u25 Z1293 25),Z3759,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1972,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z186,Z2750,Z186,Z186⟩,⟨Z897,Z3338,Z897,Z897⟩,⟨Z1508,Z3909,Z1508,Z1508⟩,(R u105 Z2153 105)⟩,⟨⟨Z299,Z2958,Z299,Z299⟩,⟨Z1042,Z3505,Z1042,Z1042⟩,(R u96 (R u80 Z1651 80) 96),(R u41 Z2287 41)⟩,⟨⟨(R Z483 u9 9),(R u116 Z3093 116),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1177,Z3651,Z1177,Z1177⟩,(R u116 Z1858 116),Z2400⟩,⟨⟨Z677,Z3229,Z677,Z677⟩,⟨(R u89 Z1324 89),Z3792,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z2006,(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u116 Z2667 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z722,Z3261,Z722,Z722⟩,⟨(R u89 Z1382 89),Z3847,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2059⟩,⟨⟨(R u65 Z226 65),Z2804,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z934 u81 81),Z3395,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u96 Z1542 96),(R u105 Z2210 105)⟩,⟨⟨Z330,(R Z2997 u121 121),Z330,Z330⟩,⟨(R Z1093 u81 81),Z3539,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1752,Z2333⟩,⟨⟨(R Z538 u9 9),Z3135,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1232 96),Z3688,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z1905,Z2432⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2686 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z749 u16 16),Z3304,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u96 Z1432 96),Z3868,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2081⟩,⟨⟨Z259,Z2828,Z259,Z259⟩,⟨Z970,Z3434,Z970,Z970⟩,(R u96 Z1583 96),Z2239⟩,⟨⟨Z351,Z3033,Z351,Z351⟩,⟨(R Z1119 u24 24),Z3575,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1784,Z2364⟩,⟨⟨Z581,Z3175,Z581,Z581⟩,⟨(R u25 Z1257 25),Z3726,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1946 u40 40),(R u80 Z2479 80)⟩⟩,⟨⟨⟨Z172,(R Z2731 u118 118),Z172,Z172⟩,⟨(R u80 Z816 80),Z3325,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u25 Z1466 25),Z3884,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u41 Z2125 41)⟩,⟨⟨Z283,(R (R (R Z2864 u24 24) u40 40) u64 64),Z283,Z283⟩,⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z3463,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,(R u96 (R u80 Z1635 80) 96),Z2266⟩,⟨⟨(R u80 Z396 80),(R Z3075 u64 64),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1163,Z3613,Z1163,Z1163⟩,(R (R Z1840 u4 4) u40 40),Z2384⟩,⟨⟨Z633,Z3207,Z633,Z633⟩,⟨(R u25 Z1297 25),Z3763,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1976 u118 118),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z191,Z2754,Z191,Z191⟩,⟨Z903,Z3343,Z903,Z903⟩,⟨Z1518,Z3915,Z1518,Z1518⟩,(R u41 Z2172 41)⟩,⟨⟨Z304,Z2963,Z304,Z304⟩,⟨Z1052,Z3510,Z1052,Z1052⟩,Z1723,(R u41 Z2294 41)⟩,⟨⟨Z500,Z3101,Z500,Z500⟩,⟨Z1185,Z3656,Z1185,Z1185⟩,Z1871,Z2408⟩,⟨⟨Z681,(R Z3233 u64 64),Z681,Z681⟩,⟨(R u25 Z1343 25),Z3810,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z2015,(R u116 (R u113 Z2603 113) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2614 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),Z3244,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u25 Z1355 25),Z3823,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2020⟩,⟨⟨(R u1 Z199 1),Z2790,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z920,Z3365,Z920,Z920⟩,(R u96 Z1528 96),(R u41 Z2184 41)⟩,⟨⟨Z309,Z2983,Z309,Z309⟩,⟨(R Z1067 u17 17),Z3521,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1728,(R u105 Z2308 105)⟩,⟨⟨(R Z509 u73 73),Z3113,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1193,Z3668,Z1193,Z1193⟩,Z1880,Z2416⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u116 Z2672 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z738,Z3293,Z738,Z738⟩,⟨Z1403,Z3855,Z1403,Z1403⟩,Z2064⟩,⟨⟨(R u65 Z238 65),Z2813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z944,Z3417,Z944,Z944⟩,Z1553,Z2228⟩,⟨⟨Z336,Z3007,Z336,Z336⟩,⟨Z1102,Z3555,Z1102,Z1102⟩,(R Z1762 u97 97),Z2342⟩,⟨⟨Z557,Z3146,Z557,Z557⟩,⟨(R u96 Z1238 96),Z3704,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z1923 u97 97),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2694 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u80 Z759 80),(R u96 Z3309 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u96 Z1439 96),Z3873,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z264,Z2833,Z264,Z264⟩,⟨(R Z984 u81 81),Z3446,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u96 Z1588 96),Z2244⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3045,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1129,Z3582,Z1129,Z1129⟩,Z1796,Z2370⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R Z3180 u64 64),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u89 Z1277 89),Z3741,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1952,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z177,Z2743,Z177,Z177⟩,⟨(R u96 (R u80 Z822 80) 96),Z3331,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u89 Z1484 89),Z3897,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u105 Z2145 105)⟩,⟨⟨Z290,(R u116 Z2873 116),Z290,Z290⟩,⟨(R u116 Z1024 116),Z3491,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u96 Z1643 96),Z2273⟩,⟨⟨Z471,Z3081,Z471,Z471⟩,⟨Z1168,Z3637,Z1168,Z1168⟩,Z1848,Z2389⟩,⟨⟨Z658,Z3222,Z658,Z658⟩,⟨(R u89 Z1317 89),Z3771,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1998 u40 40),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u116 Z2660 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z697 u16 16),Z3251,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u89 Z1368 89),Z3828,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2025⟩,⟨⟨(R u1 Z207 1),Z2794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z924,Z3372,Z924,Z924⟩,Z1535,(R u105 Z2197 105)⟩,⟨⟨Z317,Z2988,Z317,Z317⟩,⟨Z1072,Z3528,Z1072,Z1072⟩,(R Z1733 u33 33),(R u105 Z2319 105)⟩,⟨⟨Z518,Z3125,Z518,Z518⟩,⟨Z1198,Z3677,Z1198,Z1198⟩,(R Z1892 u33 33),Z2424⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 Z2676 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z742,(R u96 Z3297 96),Z742,Z742⟩,⟨Z1410,Z3859,Z1410,Z1410⟩,Z2069⟩,⟨⟨Z249,Z2818,Z249,Z249⟩,⟨Z955,Z3424,Z955,Z955⟩,Z1570,Z2232⟩,⟨⟨Z343,Z3018,Z343,Z343⟩,⟨Z1112,Z3561,Z1112,Z1112⟩,Z1771,Z2347⟩,⟨⟨(R Z561 u73 73),(R Z3157 u121 121),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1242 96),Z3712,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z1932,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2705,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 (R u80 Z806 80) 96),Z3318,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u25 Z1453 25),Z3877,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z269,Z2837,Z269,Z269⟩,⟨Z989,Z3452,Z989,Z989⟩,Z1595,Z2258⟩,⟨⟨(R u80 Z381 80),Z3052,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1144 u118 118),Z3595,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1809,Z2374⟩,⟨⟨Z615,(R Z3184 u64 64),Z615,Z615⟩,⟨(R u25 Z1290 25),Z3755,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1965,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z181,Z2747,Z181,Z181⟩,⟨Z894,Z3335,Z894,Z894⟩,⟨(R u89 Z1492 89),Z3903,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u105 Z2150 105)⟩,⟨⟨Z294,(R Z2890 u118 118),Z294,Z294⟩,⟨(R u116 Z1031 116),Z3498,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u96 Z1647 96),(R u41 Z2277 41)⟩,⟨⟨Z477,(R u116 Z3087 116),Z477,Z477⟩,⟨(R Z1172 u24 24),Z3644,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u116 Z1854 116),Z2396⟩,⟨⟨(R Z670 u73 73),Z3226,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1321 89),Z3778,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R Z2002 u40 40),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u116 Z2664 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u80 Z710 80),Z3258,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u89 Z1379 89),Z3832,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2029⟩,⟨⟨Z218,Z2801,Z218,Z218⟩,⟨(R Z931 u81 81),Z3392,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u96 Z1539 96),(R u105 Z2207 105)⟩,⟨⟨Z323,Z2992,Z323,Z323⟩,⟨Z1083,Z3534,Z1083,Z1083⟩,Z1749,Z2329⟩,⟨⟨Z530,(R Z3131 u57 57),Z530,Z530⟩,⟨(R u96 Z1229 96),Z3683,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z1899,Z2428⟩⟩,⟨⟨⟨Z88,(R u116 Z2680 116),Z88,Z88⟩,⟨(R Z746 u16 16),Z3301,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1426 96),Z3863,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2075⟩,⟨⟨Z256,Z2822,Z256,Z256⟩,⟨Z967,Z3430,Z967,Z967⟩,(R Z1575 u32 32),Z2236⟩,⟨⟨Z347,Z3030,Z347,Z347⟩,⟨(R Z1116 u24 24),Z3569,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1775,Z2357⟩,⟨⟨Z568,Z3166,Z568,Z568⟩,⟨(R u96 Z1247 96),Z3719,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z1943,(R u80 Z2474 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2724 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u80 Z813 80) 96),Z3322,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u25 Z1460 25),Z3881,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u41 Z2122 41)⟩,⟨⟨Z277,(R (R (R Z2861 u40 40) u52 52) u64 64),Z277,Z277⟩,⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z3458,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,Z1599,Z2263⟩,⟨⟨(R u80 Z390 80),Z3068,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1148,Z3603,Z1148,Z1148⟩,Z1818,Z2379⟩,⟨⟨Z622,Z3203,Z622,Z622⟩,⟨(R u25 Z1294 25),Z3760,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R Z1973 u118 118),(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z187,Z2751,Z187,Z187⟩,⟨Z898,Z3339,Z898,Z898⟩,⟨Z1509,Z3910,Z1509,Z1509⟩,Z2169⟩,⟨⟨Z300,Z2959,Z300,Z300⟩,⟨Z1044,Z3506,Z1044,Z1044⟩,(R u96 (R u80 Z1652 80) 96),(R u41 Z2288 41)⟩,⟨⟨(R Z484 u9 9),(R u116 Z3095 116),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1180,Z3652,Z1180,Z1180⟩,(R u116 Z1860 116),Z2401⟩,⟨⟨Z678,Z3230,Z678,Z678⟩,⟨Z1340,Z3803,Z1340,Z1340⟩,Z2007,(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u116 Z2668 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,Z3262,Z724,Z724⟩,⟨(R u89 Z1383 89),Z3848,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2060⟩,⟨⟨(R u65 Z227 65),Z2805,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z936,Z3397,Z936,Z936⟩,Z1544,(R u105 Z2211 105)⟩,⟨⟨Z332,Z2999,Z332,Z332⟩,⟨(R Z1094 u81 81),Z3540,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1754,Z2338⟩,⟨⟨Z544,Z3139,Z544,Z544⟩,⟨Z1233,Z3697,Z1233,Z1233⟩,Z1907,Z2433⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2687 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 Z752 80),(R u96 Z3305 96),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u96 Z1433 96),Z3869,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2082⟩,⟨⟨Z260,Z2829,Z260,Z260⟩,⟨Z972,Z3436,Z972,Z972⟩,(R u96 Z1584 96),Z2240⟩,⟨⟨Z352,Z3035,Z352,Z352⟩,⟨Z1120,Z3577,Z1120,Z1120⟩,(R Z1786 u33 33),Z2365⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z3176,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u25 Z1261 25),Z3730,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R Z1947 u40 40),Z2482⟩⟩,⟨⟨⟨Z173,Z2736,Z173,Z173⟩,⟨(R u96 (R u80 Z817 80) 96),Z3326,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨Z1471,Z3885,Z1471,Z1471⟩,(R u41 Z2126 41)⟩,⟨⟨Z285,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z285,Z285⟩,⟨Z1017,Z3464,Z1017,Z1017⟩,(R u96 Z1636 96),Z2268⟩,⟨⟨(R u80 Z399 80),(R Z3076 u52 52),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1164,Z3620,Z1164,Z1164⟩,(R (R (R Z1841 u4 4) u40 40) u52 52),Z2385⟩,⟨⟨Z634,(R Z3208 u118 118),Z634,Z634⟩,⟨(R u25 Z1298 25),Z3764,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1977,(R Z2548 u52 52)⟩⟩,⟨⟨⟨Z192,Z2757,Z192,Z192⟩,⟨(R Z905 u17 17),Z3347,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1519,Z3916,Z1519,Z1519⟩,(R u41 Z2173 41)⟩,⟨⟨Z305,(R Z2967 u57 57),Z305,Z305⟩,⟨Z1056,Z3512,Z1056,Z1056⟩,Z1724,(R u41 Z2295 41)⟩,⟨⟨Z501,Z3105,Z501,Z501⟩,⟨Z1186,Z3658,Z1186,Z1186⟩,Z1873,Z2410⟩,⟨⟨Z688,(R Z3234 u64 64),Z688,Z688⟩,⟨(R u25 Z1344 25),Z3813,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z2016,(R u116 (R u113 Z2604 113) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2615 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z693 u16 16),Z3248,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u25 Z1356 25),Z3825,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2021⟩,⟨⟨(R u1 Z200 1),Z2791,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z921,Z3366,Z921,Z921⟩,(R u96 Z1529 96),(R u41 Z2185 41)⟩,⟨⟨Z310,Z2984,Z310,Z310⟩,⟨(R Z1068 u17 17),Z3522,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1729,(R u105 Z2309 105)⟩,⟨⟨(R Z510 u73 73),Z3115,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1195,Z3670,Z1195,Z1195⟩,Z1885,Z2418⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u116 Z2673 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z739,(R u96 Z3294 96),Z739,Z739⟩,⟨Z1404,Z3856,Z1404,Z1404⟩,Z2066⟩,⟨⟨(R u65 Z239 65),Z2815,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z945,Z3418,Z945,Z945⟩,Z1567,Z2229⟩,⟨⟨Z340,Z3009,Z340,Z340⟩,⟨Z1103,Z3557,Z1103,Z1103⟩,(R Z1763 u97 97),Z2343⟩,⟨⟨Z558,Z3147,Z558,Z558⟩,⟨Z1239,Z3706,Z1239,Z1239⟩,Z1924,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2698 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z768,(R u96 Z3310 96),Z768,Z768⟩,⟨Z1444,Z3874,Z1444,Z1444⟩,(R u105 Z2101 105)⟩,⟨⟨Z265,Z2834,Z265,Z265⟩,⟨(R Z985 u81 81),Z3447,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u96 Z1589 96),Z2254⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3046 u121 121),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1135,Z3589,Z1135,Z1135⟩,Z1797,Z2371⟩,⟨⟨(R u80 Z596 80),(R Z3181 u64 64),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3745,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1955,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z178,Z2744,Z178,Z178⟩,⟨(R u96 (R u80 Z823 80) 96),Z3332,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u89 Z1486 89),Z3898,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u105 Z2146 105)⟩,⟨⟨Z291,(R u116 Z2883 116),Z291,Z291⟩,⟨(R u116 Z1025 116),Z3493,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u96 (R u80 Z1644 80) 96),Z2274⟩,⟨⟨Z472,Z3082,Z472,Z472⟩,⟨(R Z1169 u24 24),Z3639,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u116 Z1850 116),Z2390⟩,⟨⟨(R Z666 u73 73),Z3223,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1318 89),Z3773,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1999 u40 40),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u116 Z2661 116),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u80 Z699 80),Z3252,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u89 Z1369 89),Z3829,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2026⟩,⟨⟨(R u1 Z211 1),Z2795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z926,Z3375,Z926,Z926⟩,Z1536,(R u105 Z2198 105)⟩,⟨⟨Z318,Z2989,Z318,Z318⟩,⟨Z1076,Z3530,Z1076,Z1076⟩,(R Z1735 u33 33),(R u105 Z2320 105)⟩,⟨⟨Z519,(R Z3126 u57 57),Z519,Z519⟩,⟨Z1199,Z3679,Z1199,Z1199⟩,(R Z1894 u33 33),Z2425⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 Z2677 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z743,Z3298,Z743,Z743⟩,⟨Z1414,Z3860,Z1414,Z1414⟩,Z2070⟩,⟨⟨Z250,Z2819,Z250,Z250⟩,⟨Z956,Z3425,Z956,Z956⟩,Z1571,Z2233⟩,⟨⟨Z344,(R Z3020 u57 57),Z344,Z344⟩,⟨Z1113,Z3564,Z1113,Z1113⟩,Z1772,Z2348⟩,⟨⟨(R Z562 u73 73),Z3158,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1244 96),Z3713,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z1934,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2718 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z807 80),Z3319,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u25 Z1454 25),Z3878,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2117⟩,⟨⟨Z270,Z2838,Z270,Z270⟩,⟨Z991,Z3454,Z991,Z991⟩,Z1596,Z2259⟩,⟨⟨(R u80 Z384 80),Z3055,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1145 u118 118),Z3596,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1810,Z2375⟩,⟨⟨Z618,Z3190,Z618,Z618⟩,⟨(R u25 Z1291 25),Z3756,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1968,Z2522⟩⟩,⟨⟨⟨Z182,Z2748,Z182,Z182⟩,⟨Z895,Z3336,Z895,Z895⟩,⟨Z1497,Z3907,Z1497,Z1497⟩,(R u105 Z2151 105)⟩,⟨⟨Z295,Z2946,Z295,Z295⟩,⟨(R u116 Z1034 116),Z3500,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u96 (R u80 Z1648 80) 96),(R u41 Z2281 41)⟩,⟨⟨Z478,Z3088,Z478,Z478⟩,⟨(R Z1173 u24 24),Z3647,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1855,Z2397⟩,⟨⟨Z671,Z3227,Z671,Z671⟩,⟨(R u89 Z1322 89),Z3783,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2004,(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u116 Z2665 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z711 80),Z3259,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u89 Z1380 89),Z3842,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2057⟩,⟨⟨(R u65 Z221 65),Z2802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z932 u81 81),Z3393,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u96 Z1540 96),(R u105 Z2208 105)⟩,⟨⟨Z326,(R Z2993 u121 121),Z326,Z326⟩,⟨Z1084,Z3536,Z1084,Z1084⟩,Z1750,Z2331⟩,⟨⟨Z531,Z3133,Z531,Z531⟩,⟨Z1230,Z3684,Z1230,Z1230⟩,Z1900,Z2430⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2681,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z747 u16 16),Z3302,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 Z1427 96),Z3864,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2078⟩,⟨⟨Z257,Z2823,Z257,Z257⟩,⟨Z968,Z3432,Z968,Z968⟩,(R u96 Z1581 96),Z2237⟩,⟨⟨Z348,Z3031,Z348,Z348⟩,⟨(R Z1117 u24 24),Z3570,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1782,Z2358⟩,⟨⟨Z569,Z3167,Z569,Z569⟩,⟨Z1250,Z3721,Z1250,Z1250⟩,Z1944,(R u80 Z2476 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2725 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z814 80),Z3323,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u25 Z1464 25),Z3882,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u41 Z2123 41)⟩,⟨⟨Z281,(R (R (R Z2862 u24 24) u52 52) u64 64),Z281,Z281⟩,⟨(R (R Z1013 u4 4) u52 52),Z3460,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,Z1605,Z2264⟩,⟨⟨(R u80 Z393 80),(R (R Z3073 u52 52) u64 64),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1161,Z3608,Z1161,Z1161⟩,Z1820,Z2381⟩,⟨⟨Z628,(R Z3205 u118 118),Z628,Z628⟩,⟨(R u25 Z1295 25),Z3761,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R Z1974 u118 118),(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z188,Z2752,Z188,Z188⟩,⟨Z899,Z3340,Z899,Z899⟩,⟨Z1510,Z3911,Z1510,Z1510⟩,Z2170⟩,⟨⟨Z302,Z2960,Z302,Z302⟩,⟨Z1045,Z3508,Z1045,Z1045⟩,(R u96 Z1654 96),(R u41 Z2289 41)⟩,⟨⟨Z497,(R u116 Z3096 116),Z497,Z497⟩,⟨Z1181,Z3653,Z1181,Z1181⟩,(R u116 Z1861 116),Z2402⟩,⟨⟨Z679,Z3231,Z679,Z679⟩,⟨Z1341,Z3805,Z1341,Z1341⟩,Z2009,(R Z2600 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R u116 Z2669 116),(R Z61 u4 4),(R Z61 u4 4)⟩,⟨Z735,Z3263,Z735,Z735⟩,⟨Z1392,Z3850,Z1392,Z1392⟩,Z2061⟩,⟨⟨(R u65 Z232 65),Z2806,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z941,Z3399,Z941,Z941⟩,Z1545,(R u105 Z2212 105)⟩,⟨⟨Z333,Z3004,Z333,Z333⟩,⟨Z1095,Z3542,Z1095,Z1095⟩,Z1755,Z2339⟩,⟨⟨Z547,Z3140,Z547,Z547⟩,⟨Z1234,Z3699,Z1234,Z1234⟩,Z1913,Z2434⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2688 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u80 Z754 80),(R u96 Z3306 96),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1435,Z3870,Z1435,Z1435⟩,(R u41 Z2085 41)⟩,⟨⟨Z261,Z2830,Z261,Z261⟩,⟨Z979,Z3437,Z979,Z979⟩,(R u96 Z1585 96),Z2241⟩,⟨⟨Z353,Z3042,Z353,Z353⟩,⟨(R Z1121 u24 24),Z3578,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1787 u33 33),Z2366⟩,⟨⟨(R (R Z587 u4 4) u16 16),Z3177,(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3733,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R Z1948 u40 40),(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z174,Z2737,Z174,Z174⟩,⟨(R u96 (R u80 Z819 80) 96),Z3327,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u89 Z1474 89),Z3886,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R u41 Z2127 41)⟩,⟨⟨Z286,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z286,Z286⟩,⟨(R u116 Z1019 116),Z3465,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u96 (R u80 Z1638 80) 96),Z2269⟩,⟨⟨Z402,(R (R Z3077 u52 52) u64 64),Z402,Z402⟩,⟨Z1165,Z3632,Z1165,Z1165⟩,(R (R (R Z1843 u4 4) u40 40) u52 52),Z2386⟩,⟨⟨Z638,(R Z3209 u118 118),Z638,Z638⟩,⟨Z1314,Z3765,Z1314,Z1314⟩,Z1991,(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨⟨Z193,Z2759,Z193,Z193⟩,⟨(R Z906 u17 17),Z3349,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1520,(R u41 Z2174 41)⟩,⟨⟨Z306,(R Z2968 u57 57),Z306,Z306⟩,⟨Z1057,Z3514,Z1057,Z1057⟩,Z1725,Z2300⟩,⟨⟨Z505,Z3107,Z505,Z505⟩,⟨Z1187,Z3660,Z1187,Z1187⟩,Z1874,Z2411⟩,⟨⟨Z689,(R Z3235 u64 64),Z689,Z689⟩,⟨(R u25 Z1345 25),Z3814,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z2017,(R u116 (R u113 Z2605 113) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
